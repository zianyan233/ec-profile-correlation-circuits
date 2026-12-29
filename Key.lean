import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite record separation and a robust square witness. -/
namespace Correlation
open Set

section Glue
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (A B : E →ₗ[ℝ] E)

/-- A and B are the two commuting moment projections on signed tables. -/
theorem glue (ha : ∀ x, A (A x) = A x) (hb : ∀ x, B (B x) = B x)
    (hc : ∀ x, A (B x) = B (A x)) (p q : E) (h : A (B p) = A (B q)) :
    B (B p + A q - A (B p)) = B p ∧ A (B p + A q - A (B p)) = A q := by
  constructor
  · rw [map_sub, map_add, hb, ← hc q, ← h, ← hc (B p), hb, add_sub_cancel_right]
  · rw [map_sub, map_add, ha, ha, add_sub_cancel_left]

theorem fiber [PartialOrder E] (p q r : E) (hr : B r = B p ∧ A r = A q) :
    (∃ t, 0 ≤ t ∧ B t = B p ∧ A t = A q) ↔
    ∃ k, B k = 0 ∧ A k = 0 ∧ 0 ≤ r + k := by
  constructor
  · rintro ⟨t, ht, h, g⟩
    exact ⟨t - r, by rw [map_sub,h,hr.1,sub_self], by rw [map_sub,g,hr.2,sub_self],
      by rwa [add_sub_cancel]⟩
  · rintro ⟨k, h, g, ht⟩
    exact ⟨r+k, ht, by rw [map_add,h,add_zero,hr.1], by rw [map_add,g,add_zero,hr.2]⟩
end Glue

section Reports
variable {I J : Type*} [Fintype I] [Fintype J]
abbrev Record (I J : Type*) := (I → ℝ) × (J → ℝ)

/-- The first block is a report, the second the readings of all basic prices. -/
def Gap (S : Set (Record I J)) : Prop :=
  ∃ r ∈ convexHull ℝ S, ¬ ∃ t ∈ convexHull ℝ S, t.1 = r.1 ∧ 0 ≤ t.2

def Obstruction (S : Set (Record I J)) : Prop :=
  ∃ r ∈ S, ∃ f : Record I J →ₗ[ℝ] ℝ,
    (∀ z, 0 ≤ z → 0 ≤ f (0,z)) ∧ ∀ t ∈ S, f t < f (r.1,0)

/-- A gap for any mixture is detected at a single record by one tilted portfolio. -/
theorem classification {S : Set (Record I J)} (hs : S.Finite) :
    Gap S ↔ Obstruction S := by
  constructor
  · rintro ⟨r,hr,miss⟩
    let T := ({r.1} : Set (I → ℝ)) ×ˢ Ici (0 : J → ℝ)
    have hd : Disjoint (convexHull ℝ S) T := by
      exact disjoint_left.mpr fun t ht h => miss ⟨t,ht,h.1,h.2⟩
    obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ S) (hs.isCompact_convexHull ℝ)
      ((convex_singleton r.1).prod (convex_Ici 0)) (isClosed_singleton.prod isClosed_Ici) hd
    let g := f.toLinearMap.comp ((LinearMap.inl ℝ (I → ℝ) (J → ℝ)).comp
      (LinearMap.fst ℝ (I → ℝ) (J → ℝ)))
    have hbase : v < g r := hv (r.1,0) ⟨rfl,mem_Ici.mpr le_rfl⟩
    obtain ⟨x,hx,hxv⟩ : ∃ x ∈ S, u < g x := by
      by_contra! hn
      have he : g r ≤ u := convexHull_min (t := {z | g z ≤ u})
        hn (convex_halfSpace_le g.isLinear u) hr
      exact (hu.trans hbase).not_ge he
    refine ⟨x,hx,f.toLinearMap,?_,fun t ht =>
      (hf t (subset_convexHull ℝ S ht)).trans hxv⟩
    intro z hz
    change 0 ≤ f (0,z)
    by_contra! neg
    change v < f (r.1,0) at hbase
    let c := (f (r.1,0) - v) / (-f (0,z))
    have cp : 0 < c := div_pos (sub_pos.mpr hbase) (neg_pos.mpr neg)
    have h1 := hv ((r.1,0) + c • (0,z)) (by
      constructor
      · simp
      · change 0 ≤ (0 : J → ℝ) + c • z
        rw [zero_add]
        exact smul_nonneg cp.le hz)
    rw [map_add,map_smul,smul_eq_mul] at h1
    have hh : c * (-f (0,z)) = f (r.1,0) - v :=
      div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr neg))
    linarith
  · rintro ⟨r,hr,f,hpos,hf⟩
    refine ⟨r,subset_convexHull ℝ S hr,?_⟩
    rintro ⟨t,ht,eq,good⟩
    have lt : f t < f (r.1,0) := convexHull_min (t := {z | f z < f (r.1,0)})
      hf (convex_halfSpace_lt f.isLinear _) ht
    have e : t = (r.1,0) + (0,t.2) := by ext <;> simp [eq]
    exact lt.not_ge (by conv_rhs => rw [e, map_add]
                        exact le_add_of_nonneg_right (hpos _ good))
end Reports
#print axioms glue
#print axioms fiber
#print axioms classification
end Correlation

namespace Square
abbrev Action := Bool × Bool
abbrev Cell := Action × Action
def n (x : Bool) : ℝ := if x then 1 else 0
def U (a b c d : ℝ) := a*(4-9*c-d)+b*(1-3*c+10*d)+3*c-7*d
def V (a b c d : ℝ) := c*(3-4*b-4*a)+d*(5*b-3)+3*a+2*b
def u (s : Cell) := U (n s.1.1) (n s.1.2) (n s.2.1) (n s.2.2)
def v (s : Cell) := V (n s.1.1) (n s.1.2) (n s.2.1) (n s.2.2)
def A : Action := (false,false)
def B : Action := (false,true)
def C : Action := (true,true)
def D : Action := (true,false)
def dx (s : Cell) : ℝ := if s.1 = D then u (C,s.2) - u s else 0
def dy (s : Cell) : ℝ := if s.2 = C then v (s.1,B) - v s else 0

theorem cellBound (s : Cell) : u s - v s ≤ dx s + dy s := by
  obtain ⟨⟨a,b⟩,c,d⟩ := s
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [dx,dy,u,v,U,V,n,C,D,B]

/-- All obedient tables, even without normalization. -/
theorem jointBound (w : Cell → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hx : ∑ s, w s * dx s ≤ 0) (hy : ∑ s, w s * dy s ≤ 0) :
    ∑ s, w s * (u s - v s) ≤ 0 := by
  calc
    _ ≤ ∑ s, w s * (dx s + dy s) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (cellBound s) (hw s)
    _ ≤ 0 := by simp only [mul_add, Finset.sum_add_distrib]; exact add_nonpos hx hy

def P (f : Cell → ℝ) := f (A,A) + f (A,D) + f (B,C) + f (C,A) + f (C,B)
def Q (f : Cell → ℝ) := f (A,D) + f (B,B) + f (B,D) + f (C,B) + f (D,A)
def mono (f : Action → ℝ) (g : Action → ℝ) (s : Cell) := f s.1 * g s.2
def vec (x : Action) (i : Option Bool) : ℝ :=
  match i with
  | none => 1
  | some false => n x.1
  | some true => n x.2

theorem sameTensor (i j : Option Bool) :
    P (mono (fun x => vec x i) (fun y => vec y j)) =
    Q (mono (fun x => vec x i) (fun y => vec y j)) := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    norm_num [P,Q,mono,vec,n,A,B,C,D]

def gainX (x z : Action) (s : Cell) := if s.1 = x then u (z,s.2) - u s else 0
def gainY (y z : Action) (s : Cell) := if s.2 = y then v (s.1,z) - v s else 0

theorem strictX (x z : Action) (hx : x ≠ D) (hz : z ≠ x) : P (gainX x z) < 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [P,gainX,u,U,n,A,B,C,D] at *

theorem strictY (y z : Action) (hy : y ≠ C) (hz : z ≠ y) : Q (gainY y z) < 0 := by
  obtain ⟨a,b⟩ := y
  obtain ⟨c,d⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Q,gainY,v,V,n,A,B,C,D] at *

theorem gap : P (fun s => u s - v s) = 1 ∧ Q (fun s => u s - v s) = 1 := by
  norm_num [P,Q,u,v,U,V,n,A,B,C,D]

#print axioms cellBound
#print axioms jointBound
#print axioms sameTensor
#print axioms strictX
#print axioms strictY
#print axioms gap
end Square

namespace Correlation
section TwoMediators
/- E is the space of one-sided conditional moments (padded if needed).
   R and C compute the observable tensor; W selects the desired report.
   X and Y are the obedient moment polytopes. A and B read the two
   conditional moments of a probability table in D. -/
variable {E F L H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R C : E →L[ℝ] F) (W : F →L[ℝ] L)
    (A B : H →L[ℝ] E) (D : Set H) (X Y : Set E)

def pairSlice (l : L) : Set (E × E) :=
  {p | p.1 ∈ X ∧ p.2 ∈ Y ∧ R p.1 = C p.2 ∧ W (R p.1) = l}

theorem mediatorGap (dc : Convex ℝ D) (dk : IsCompact D)
    (xc : Convex ℝ X) (xk : IsCompact X) (yc : Convex ℝ Y) (yk : IsCompact Y)
    (coherent : ∀ t ∈ D, R (A t) = C (B t)) :
    (∃ x ∈ X, ∃ y ∈ Y, R x = C y ∧ ¬ ∃ t ∈ D,
      A t ∈ X ∧ B t ∈ Y ∧ W (R (A t)) = W (R x)) ↔
    ∃ x ∈ X, ∃ y ∈ Y, R x = C y ∧ ∃ (f : E × E →L[ℝ] ℝ) (u : ℝ),
      (∀ p ∈ pairSlice R C W X Y (W (R x)), f p < u) ∧ ∀ t ∈ D, u < f (A t, B t) := by
  constructor
  · rintro ⟨x,hx,y,hy,hxy,miss⟩
    let S := pairSlice R C W X Y (W (R x))
    have sk : IsCompact S := by
      have he : S = (X ×ˢ Y) ∩ {p : E × E | R p.1 = C p.2 ∧ W (R p.1) = W (R x)} := by
        ext p
        exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
      rw [he]
      apply (xk.prod yk).inter_right
      exact (isClosed_eq (R.continuous.comp continuous_fst)
        (C.continuous.comp continuous_snd)).inter
        (isClosed_eq (W.continuous.comp (R.continuous.comp continuous_fst)) continuous_const)
    have sc : Convex ℝ S := by
      rintro p ⟨hp,hp',ep,gp⟩ q ⟨hq,hq',eq,gq⟩ a b ha hb hab
      refine ⟨xc hp hq ha hb hab, yc hp' hq' ha hb hab, ?_, ?_⟩
      · change R (a • p.1 + b • q.1) = C (a • p.2 + b • q.2)
        rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,ep,eq]
      · change W (R (a • p.1 + b • q.1)) = W (R x)
        rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,gp,gq,← add_smul,hab,one_smul]
    let M := A.prod B
    have hd : Disjoint S (M '' D) := by
      apply Set.disjoint_left.mpr
      rintro _ h ⟨t,ht,rfl⟩
      exact miss ⟨t,ht,h.1,h.2.1,h.2.2.2⟩
    obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_compact_closed sc sk
      (dc.linear_image M.toLinearMap) (dk.image M.continuous).isClosed hd
    exact ⟨x,hx,y,hy,hxy,f,u,hf,fun t ht => hu.trans (hv _ ⟨t,ht,rfl⟩)⟩
  · rintro ⟨x,hx,y,hy,hxy,f,u,hf,hg⟩
    refine ⟨x,hx,y,hy,hxy,?_⟩
    rintro ⟨t,ht,ha,hb,hw⟩
    exact (hg t ht).not_ge (hf (A t,B t) ⟨ha,hb,coherent t ht,hw⟩).le

#print axioms mediatorGap
end TwoMediators
end Correlation
