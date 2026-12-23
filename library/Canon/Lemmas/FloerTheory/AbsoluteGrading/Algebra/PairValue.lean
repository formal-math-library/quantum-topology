/-
The value of a pair of Lagrangian systems at its centred class.
-/
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.LinearCombination

/-!
# The centred value of a pair of systems

Let `w` be an alternating form on a vector space `H` over a field of characteristic zero, the
intersection form of a surface, and let `La`, `Lb` be isotropic subspaces, the spans of two systems
of circles.  The winding of a field along the circles of a system is the functional
`A ↦ -w A ka` of a vector `ka`.  An intersection point of the two systems gives chains along them
with difference in a class `l` and a number `g`.  When whole circles `A ∈ La`, `B ∈ Lb` are added
to the chains, `l` becomes `l + A - B` and `g` grows by `chainShift w ka kb l A B`.

The structure of the point is torsion exactly when some such `A`, `B` take `l` to the centre
`(ka - kb) / 2`.  The value of `g` there does not depend on `A`, `B`; with the term `w ka kb / 4`
added it is the part of the absolute grading that is local in the point.

## Main definitions

* `FloerTheory.AbsoluteGrading.centre`, `FloerTheory.AbsoluteGrading.IsCentred`: the centre of a pair
  and the classes that reach it.
* `FloerTheory.AbsoluteGrading.chainShift`: the growth of `g` when whole circles are added.
* `FloerTheory.AbsoluteGrading.pairValue`: the centred value.

## Main results

* `FloerTheory.AbsoluteGrading.pairValue_chainShift`: adding whole circles keeps the value.
* `FloerTheory.AbsoluteGrading.pairValue_sub_pairValue`: for two points with one class the values
  differ as the numbers do.
* `FloerTheory.AbsoluteGrading.isCentred_iff_chainShift_diag`: for Lagrangians of a nondegenerate
  form, a class reaches the centre exactly when adding the same class to both chains keeps `g`.
-/

open Module LinearMap.BilinForm

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- The centre `(ka - kb) / 2` of the pair of systems with winding vectors `ka`, `kb`. -/
def centre (ka kb : H) : H := (2 : K)⁻¹ • (ka - kb)

/-- The class `l` is taken to the centre of the pair by adding whole circles. -/
def IsCentred (La Lb : Submodule K H) (ka kb l : H) : Prop :=
  ∃ A ∈ La, ∃ B ∈ Lb, l + A - B = centre (K := K) ka kb

variable (w : LinearMap.BilinForm K H)

/-- The growth of the number of a point with class `l` when the whole circles `A`, `B` are added
to its two chains. -/
def chainShift (ka kb l A B : H) : K := w A (l - ka) + w B (l + kb) - w A B

open Classical in
/-- The centred value of a point with class `l` and number `g`, zero if the class does not reach
the centre. -/
def pairValue (La Lb : Submodule K H) (ka kb l : H) (g : K) : K :=
  if h : IsCentred La Lb ka kb l then
    g + chainShift w ka kb l h.choose h.choose_spec.2.choose + w ka kb / 4
  else 0

variable {w} {La Lb : Submodule K H} {ka kb l : H} {g : K}

/-- Adding whole circles twice grows the number by the sum of the two growths. -/
theorem chainShift_add (hw : w.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
    (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0) {A A' B B' : H} (hA : A ∈ La) (hA' : A' ∈ La)
    (hB : B ∈ Lb) (hB' : B' ∈ Lb) :
    chainShift w ka kb l (A + A') (B + B') =
      chainShift w ka kb l A B + chainShift w ka kb (l + A - B) A' B' := by
  simp only [chainShift, map_add, map_sub, LinearMap.add_apply]
  linear_combination -hLa A' hA' A hA + hLb B' hB' B hB + hw.neg_eq A B'

/-- Adding the same class to both chains grows the number by the pairing with
`2 l - ka + kb`. -/
theorem chainShift_diag (hw : w.IsAlt) (m : H) :
    chainShift w ka kb l m m = w m ((2 : K) • l - ka + kb) := by
  simp only [chainShift, map_add, map_sub, map_smul, hw.self_eq_zero, smul_eq_mul]
  ring

/-- The centre changes sign with the order of the pair. -/
theorem centre_swap : centre (K := K) kb ka = -centre (K := K) ka kb := by
  rw [centre, centre, ← smul_neg, neg_sub]

/-- Two centres with a common system add up. -/
theorem centre_add (ka kb kc : H) :
    centre (K := K) ka kb + centre (K := K) kb kc = centre (K := K) ka kc := by
  rw [centre, centre, centre, ← smul_add, sub_add_sub_cancel]

/-- A class that reaches the centre does so after adding whole circles. -/
theorem IsCentred.add_sub (h : IsCentred La Lb ka kb l) {A B : H} (hA : A ∈ La) (hB : B ∈ Lb) :
    IsCentred La Lb ka kb (l + A - B) := by
  obtain ⟨A', hA', B', hB', h⟩ := h
  exact ⟨A' - A, sub_mem hA' hA, B' - B, sub_mem hB' hB, by rw [← h]; abel⟩

variable [CharZero K]

/-- A class reaches the centre exactly when `2 l - ka + kb` lies in the sum of the two
subspaces. -/
theorem isCentred_iff_mem_sup :
    IsCentred La Lb ka kb l ↔ (2 : K) • l - ka + kb ∈ La ⊔ Lb := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · rintro ⟨A, hA, B, hB, h⟩
    rw [Submodule.mem_sup]
    refine ⟨-((2 : K) • A), La.neg_mem (La.smul_mem _ hA), (2 : K) • B, Lb.smul_mem _ hB, ?_⟩
    have h' : (2 : K) • (l + A - B) = ka - kb := by rw [h, centre, smul_inv_smul₀ h2]
    rw [smul_sub, smul_add] at h'
    linear_combination (norm := module) -h'
  · intro h
    obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.1 h
    refine ⟨-((2 : K)⁻¹ • a), La.neg_mem (La.smul_mem _ ha), (2 : K)⁻¹ • b, Lb.smul_mem _ hb, ?_⟩
    have h' : (2 : K)⁻¹ • (a + b) = (2 : K)⁻¹ • ((2 : K) • l - ka + kb) := by rw [h]
    rw [smul_add, smul_add, smul_sub, inv_smul_smul₀ h2] at h'
    rw [centre, smul_sub]
    linear_combination (norm := module) -h'

variable (hw : w.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
  (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0)

include hw hLa hLb in
/-- The centred value is computed by any whole circles that take the class to the centre. -/
theorem pairValue_eq {A B : H} (hA : A ∈ La) (hB : B ∈ Lb)
    (h : l + A - B = centre (K := K) ka kb) :
    pairValue w La Lb ka kb l g = g + chainShift w ka kb l A B + w ka kb / 4 := by
  have hc : IsCentred La Lb ka kb l := ⟨A, hA, B, hB, h⟩
  rw [pairValue, dif_pos hc]
  obtain ⟨hA₀, hB₀, h₀⟩ := And.intro hc.choose_spec.1 hc.choose_spec.2.choose_spec
  generalize hc.choose_spec.2.choose = B₀ at hB₀ h₀ ⊢
  generalize hc.choose = A₀ at hA₀ h₀ ⊢
  have hm : A₀ - A = B₀ - B := by linear_combination (norm := module) h₀ - h
  have key := chainShift_add (ka := ka) (kb := kb) (l := l) hw hLa hLb hA (sub_mem hA₀ hA) hB
    (sub_mem hB₀ hB)
  rw [add_sub_cancel, add_sub_cancel, ← hm, chainShift_diag hw, h, centre,
    smul_inv_smul₀ two_ne_zero] at key
  rw [key, show ka - kb - ka + kb = 0 by abel, map_zero, add_zero]

include hw hLa hLb in
/-- The centred value is unchanged when whole circles are added to the chains of the point. -/
theorem pairValue_chainShift {A B : H} (hA : A ∈ La) (hB : B ∈ Lb)
    (h : IsCentred La Lb ka kb l) :
    pairValue w La Lb ka kb (l + A - B) (g + chainShift w ka kb l A B) =
      pairValue w La Lb ka kb l g := by
  obtain ⟨A', hA', B', hB', h'⟩ := h.add_sub hA hB
  rw [pairValue_eq hw hLa hLb hA' hB' h',
    pairValue_eq hw hLa hLb (add_mem hA hA') (add_mem hB hB') (by rw [← h']; abel),
    chainShift_add hw hLa hLb hA hA' hB hB']
  ring

include hw hLa hLb in
/-- Two points with the same class have centred values that differ as their numbers do. -/
theorem pairValue_sub_pairValue (h : IsCentred La Lb ka kb l) (g g' : K) :
    pairValue w La Lb ka kb l g - pairValue w La Lb ka kb l g' = g - g' := by
  obtain ⟨A, hA, B, hB, h⟩ := h
  rw [pairValue_eq hw hLa hLb hA hB h, pairValue_eq hw hLa hLb hA hB h]
  ring

include hw hLa hLb in
/-- The centred value changes sign with the order of the pair. -/
theorem pairValue_swap (h : IsCentred La Lb ka kb l) :
    pairValue w Lb La kb ka (-l) (-g) = -pairValue w La Lb ka kb l g := by
  obtain ⟨A, hA, B, hB, h⟩ := h
  rw [pairValue_eq hw hLa hLb hA hB h,
    pairValue_eq hw hLb hLa hB hA (by rw [centre_swap, ← h]; abel)]
  simp only [chainShift, map_sub, map_add, map_neg]
  linear_combination hw.neg_eq A B + (1 / 4 : K) * (-hw.neg_eq ka kb)

include hw hLa hLb in
/-- When the windings of both systems change by the values of `w h`, and the number of the point
by the value at its class, the centred value changes by a difference of a term of each system. -/
theorem pairValue_add_winding (hl : IsCentred La Lb ka kb l) (h : H) :
    pairValue w La Lb (ka + h) (kb + h) l (g + w h l) =
      pairValue w La Lb ka kb l g + (w h ka - w h kb) / 4 := by
  obtain ⟨A, hA, B, hB, e⟩ := hl
  have hcen : centre (K := K) (ka + h) (kb + h) = centre (K := K) ka kb := by
    rw [centre, centre, add_sub_add_right_eq_sub]
  rw [pairValue_eq hw hLa hLb hA hB e, pairValue_eq hw hLa hLb hA hB (e.trans hcen.symm)]
  have hwh : w h l + w h A - w h B = (2 : K)⁻¹ * (w h ka - w h kb) := by
    rw [← map_add, ← map_sub, e, centre, map_smul, map_sub, smul_eq_mul]
  simp only [chainShift, map_add, map_sub, LinearMap.add_apply, hw.self_eq_zero]
  linear_combination hwh + hw.neg_eq h A - hw.neg_eq h B + (1 / 4 : K) * (-hw.neg_eq h ka)

include hw hLa hLb in
/-- A class reaches the centre of a pair of Lagrangians of a nondegenerate form exactly when
adding any common class of the two subspaces to both chains keeps the number of the point. -/
theorem isCentred_iff_chainShift_diag [FiniteDimensional K H] (hn : w.Nondegenerate)
    (ha : w.orthogonal La = La) (hb : w.orthogonal Lb = Lb) :
    IsCentred La Lb ka kb l ↔ ∀ m ∈ La ⊓ Lb, chainShift w ka kb l m m = 0 := by
  have he : w.orthogonal (La ⊓ Lb) = La ⊔ Lb := by
    have h : w.orthogonal (La ⊔ Lb) = La ⊓ Lb := by
      refine le_antisymm ((le_inf (orthogonal_le le_sup_left) (orthogonal_le le_sup_right)).trans_eq
        (by rw [ha, hb])) fun m hm n hn' => ?_
      obtain ⟨a, haa, b, hbb, rfl⟩ := Submodule.mem_sup.1 hn'
      show w (a + b) m = 0
      rw [map_add, LinearMap.add_apply, hLa a haa m hm.1, hLb b hbb m hm.2, add_zero]
    rw [← h, orthogonal_orthogonal hn hw.isRefl]
  rw [isCentred_iff_mem_sup, ← he]
  exact forall₂_congr fun m _ => by rw [chainShift_diag hw]

end FloerTheory.AbsoluteGrading
