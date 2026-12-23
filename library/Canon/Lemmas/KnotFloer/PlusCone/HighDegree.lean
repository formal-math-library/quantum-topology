/-
The regions of the surgery formula in high degrees.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# Regions in high degrees

A knot complex has finitely many generators, so in every degree above a bound linear in `max 0 s`
the complexes `A⁺ₛ`, `B⁺` and `C{j ≥ s}` have the same basis.  The projections between them and
their translations by powers of `U` are then bijective on chains of such a degree.

## Main results

* `KnotFloer.PlusCone.exists_degreeBound`: the bound, and the bound from below.
* `KnotFloer.PlusCone.projection_shift_apply`, `exists_preimage_shift`, `eq_zero_of_shift`: a
  translation of basis elements that meets both regions is bijective.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*}

/-- Multiplication by `U ^ 0` is the identity. -/
theorem infinityShift_zero : infinityShift G 0 = LinearMap.id := by
  refine Finsupp.lhom_ext fun p a => ?_
  simp [infinityShift]

/-- The coefficient of a projected translation at the translate of a basis element. -/
theorem projection_shift_apply (k : ℤ) (P Q : Set (G × ℤ)) (v : P →₀ ZMod 2) (p : P)
    (h : (p.1.1, p.1.2 - k) ∈ Q) :
    projection (infinityShift G k) P Q v ⟨(p.1.1, p.1.2 - k), h⟩ = v p := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, Finsupp.add_apply, hu, hw]
  | single r a =>
    rw [← smul_single_one r a, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    refine congrArg (a • ·) ?_
    by_cases hr : (r.1.1, r.1.2 - k) ∈ Q
    · rw [projection_shift_single k P Q r hr, single_apply, single_apply]
      exact if_congr (by simp [Subtype.ext_iff, Prod.ext_iff]) rfl rfl
    · rw [projection_shift_single_eq_zero k P Q r hr, single_eq_of_ne fun e => hr (by subst e; exact h)]
      rfl

variable (M : G → ℤ)

/-- A combination of basis elements of degree `e` whose translates lie in the target is zero as
soon as its projected translate is. -/
theorem eq_zero_of_shift {k e : ℤ} {P Q : Set (G × ℤ)}
    (hPQ : ∀ p ∈ P, infinityGrading M p = e → (p.1, p.2 - k) ∈ Q) {v : P →₀ ZMod 2}
    (hv : v ∈ supported (ZMod 2) (ZMod 2) {p : P | infinityGrading M p.1 = e})
    (h : projection (infinityShift G k) P Q v = 0) : v = 0 := by
  refine Finsupp.ext fun p => ?_
  by_contra hp
  have hQ := hPQ p.1 p.2 (hv (mem_support_iff.2 hp))
  rw [← projection_shift_apply k P Q v p hQ, h] at hp
  exact hp rfl

/-- A combination of basis elements of degree `e - 2 k` whose translates back lie in the source is
the projected translate of one of degree `e`. -/
theorem exists_preimage_shift {k e : ℤ} {P Q : Set (G × ℤ)}
    (hQP : ∀ q ∈ Q, infinityGrading M q = e - 2 * k → (q.1, q.2 + k) ∈ P) {w : Q →₀ ZMod 2}
    (hw : w ∈ supported (ZMod 2) (ZMod 2) {q : Q | infinityGrading M q.1 = e - 2 * k}) :
    ∃ v ∈ supported (ZMod 2) (ZMod 2) {p : P | infinityGrading M p.1 = e},
      projection (infinityShift G k) P Q v = w := by
  rw [supported_eq_span_single] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨single ⟨(q.1.1, q.1.2 + k), hQP q.1 q.2 hq⟩ 1, single_mem_supported _ _ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, infinityGrading] at hq ⊢
      omega
    · rw [projection_shift_single k P Q _ (by
        show (q.1.1, q.1.2 + k - k) ∈ Q
        rw [add_sub_cancel_right]
        exact q.2)]
      congr 1
      exact Subtype.ext (by simp)
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨v + u, add_mem hv hu, map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨a • v, Submodule.smul_mem _ a hv, map_smul _ a v⟩

/-- In every degree at least `K + 2 max 0 s` the basis elements of the full complex have levels
`i ≥ 0` and `j ≥ s`. -/
def IsDegreeBound (C : KnotComplex G) (K : ℤ) : Prop :=
  0 ≤ K ∧ ∀ (p : G × ℤ) (s : ℤ), K + 2 * max 0 s ≤ infinityGrading C.maslov p →
    0 ≤ p.2 ∧ s ≤ p.2 + C.alexander p.1

/-- A bound on the degrees exists. -/
theorem exists_degreeBound (C : KnotComplex G) : ∃ K : ℤ, IsDegreeBound C K := by
  have := C.finite_generator
  obtain ⟨K, hK⟩ := (Set.finite_range fun x => C.maslov x + 2 * |C.alexander x| + 1).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun p s hp => ?_⟩
  have h1 : C.maslov p.1 + 2 * |C.alexander p.1| + 1 ≤ K := hK ⟨p.1, rfl⟩
  have h2 := neg_abs_le (C.alexander p.1)
  have h3 := le_abs_self (C.alexander p.1)
  have h4 := le_max_left K 0
  have h5 := le_max_left (0 : ℤ) s
  have h6 := le_max_right (0 : ℤ) s
  simp only [infinityGrading] at hp
  omega

/-- The degrees of the basis elements of `A⁺ₛ` are bounded below. -/
theorem exists_degreeLowerBound (C : KnotComplex G) (s : ℤ) :
    ∃ L : ℤ, ∀ p ∈ regionBasis C.alexander (aRegion s), L ≤ infinityGrading C.maslov p := by
  have := C.finite_generator
  obtain ⟨L, hL⟩ := (Set.finite_range fun x =>
    C.maslov x + 2 * min 0 (s - C.alexander x)).bddBelow
  refine ⟨L, fun p hp => ?_⟩
  have h1 : L ≤ C.maslov p.1 + 2 * min 0 (s - C.alexander p.1) := hL ⟨p.1, rfl⟩
  simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hp
  simp only [infinityGrading]
  omega

end KnotFloer.PlusCone
