import Canon.Lemmas.FurtherTheory.RadicalQuotient.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The C*-algebra on the image of a C*-quotient

The image of a C*-quotient by a radical is a closed *-subalgebra of the operators, the form is
positive on its positive operators, and the norm does not depend on the representation.

## Main results

* `FurtherTheory.RadicalQuotient.exists_starSubalgebra`: the image as a closed *-subalgebra.
* `FurtherTheory.RadicalQuotient.form_nonneg_of_nonneg`: positivity for the order of operators.
* `FurtherTheory.RadicalQuotient.norm_eq`: independence of the norm.
-/

namespace FurtherTheory.RadicalQuotient

variable {A : Type*} [Ring A] [Algebra ℂ A] {f : A →ₗ[ℂ] ℂ} {st : A → A}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →ₐ[ℂ] (H →L[ℂ] H)}

/-- The image is a closed *-subalgebra. -/
theorem exists_starSubalgebra (h : Subfactor.IsRadicalCStarQuotient f st π) :
    ∃ S : StarSubalgebra ℂ (H →L[ℂ] H),
      (S : Set (H →L[ℂ] H)) = Set.range π ∧ IsClosed (S : Set (H →L[ℂ] H)) := by
  have := h.finiteDimensional_range
  refine ⟨{ toSubalgebra := π.range
            star_mem' := ?_ }, rfl, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨st a, h.map_adjoint a⟩
  · have : FiniteDimensional ℂ (Subalgebra.toSubmodule π.range) := h.finiteDimensional_range
    exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule π.range)

/-- The form is non-negative at every element whose image is a positive operator. -/
theorem form_nonneg_of_nonneg (h : Subfactor.IsRadicalCStarQuotient f st π) {a : A}
    (ha : 0 ≤ π a) : 0 ≤ (f a).re ∧ (f a).im = 0 := by
  obtain ⟨S, hS, hclosed⟩ := exists_starSubalgebra h
  have haS : π a ∈ S := by rw [← SetLike.mem_coe, hS]; exact ⟨a, rfl⟩
  have hsq : CFC.sqrt (π a) ∈ S := by
    rw [CFC.sqrt_eq_real_sqrt (π a) ha]
    exact cfcₙ_mem (hs := hclosed) (𝕜' := ℂ) Real.sqrt haS
  rw [← SetLike.mem_coe, hS] at hsq
  obtain ⟨c, hc⟩ := hsq
  have h1 : π (a - st c * c) = 0 := by
    rw [map_sub, map_mul, h.map_adjoint, hc, (CFC.sqrt_nonneg (π a)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self (π a) ha, sub_self]
  have h2 := form_eq_zero h h1
  rw [map_sub, sub_eq_zero] at h2
  rw [h2]
  exact h.nonneg c

/-- Two C*-quotients give the same norm: the quotient C*-algebra is unique. -/
theorem norm_eq (h : Subfactor.IsRadicalCStarQuotient f st π) {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {π' : A →ₐ[ℂ] (H' →L[ℂ] H')} (h' : Subfactor.IsRadicalCStarQuotient f st π') (a : A) :
    ‖π a‖ = ‖π' a‖ := by
  obtain ⟨S, hS, hclosed⟩ := exists_starSubalgebra h
  have : IsClosed (S : Set (H →L[ℂ] H)) := hclosed
  have hmem : ∀ x : S, ∃ b, π b = x := fun x => by
    have hx : (x : H →L[ℂ] H) ∈ (S : Set _) := x.2
    rwa [hS] at hx
  choose pre hpre using hmem
  have hwd : ∀ b c : A, π b = π c → π' b = π' c := fun b c hbc => by
    rw [← sub_eq_zero, ← map_sub, h'.ker_eq_radical, ← h.ker_eq_radical, map_sub, hbc, sub_self]
  let φ : S →⋆ₐ[ℂ] (H' →L[ℂ] H') :=
    { toFun := fun x => π' (pre x)
      map_one' := (hwd _ 1 (by rw [hpre, map_one]; rfl)).trans (map_one π')
      map_mul' := fun x y =>
        (hwd _ (pre x * pre y) (by rw [hpre, map_mul, hpre, hpre]; rfl)).trans (map_mul π' _ _)
      map_zero' := (hwd _ 0 (by rw [hpre, map_zero]; rfl)).trans (map_zero π')
      map_add' := fun x y =>
        (hwd _ (pre x + pre y) (by rw [hpre, map_add, hpre, hpre]; rfl)).trans (map_add π' _ _)
      commutes' := fun c =>
        (hwd _ (algebraMap ℂ A c) (by rw [hpre, AlgHom.commutes]; rfl)).trans (π'.commutes c)
      map_star' := fun x =>
        (hwd _ (st (pre x)) (by rw [hpre, h.map_adjoint, hpre]; rfl)).trans (h'.map_adjoint _) }
  have hinj : Function.Injective φ := fun x y hxy => by
    have h1 : π' (pre x) = π' (pre y) := hxy
    have h2 : π (pre x) = π (pre y) := by
      rw [← sub_eq_zero, ← map_sub, h.ker_eq_radical, ← h'.ker_eq_radical, map_sub, h1, sub_self]
    rw [hpre, hpre] at h2
    exact Subtype.ext h2
  have haS : π a ∈ S := by rw [← SetLike.mem_coe, hS]; exact ⟨a, rfl⟩
  calc ‖π a‖ = ‖(⟨π a, haS⟩ : S)‖ := rfl
    _ = ‖φ ⟨π a, haS⟩‖ := (NonUnitalStarAlgHom.norm_map φ hinj _).symm
    _ = ‖π' a‖ := congrArg norm (hwd _ a (hpre _))

end FurtherTheory.RadicalQuotient
