/-
Fredholm operators for fixed parameters.
-/
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Fredholm operators for fixed parameters

If an operator on pairs of a parameter and a vector is Fredholm, and there are finitely many
parameters, then its restriction to the vectors is Fredholm.

* `FurtherProofs.InstantonKnot.isFredholm_comp_inr`: the operator for fixed parameters.
-/

namespace FurtherProofs.InstantonKnot

/-- **Fredholm operators for fixed parameters**, if there are finitely many of them. -/
theorem isFredholm_comp_inr {Λ X Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {L : Λ × X →L[ℝ] Y} (h : L.IsFredholm) : (L ∘L .inr ℝ Λ X).IsFredholm := by
  set f : X →ₗ[ℝ] Λ × X := LinearMap.inr ℝ Λ X
  obtain ⟨v, hv⟩ := h.exists_isQuasiInverse
  have h1 : (LinearMap.snd ℝ Λ X).IsQuasiInverse f := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · have h0 : LinearMap.snd ℝ Λ X ∘ₗ f - .id = 0 := sub_eq_zero.2 rfl
      rw [h0]
      exact .zero
    · have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inl ℝ Λ X)).comp_right
        (LinearMap.fst ℝ Λ X)
      exact (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x =>
        Prod.ext (by simp [f]) (by simp [f]))).mpr h0
  exact .of_isQuasiInverse (v := .snd ℝ Λ X ∘L v) (h1.comp hv)

end FurtherProofs.InstantonKnot
