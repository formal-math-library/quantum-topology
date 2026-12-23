/-
Existence of the inverse of a conditional expectation.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Intertwiner

/-!
# Existence of the inverse of a conditional expectation

The supremum over contractive rows is a normal faithful semifinite operator-valued weight, hence
the inverse of a normal faithful conditional expectation exists.

## Main results

* `FurtherNotions.kosakiIndex.isInverseWeight_inverseWeight`: the inverse exists.
-/

universe u

open scoped InnerProductSpace ENNReal NNReal
open VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- The form of an operator is at most its inverse. -/
theorem vectorWeight_le_inverseWeight (hE : Subfactor.IsExpectation N M E) (x : H →L[ℂ] H)
    (ζ : H) : vectorWeight ζ x ≤ inverseWeight M E x ζ := by
  rw [vectorWeight_eq]
  refine (isContractiveRow_unit (M := M) (one_mem M) fun v => ?_).ofReal_rowForm_le x ζ
  rw [star_one, one_mul, hE.map_one, one_apply_eq_self]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) v).le

/-- **The inverse is semifinite.** -/
theorem eq_zero_of_forall_inverseWeight_le (hE : Subfactor.IsExpectation N M E)
    (hn : Subfactor.IsNormalOn M E) (hf : Subfactor.IsFaithfulOn M E) {ζ : H}
    (h : ∀ x ∈ N.commutant, (∃ r : ℝ≥0, ∀ η,
      inverseWeight M E (star x * x) η ≤ r * ‖η‖ₑ ^ 2) → x ζ = 0) : ζ = 0 := by
  obtain ⟨K, _, _, _, π, V, D⟩ := exists_isDilation hE
  have hp := isStarProjection_cyclicProjection M.commutant ζ
  have hpM := cyclicProjection_commutant_mem M ζ
  -- the operators `V⋆ T` vanish at `ζ`, hence `V⋆ π(p) = 0`
  have h1 : ∀ u, V.adjoint (π ⟨_, hpM⟩ u) = 0 := fun u => by
    refine closure_minimal (t := {w | V.adjoint w = 0}) ?_
      (isClosed_eq V.adjoint.continuous continuous_const)
      (apply_cyclicProjection_mem_closure (D.isNormalMap hE hn) ζ u)
    rintro _ ⟨T, hT, rfl⟩
    refine h (V.adjoint ∘L T) (D.adjoint_comp_mem hE hT) ⟨‖T‖₊ ^ 2, fun η => ?_⟩
    refine (D.inverseWeight_le hT η).trans ?_
    rw [ENNReal.coe_pow, ← mul_pow, ← enorm_eq_nnnorm]
    gcongr
    exact T.le_opENorm η
  have h2 : E (star (cyclicProjection M.commutant ζ) * cyclicProjection M.commutant ζ) = 0 := by
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [zero_apply, ← D.inner_eq ⟨_, hpM⟩ w v, ← ContinuousLinearMap.adjoint_inner_right, h1]
  have h3 := cyclicProjection_apply (one_mem M.commutant) ζ
  rw [hf _ hpM h2, zero_apply, one_apply_eq_self] at h3
  exact h3.symm

/-- **Existence**: a normal faithful conditional expectation has an inverse. -/
theorem isInverseWeight_inverseWeight (hE : Subfactor.IsExpectation N M E)
    (hn : Subfactor.IsNormalOn M E) (hf : Subfactor.IsFaithfulOn M E) :
    IsInverseWeight N M E (inverseWeight M E) :=
  ⟨hE, hn, hf,
    ⟨fun _ hx => mem_commutant_iff.2 fun g hg => mem_commutant_iff.1 hx g (hE.le hg),
      fun _ hx h0 => isExtendedPositive_inverseWeight hE hx h0, isNormalWeight_inverseWeight hE,
      fun _ ha x _ _ => inverseWeight_conj ha x, fun x _ h0 h => eq_zero_of_vectorWeight h0 fun ζ =>
        nonpos_iff_eq_zero.1 ((vectorWeight_le_inverseWeight hE x ζ).trans_eq (congrFun h ζ)),
      fun _ => eq_zero_of_forall_inverseWeight_le hE hn hf⟩,
    fun _ hφ _ _ _ ha h => inverseWeight_eq_spatialForm hE hf hφ ha h⟩

end FurtherNotions.kosakiIndex

end
