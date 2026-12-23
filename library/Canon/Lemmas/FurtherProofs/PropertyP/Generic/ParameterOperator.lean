/-
Fredholm operators with finitely many parameters.
-/
import Canon.Lemmas.FloerAnalysis.SS.ParametrisedLinear
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Operators with parameters

Let `L` be an operator on the product of a space of parameters and a Banach space, whose restriction
to the second factor is a Fredholm operator.  If `L` is onto, so are all nearby operators.  The
range of `L` is closed, so `L` is onto if only zero is orthogonal to its range.

## Main results

* `FurtherProofs.PropertyP.eventually_surjective_of_isFredholm`: nearby operators.
* `FurtherProofs.PropertyP.surjective_of_forall_inner_eq_zero`: the orthogonal complement.
* `FurtherProofs.PropertyP.isFredholm_of_comp_inr`: the index for finitely many parameters.
-/

open Module Function Filter Topology
open scoped RealInnerProductSpace

namespace FurtherProofs.PropertyP

variable {Λ X Y F : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Nearby operators are onto.** -/
theorem eventually_surjective_of_isFredholm [CompleteSpace Λ] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : Λ × X →L[ℝ] F}
    (hL : Surjective L) (h : (L ∘L .inr ℝ Λ X).IsFredholm) :
    ∀ᶠ L' : Λ × X →L[ℝ] F in 𝓝 L, Surjective L' := by
  set s : (X × Λ) ≃L[ℝ] Λ × X := .prodComm ℝ X Λ
  have h1 : Surjective (L ∘L s.toContinuousLinearMap) := hL.comp s.surjective
  have h2 : ∀ᶠ L' : X × Λ →L[ℝ] F in 𝓝 (L ∘L s.toContinuousLinearMap), Surjective L' :=
    FloerAnalysis.eventually_surjective_of_closedComplemented h1
      (FloerAnalysis.closedComplemented_ker_of_isFredholm_inl _ h1 h)
  have h3 : Continuous fun L' : Λ × X →L[ℝ] F => L' ∘L s.toContinuousLinearMap :=
    continuous_id.clm_comp continuous_const
  filter_upwards [h3.continuousAt.eventually h2] with L' hL'
  exact Surjective.of_comp (g := s) hL'

/-- **An operator is onto if only zero is orthogonal to its range**, provided that the range
contains that of a Fredholm operator. -/
theorem surjective_of_forall_inner_eq_zero [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {T : X →L[ℝ] F} (hT : T.IsFredholm) {L : Y →L[ℝ] F}
    (h : ∀ x, ∃ y, L y = T x) (hL : ∀ w, (∀ y, ⟪w, L y⟫ = 0) → w = 0) : Surjective L := by
  have : FiniteDimensional ℝ (F ⧸ T.range) := hT.finite_coker
  have h1 : IsClosed (L.range : Set F) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hT.isClosed_range
      (by rintro _ ⟨x, rfl⟩; exact h x)
  have h2 : CompleteSpace L.range := h1.completeSpace_coe
  refine LinearMap.range_eq_top.1 ((Submodule.orthogonal_eq_bot_iff).1 ?_)
  refine (Submodule.eq_bot_iff _).2 fun w hw => hL w fun y => ?_
  exact (Submodule.mem_orthogonal' _ w).1 hw _ ⟨y, rfl⟩

/-- **Finitely many parameters raise the index** by their number. -/
theorem isFredholm_of_comp_inr [FiniteDimensional ℝ Λ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Λ × X →L[ℝ] F} (h : (L ∘L .inr ℝ Λ X).IsFredholm) : L.IsFredholm ∧
      L.toLinearMap.index = (L ∘L .inr ℝ Λ X).toLinearMap.index + finrank ℝ Λ := by
  set T := L ∘L .inr ℝ Λ X
  set f : X →ₗ[ℝ] Λ × X := LinearMap.inr ℝ Λ X
  obtain ⟨pkg⟩ := h.nonempty_fredholmPackage
  have h1 : (LinearMap.snd ℝ Λ X).IsQuasiInverse f := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · have h0 : LinearMap.snd ℝ Λ X ∘ₗ f - .id = 0 := sub_eq_zero.2 rfl
      rw [h0]
      exact .zero
    · have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inl ℝ Λ X)).comp_right
        (LinearMap.fst ℝ Λ X)
      refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => Prod.ext ?_ ?_)).mpr h0
      · simp [f]
      · simp [f]
  have h2 : L.IsFredholm := .of_isQuasiInverse (v := .inr ℝ Λ X ∘L pkg.quasiInverse)
    (h1.of_comp_left pkg.isQuasiInverse)
  refine ⟨h2, ?_⟩
  have e : ((Λ × X) ⧸ f.range) ≃ₗ[ℝ] Λ :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inr ℝ Λ X)).trans
      ((LinearMap.fst ℝ Λ X).quotKerEquivOfSurjective Prod.fst_surjective)
  have h3 : FiniteDimensional ℝ ((Λ × X) ⧸ f.range) := e.symm.finiteDimensional
  have h4 : FiniteDimensional ℝ f.ker := by
    rw [LinearMap.ker_eq_bot.2 LinearMap.inr_injective]
    infer_instance
  have h5 : FiniteDimensional ℝ L.toLinearMap.ker := h2.finite_ker
  have h6 : FiniteDimensional ℝ (F ⧸ L.toLinearMap.range) := h2.finite_coker
  have h7 := LinearMap.index_comp (f := f) L.toLinearMap
  have h8 : L.toLinearMap ∘ₗ f = T.toLinearMap := rfl
  have h9 := LinearMap.index_of_injective (f := f) LinearMap.inr_injective
  rw [h8, h9, e.finrank_eq] at h7
  omega

end FurtherProofs.PropertyP
