/-
The index of a Fredholm operator with added unknowns and equations.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The index of a bordered operator

Finitely many added unknowns raise the index of a Fredholm operator by their number, and finitely
many added equations lower it.

## Main results

* `ScaledHalfPlane.isFredholm_coprod`: added unknowns.
* `ScaledHalfPlane.isFredholm_prod`: added equations.
* `ScaledHalfPlane.isFredholm_border`: the operator with its border.
-/

open Module
open LinearMap.FiniteRangeSetoid (equiv_iff_hasNoetherianRange)
open scoped LinearMap.FiniteRangeSetoid

noncomputable section

namespace ScaledHalfPlane

variable {V W U Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {A : V →L[ℝ] W}

/-- **Added unknowns** raise the index. -/
theorem isFredholm_coprod (hA : A.IsFredholm) (Ψ : U →L[ℝ] W) : (A.coprod Ψ).IsFredholm ∧
    (A.coprod Ψ).toLinearMap.index = A.toLinearMap.index + finrank ℝ U := by
  obtain ⟨v, hv, hv'⟩ := hA.exists_isQuasiInverse
  have hT : (A.coprod Ψ).IsFredholm := by
    refine .of_isQuasiInverse (v := (ContinuousLinearMap.inl ℝ V U).comp v)
      ⟨equiv_iff_hasNoetherianRange.2 ?_, equiv_iff_hasNoetherianRange.2 ?_⟩
    · have h1 := ((equiv_iff_hasNoetherianRange.1 hv).comp_left
        (LinearMap.inl ℝ V U)).comp_right (LinearMap.fst ℝ V U)
      have h2 : ((LinearMap.inl ℝ V U ∘ₗ v.toLinearMap ∘ₗ Ψ.toLinearMap - LinearMap.inr ℝ V U) ∘ₗ
          LinearMap.snd ℝ V U).HasNoetherianRange :=
        LinearMap.HasNoetherianRange.of_isNoetherian_dom.comp_right _
      refine (congrArg LinearMap.HasNoetherianRange (LinearMap.ext fun x => ?_)).mpr (h1.add h2)
      simp [← sub_eq_add_neg, Prod.ext_iff]
      abel
    · refine (congrArg LinearMap.HasNoetherianRange (LinearMap.ext fun x => ?_)).mpr
        (equiv_iff_hasNoetherianRange.1 hv')
      simp
  refine ⟨hT, ?_⟩
  have := hT.finite_ker
  have := hT.finite_coker
  let e : ((V × U) ⧸ (LinearMap.inl ℝ V U).range) ≃ₗ[ℝ] U :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ℝ V U)).trans
      ((LinearMap.snd ℝ V U).quotKerEquivOfSurjective Prod.snd_surjective)
  have := e.symm.finiteDimensional
  have : FiniteDimensional ℝ (LinearMap.inl ℝ V U).ker := by
    rw [LinearMap.ker_eq_bot.2 LinearMap.inl_injective]
    infer_instance
  rw [show A.toLinearMap = (A.coprod Ψ).toLinearMap ∘ₗ LinearMap.inl ℝ V U by ext; simp,
    LinearMap.index_comp, LinearMap.index_of_injective (f := LinearMap.inl ℝ V U)
      LinearMap.inl_injective, e.finrank_eq]
  ring

/-- **Added equations** lower the index. -/
theorem isFredholm_prod (hA : A.IsFredholm) (E : V →L[ℝ] Q) : (A.prod E).IsFredholm ∧
    (A.prod E).toLinearMap.index = A.toLinearMap.index - finrank ℝ Q := by
  obtain ⟨v, hv, hv'⟩ := hA.exists_isQuasiInverse
  have hT : (A.prod E).IsFredholm := by
    refine .of_isQuasiInverse (v := v.comp (.fst ℝ W Q))
      ⟨equiv_iff_hasNoetherianRange.2 ?_, equiv_iff_hasNoetherianRange.2 ?_⟩
    · refine (congrArg LinearMap.HasNoetherianRange (LinearMap.ext fun x => ?_)).mpr
        (equiv_iff_hasNoetherianRange.1 hv)
      simp
    · have h1 := ((equiv_iff_hasNoetherianRange.1 hv').comp_left
        (LinearMap.inl ℝ W Q)).comp_right (LinearMap.fst ℝ W Q)
      have h2 : (LinearMap.inr ℝ W Q ∘ₗ (E.toLinearMap ∘ₗ v.toLinearMap ∘ₗ LinearMap.fst ℝ W Q -
          LinearMap.snd ℝ W Q)).HasNoetherianRange :=
        LinearMap.HasNoetherianRange.of_isNoetherian_rng.comp_left _
      refine (congrArg LinearMap.HasNoetherianRange (LinearMap.ext fun x => ?_)).mpr (h1.add h2)
      simp [Prod.ext_iff]
  refine ⟨hT, ?_⟩
  have := hT.finite_ker
  have := hT.finite_coker
  let e : (LinearMap.fst ℝ W Q).ker ≃ₗ[ℝ] Q :=
    (LinearEquiv.ofEq _ _ (LinearMap.range_inr ℝ W Q).symm).trans
      (LinearEquiv.ofInjective (LinearMap.inr ℝ W Q) LinearMap.inr_injective).symm
  have := e.symm.finiteDimensional
  have : FiniteDimensional ℝ (W ⧸ (LinearMap.fst ℝ W Q).range) := by
    rw [LinearMap.range_eq_top.2 Prod.fst_surjective]
    infer_instance
  rw [show A.toLinearMap = LinearMap.fst ℝ W Q ∘ₗ (A.prod E).toLinearMap by ext; simp,
    LinearMap.index_comp, LinearMap.index_of_surjective (f := LinearMap.fst ℝ W Q)
      Prod.fst_surjective, e.finrank_eq]
  ring

/-- **The index with a border.** -/
theorem isFredholm_border (hA : A.IsFredholm) (Ψ : U →L[ℝ] W) (E : V →L[ℝ] Q) :
    let T : V × U →L[ℝ] W × Q := (A.coprod Ψ).prod (E.comp (.fst ℝ V U))
    T.IsFredholm ∧ T.toLinearMap.index = A.toLinearMap.index + finrank ℝ U - finrank ℝ Q := by
  obtain ⟨h1, h2⟩ := isFredholm_coprod hA Ψ
  obtain ⟨h3, h4⟩ := isFredholm_prod h1 (E.comp (.fst ℝ V U))
  exact ⟨h3, by rw [h4, h2]⟩

end ScaledHalfPlane

end
