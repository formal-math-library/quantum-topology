/-
Parallel sections in the cokernel of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Cokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs

/-!
# Parallel sections and the index

Parallel sections with imaginary values lie in the cokernel of the deformation operator on one-forms
with imaginary values over a closed four-manifold.  So the index is at most the dimension of the
kernel minus that of the space of these sections.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.index_imaginaryForms_nonpos`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M]

/-- **The index is not positive** if the kernel has at most the dimension of the space of the
parallel sections with imaginary values. -/
theorem index_imaginaryForms_nonpos
    (h : finrank ℝ (F.imaginaryForms.diracOperator imaginarySymbol 0).ker ≤
      finrank ℝ ↥(F.parallelSections ⊓ Submodule.pi univ fun _ : M => imaginary)) :
    (F.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index ≤ 0 := by
  have hF := F.isParallelSymbol_imaginarySymbol
  have hγ := isDiracSymbol_imaginarySymbol
  have h0 : F.imaginaryValues.formalAdjoint imaginarySymbol 0 = F.imaginaryValues.diracOperator
      (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) 0 := by
    simp [MetricBundle.formalAdjoint]
  -- parallel sections are in the kernel of the adjoint operator
  have h1 : F.imaginaryValues.jetGradient.ker ≤
      (F.imaginaryValues.formalAdjoint imaginarySymbol 0).ker := fun J hJ => by
    have h2 : F.imaginaryValues.jetGradient J = 0 := hJ
    show F.imaginaryValues.formalAdjoint imaginarySymbol 0 J = 0
    simp [h0, MetricBundle.diracOperator, h2]
  have h2 : FiniteDimensional ℝ (F.imaginaryValues.formalAdjoint imaginarySymbol 0).ker :=
    h0 ▸ (hF.adjoint.isFredholm_of_compactSpace hγ.adjoint 0).1.finite_ker
  have h3 := Submodule.finrank_mono h1
  rw [MetricBundle.finrank_ker_jetGradient] at h3
  -- imaginary sections as pairs
  obtain ⟨N, hN, hN'⟩ := F.exists_isParallel_single
  have h4 := (MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)).comp hN
  have h5 : finrank ℝ ↥(F.parallelSections ⊓ Submodule.pi univ fun _ : M => imaginary) ≤
      finrank ℝ F.imaginaryValues.parallelSections := by
    have := F.imaginaryValues.finite_parallelSections
    let Φ : ↥(F.parallelSections ⊓ Submodule.pi univ fun _ : M => imaginary) →ₗ[ℝ]
        F.imaginaryValues.parallelSections :=
      { toFun := fun f => ⟨fun x => imaginaryPart (N (f.1 x)), h4.mem_parallelSections f.2.1⟩
        map_add' := fun f g => Subtype.ext (funext fun x =>
          (congrArg imaginaryPart (map_add N (f.1 x) (g.1 x))).trans (map_add _ _ _))
        map_smul' := fun c f => Subtype.ext (funext fun x =>
          (congrArg imaginaryPart (map_smul N c (f.1 x))).trans (map_smul _ _ _)) }
    refine Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
    refine Subtype.ext (funext fun x => ?_)
    have h5 : imaginaryPart (N (f.1 x)) = 0 := congrFun (congrArg Subtype.val hf) x
    have h6 : toForm (imaginaryPart (N (f.1 x))) = N (f.1 x) := toForm_imaginaryPart fun i => by
      rw [hN']
      obtain rfl | h := eq_or_ne i 0
      · exact f.2.2 x (mem_univ x)
      · simp [h]
    rw [h5, map_zero, hN'] at h6
    simpa using congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => p 0) h6.symm
  rw [(hF.isFredholm_of_compactSpace hγ 0).2]
  omega

end FurtherProofs.InstantonKnot.QuaternionBundle
