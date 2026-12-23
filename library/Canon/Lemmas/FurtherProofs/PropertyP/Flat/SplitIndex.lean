/-
The index of the deformation operator on manifolds with a parallel field.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.OddTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitKernel

/-!
# The index on manifolds with a parallel field

If a field of the frame is parallel, its symbol carries the kernel of the deformation operator of
the connection zero onto that of the formal adjoint.  So the index is zero.

## Main results

* `FurtherProofs.PropertyP.index_twistedOperator_eq`: the index in terms of two kernels.
* `FurtherProofs.PropertyP.IsParallelField.index_zero_eq`: the index at the connection zero.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {he : IsLocalFrameOn I E ∞ e univ} {r : G → V →L[ℝ] V}
  {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}

/-- **The index** is the difference of the dimensions of the kernels of the operator and of its
formal adjoint. -/
theorem index_twistedOperator_eq {τ : M → ℝ} (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hF : IsFredholm (twistedOperator ht h he b)) :
    (twistedOperator ht h he b).toLinearMap.index = finrank ℝ (twistedOperator ht h he b).ker -
      finrank ℝ (twistedAdjoint ht h hN b).ker := by
  have : CompleteSpace ↥(twistedOperator ht h he b).range := hF.isClosed_range.completeSpace_coe
  have h1 : (twistedAdjoint ht h hN b).ker.map (twistedValue s W₀ he).toLinearMap =
      (twistedOperator ht h he b).rangeᗮ := by
    ext w
    exact (mem_orthogonal_range_twistedOperator hτ ht h hN w).symm
  have h2 : Function.Injective (twistedValue s W₀ he) := fun J K hJK =>
    Subtype.ext (injective_jetValue he (congrArg Subtype.val hJK))
  have h3 := (Submodule.equivMapOfInjective (twistedValue s W₀ he).toLinearMap h2
    (twistedAdjoint ht h hN b).ker).finrank_eq
  rw [h1] at h3
  rw [LinearMap.index, h3, ← (Submodule.quotientEquivOfIsCompl _ _
    (Submodule.isCompl_orthogonal
      (K := (twistedOperator ht h he b).range))).finrank_eq]

end Operator

variable {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {p : Fin 4}

/-- **The index at the connection zero** vanishes if there is a parallel field. -/
theorem IsParallelField.index_zero_eq (hp : IsParallelField he p) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) (ht : IsTwist e q) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (hF : IsFredholm (deformationOperator ht h0 hm)) :
    (deformationOperator ht h0 hm).toLinearMap.index = 0 := by
  have hs := ht.isTwistedSymbol_deformationSymbol
  have hB := ht.isTwistedField_deformationPotential (he := he) h0
  have hB' : IsTwistedField (fun x => ContinuousLinearMap.adjoint (deformationPotential he 0 x))
      (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
    hB.adjoint_of_starProjection hs.source hs.target fun x v => by
      rw [starProjection_imaginaryForms, starProjection_imaginaryForms]
      exact deformationPotential_zero_mapForm he x imaginaryPart v
  have h1 := hp.isSplitField.finrank_ker_eq ht hs hN hm hB hB'.mem hτ (B := 0)
    ⟨fun J u => inner_zero_right _, fun u v => (inner_zero_right _).trans
      (neg_eq_zero.2 (inner_zero_right _)).symm⟩
  rw [add_zero, sub_zero] at h1
  rw [deformationOperator, index_twistedOperator_eq hτ ht hs hN hF, h1, sub_self]

end FurtherProofs.PropertyP
