import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator

/-!
# The symbol is compatible with the actions

* `FurtherProofs.PropertyP.isTwistedField_symbolAt`: the symbol at the differential of an
  invariant function is compatible with the actions.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [MulAction G M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {s : G → W →L[ℝ] W}
  {W₀ : Submodule ℝ W} {γ : ι → V →L[ℝ] W} {q : G → ℍ[ℝ]} {τ θ : M → ℝ}

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The symbol at the differential of an invariant function is compatible with the actions. -/
theorem isTwistedField_symbolAt (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) :
    IsTwistedField (symbolAt e γ θ) r V₀ s W₀ where
  mem x v hv := by
    rw [symbolAt, FunLike.coe_sum, Finset.sum_apply]
    exact W₀.sum_mem fun i _ => W₀.smul_mem _ ((h.mem_iff i v).2 hv)
  smul g x v := by
    have h1 : ∀ i, frameDeriv e i θ (g • x) = frameDeriv e i θ x := fun i => by
      have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := θ)
        (hθ.mdifferentiableAt (by simp))
      have h2 : θ ∘ (ht.homeomorph g).toOpenPartialHomeomorph = θ := funext (hθG g)
      rw [h2] at h1
      exact h1.symm
    simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, map_sum, map_smul,
      h1, h.map_map]

end FurtherProofs.PropertyP
