/-
The equation of the Hodge–de Rham operator up to harmonic sections.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Map
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Complex

/-!
# Solving up to harmonic sections

An operator of Dirac type has a right inverse up to its kernel, which keeps smooth families; so
has `d + δ` with values in a flat metric bundle. No hypothesis on the cohomology is needed.

## Main results

* `FurtherNotions.Propagator.exists_apply_apply_sub_eq_zero`: the inverse of a Dirac operator.
* `FurtherNotions.Propagator.exists_flatOperator_sub`: the inverse of `d + δ`.
-/

open Module Set MeasureTheory DiracSystem.SectionCharts Manifold
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.Propagator

section Dirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : DiracSystem.Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}

/-- **An operator of Dirac type is inverted up to its kernel**, smoothly in families. -/
theorem exists_apply_apply_sub_eq_zero (h : X.IsDirac bas T a b) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    ∃ R : S → S, (∀ u, T (T (R u) - u) = 0) ∧ ∀ {V : Set P}, IsOpen V → ∀ {σ : P → S},
      (∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c)) →
      ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (R (σ z.1)) z.2) (V ×ˢ X.domain c) := by
  obtain ⟨R, -, hTR, hR0, hRσ⟩ := h.exists_linearMap_contDiffOn_read (P := P)
  have := h.finiteDimensional_ker
  refine ⟨R, fun u => ?_, fun hV _ hσ c => hRσ hV hσ c⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := (LinearMap.ker T).exists_add_mem_mem_orthogonal u
  have hq' : T (R (p + q)) = q := by
    rw [map_add, hR0 p hp, zero_add]
    exact hTR q fun z hz => Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_ker.2 hz) hq
  rw [hq', sub_add_cancel_right, map_neg, LinearMap.mem_ker.1 hp, neg_zero]

end Dirac

variable {n d : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- **`d + δ` is inverted up to its kernel**: there is a map `R` of smooth sections for which
`(d + δ) (R u) - u` is harmonic for every `u`, and it keeps smooth families. -/
theorem exists_flatOperator_sub
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (o : Manifold.Orientation (𝓡 n) M) (K : FlatFrames d M)
    (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] :
    ∃ R : (flatCharts g o K).sections → (flatCharts g o K).sections,
      (∀ u, flatOperator g o K (flatOperator g o K (R u) - u) = 0) ∧
      ∀ {V : Set Q}, IsOpen V → ∀ {σ : Q → (flatCharts g o K).sections},
        (∀ c : chartIndex (𝓡 n) (Refined (EuclideanSpace ℝ (Fin n)) M K.nhds), ContDiffOn ℝ ∞
          (fun z : Q × EuclideanSpace ℝ (Fin n) => (flatCharts g o K).reading c.1 (σ z.1).1 z.2)
          (V ×ˢ (extChartAt (𝓡 n) c.1).target)) →
        ∀ c : chartIndex (𝓡 n) (Refined (EuclideanSpace ℝ (Fin n)) M K.nhds), ContDiffOn ℝ ∞
          (fun z : Q × EuclideanSpace ℝ (Fin n) =>
            (flatCharts g o K).reading c.1 (R (σ z.1)).1 z.2)
          (V ×ˢ (extChartAt (𝓡 n) c.1).target) := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  obtain ⟨R, hR, hRσ⟩ := exists_apply_apply_sub_eq_zero (isDirac_flatOperator g o K) Q
  exact ⟨R, hR, fun hV _ hσ c => hRσ hV hσ c⟩

end FurtherNotions.Propagator
