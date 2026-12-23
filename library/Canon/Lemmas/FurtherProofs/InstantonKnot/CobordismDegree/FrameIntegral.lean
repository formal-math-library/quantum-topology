/-
Integrals of forms with compact support in frames.
-/
import Canon.Lemmas.Manifold.SelfDualForms.Wedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedIntegral

/-!
# The intersection form in frames

On an oriented Riemannian four-manifold without boundary the integral of the product of two-forms,
one of them with compact support, is written in their values on the orthonormal frames.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.integral_eq_of_isCompact`
* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.integral_wedgeForms`
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation I M} {K : Set M}

/-- The integral of a form of top degree which vanishes off a compact set is that of its value on
the frames for the volume. -/
theorem IsOriented.integral_eq_of_isCompact {n : ℕ} {T : MetricFrame I M n} (hT : T.IsOriented o)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] W} (hα : ContinuousInCharts I α)
    (hK : IsCompact K) (h : ∀ x ∉ K, α x = 0) :
    Manifold.integral I o α = ∫ x, α x (fun i => T.frame i x) ∂T.volume :=
  hT.integral_eq_of_hasCompactSupport (hT.continuous_apply_frame hα)
    (.intro hK fun x hx => congrArg (· fun i => T.frame i x) (h x hx))

/-- **The intersection form in frames.** -/
theorem IsOriented.integral_wedgeForms {T : MetricFrame I M 4} (hT : T.IsOriented o)
    {α β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hα : IsSmoothForm I α)
    (hβ : IsSmoothForm I β) (hK : IsCompact K) (h : ∀ x ∉ K, α x = 0)
    {a b : Fin 4 → Fin 4 → M → ℝ} (ha : ∀ i j x, α x ![T.frame i x, T.frame j x] = a i j x)
    (hb : ∀ i j x, β x ![T.frame i x, T.frame j x] = b i j x) :
    Manifold.integral I o (wedgeForms α β) = ∫ x, (a 0 1 x * b 2 3 x + a 0 2 x * b 3 1 x +
      a 0 3 x * b 1 2 x + a 1 2 x * b 0 3 x + a 3 1 x * b 0 2 x + a 2 3 x * b 0 1 x) ∂T.volume := by
  have hw (x : M) : wedgeForms α β x (fun i => T.frame i x) = a 0 1 x * b 2 3 x +
      a 0 2 x * b 3 1 x + a 0 3 x * b 1 2 x + a 1 2 x * b 0 3 x + a 3 1 x * b 0 2 x +
      a 2 3 x * b 0 1 x := by
    simp only [← ha, ← hb]
    exact wedgeAt_two_two_apply (E := E) (α x) (β x) fun i => T.frame i x
  have hs : IsSmoothForm I (wedgeForms α β) := WedgeAlgebra.isSmoothForm_wedgeForms hα hβ
  refine (hT.integral_eq_of_isCompact hs.continuousInCharts hK fun x hx => ?_).trans
    (integral_congr_ae (ae_of_all _ hw))
  have h₀ : α x = (0 : ℝ) • α x := (h x hx).trans (zero_smul ℝ _).symm
  exact (congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => wedgeAt L (β x)) h₀).trans
    ((WedgeAlgebra.wedgeAt_smul_left (E := E) 0 (α x) (β x)).trans (zero_smul ℝ _))

end FurtherProofs.InstantonKnot.MetricFrame
