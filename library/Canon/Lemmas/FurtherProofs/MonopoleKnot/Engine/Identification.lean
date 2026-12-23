/-
Identifications of spin-c structures carry the Seiberg-Witten equations to themselves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation

/-!
# Identifications and the Seiberg-Witten equations

The curvature of the determinant line and the left side of the Seiberg-Witten equations at a point
depend on the pair near the point only, and they agree for two spin-c structures whose positive
spinors are identified.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.curvature_comp`,
  `FurtherProofs.MonopoleKnot.SpincBundle.equation_comp`: curvatures and equations agree.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

section

variable [CompleteSpace E] {S : SpincBundle T} {x : M}

/-- The curvature at a point depends on the form near the point. -/
theorem curvature_congr {a b : M → PiLp 2 fun _ : Fin 4 => ℝ} (h : a =ᶠ[𝓝 x] b) (i k : Fin 4) :
    S.curvature a i k x = S.curvature b i k x := by
  simp only [curvature, MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq h]

/-- The equations at a point depend on the pair near the point. -/
theorem equation_congr {v w : M → PairSpace} (h : v =ᶠ[𝓝 x] w) :
    S.equation v x = S.equation w x := by
  have h1 : (fun y => (v y).fst) =ᶠ[𝓝 x] fun y => (w y).fst := h.mono fun _ hy => congrArg _ hy
  have h2 : (fun y => (v y).snd) =ᶠ[𝓝 x] fun y => (w y).snd := h.mono fun _ hy => congrArg _ hy
  simp only [equation, dirac, covariant, curvature_congr h1,
    MetricBundle.deriv_congr_of_eventuallyEq h2, h.eq_of_nhds]

end

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N] {T' : MetricFrame I' N 4}
  {S : SpincBundle T} {S' : SpincBundle T'} {j : OpenPartialHomeomorph N M} {x : N}
  (h : S'.plus.IsIdentification S.plus j)
include h

/-- **Curvatures agree.** -/
theorem curvature_comp {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (hx : x ∈ j.source)
    (ha : (MetricBundle.trivial T ℝ).forms.IsDiffAt a (j x)) (i k : Fin 4) :
    S'.curvature (a ∘ j) i k x = S.curvature a i k (j x) := by
  rw [curvature, curvature, lineCurvature, lineCurvature, h.curvatureMap_eq hx,
    h.toIsIdentification.trivial.extDeriv_comp hx ha]

/-- **The Seiberg-Witten equations agree.** -/
theorem equation_comp {v : M → PairSpace} (hx : x ∈ j.source)
    (hv : ((MetricBundle.trivial T ℝ).forms.prod S.plus).IsDiffAt v (j x)) :
    S'.equation (v ∘ j) x = S.equation v (j x) := by
  obtain ⟨h1, h2⟩ := MetricBundle.isDiffAt_prod.1 hv
  have h3 (i k : Fin 4) : S'.curvature (fun y => (v (j y)).fst) i k x =
      S.curvature (fun y => (v y).fst) i k (j x) := curvature_comp h hx h1 i k
  have h4 (i : Fin 4) : S'.plus.deriv i (fun y => (v (j y)).snd) x =
      S.plus.deriv i (fun y => (v y).snd) (j x) := h.deriv_comp hx h2 i
  simp only [equation, dirac, covariant, Function.comp_apply, h3, h4]

end FurtherProofs.MonopoleKnot.SpincBundle
