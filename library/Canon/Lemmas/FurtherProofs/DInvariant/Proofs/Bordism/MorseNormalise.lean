import Canon.Lemmas.Bordism.MorseValues

/-!
# Normalising a Morse function along the collars

A Morse function adapted to a two-dimensional bordism in the sense of
`BordismB.AdaptedMorseFunction` vanishes exactly on the incoming end and takes the value `1`
exactly on the outgoing end, but it need not be the collar coordinate near the ends.  Here such a
function is replaced by one which is normalised along the two collars (`BordismB.IsMorseOn`),
without changing its critical points, its critical values, or its sublevel and superlevel sets at
prescribed levels.  Consequently the operator of a Morse decomposition can always be computed
with a normalised Morse function.

The function is changed in a thin strip of each collar only.  Near the incoming end the function
increases along the half lines of the collar; it is interpolated there, by a smooth step, with a
small multiple of the collar coordinate, and the result is composed with an increasing
reparametrisation of the values which turns this multiple into the coordinate itself.
-/

open scoped Manifold ContDiff Topology TensorProduct

open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Hessian in the preferred chart only depends on the germ of the function at the point. -/
theorem chartHessian_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    chartHessianB I f x = chartHessianB I g x := by
  have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  have h2 : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (extChartAt I x).symm := h1.eventually h
  exact h2.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)

/-- The index only depends on the germ of the function at the point. -/
theorem morseIndex_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    morseIndexB I f x = morseIndexB I g x := by
  rw [morseIndexB, morseIndexB, chartHessian_congr_of_eventuallyEq h]

end FurtherProofs.DInvariant.Manifold
