/-
The core of an oriented tube, as a closed curve, is the official one.
-/
import Canon.Other.Proofs.Manifold.LinkingForm
import Canon.Published2.PushOff

/-!
# The core of an oriented tube as a closed curve

An oriented tube of the proofs is an embedding of `S¹ × ℂ`.  Its core is the official curve
`Published2.PushOff.parallelCurve` at the centre of the disc, for the closed solid torus inside.

## Main results

* `Published2.Links.Tube.core_eq_parallelCurve`
-/

open scoped Manifold ContDiff

namespace Published2.Links.Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Canon.ManifoldOrientation I M} {K : Set M} {τ : Circle × ℂ → M}

/-- The closed solid torus inside an oriented tube of the proofs. -/
def closedTube (hτ : Canon.IsOrientedTube o K τ) : C(Circle × Metric.closedBall (0 : ℂ) 1, M) :=
  ⟨fun p => τ (p.1, p.2), hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩

/-- The core of an oriented tube in the sense of the proofs is the official core curve of the closed
solid torus inside, for all oriented tubes. -/
theorem core_eq_parallelCurve (hτ : Canon.IsOrientedTube o K τ) :
    hτ.core = PushOff.parallelCurve (closedTube hτ) 0 :=
  rfl

end Published2.Links.Tube
