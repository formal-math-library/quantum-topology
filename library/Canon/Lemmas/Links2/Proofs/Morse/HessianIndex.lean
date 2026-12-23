import Canon.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs

/-!
# The index of a critical point

The proofs read the Hessian of a function in the preferred chart with full derivatives and count its
negative squares; the official index takes derivatives within the range of the model and the largest
dimension of a subspace on which the Hessian is negative definite.  At interior points, where alone
the Hessian of the proofs has a meaning, the two Hessians and the two indices agree for every
function on every manifold.

## Main results

* `Published2.Links.Morse.chartHessianB_eq_chartHessian`: the Hessians agree.
* `Published2.Links.Morse.hessianIndex_eq_morseIndexB`: the indices agree.
-/

open Filter Topology

namespace Published2.Links.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- At an interior point the official Hessian in the preferred chart is that of the proofs. -/
theorem chartHessianB_eq_chartHessian (f : M → ℝ) (hx : I.IsInteriorPoint x) :
    Manifold.chartHessianB I f x = Canon.chartHessian I f x := by
  have h := mem_interior_iff_mem_nhds.1 hx
  rw [Manifold.chartHessianB, fderivWithin_of_mem_nhds h, Canon.chartHessian]
  exact EventuallyEq.fderiv_eq
    ((eventually_mem_nhds_iff.2 h).mono fun _ hy => fderivWithin_of_mem_nhds hy)

/-- **The indices agree**: at an interior point the number of negative squares of the Hessian of the
proofs is the official index. -/
theorem hessianIndex_eq_morseIndexB (f : M → ℝ) (hx : I.IsInteriorPoint x) :
    Canon.hessianIndex I f x = Manifold.morseIndexB I f x := by
  rw [Manifold.morseIndex_eq_sigNeg f hx, chartHessianB_eq_chartHessian f hx, Canon.hessianIndex]

end Published2.Links.Morse
