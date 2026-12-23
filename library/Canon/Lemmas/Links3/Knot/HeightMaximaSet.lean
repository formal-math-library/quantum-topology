/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links2.Knot.HeightMaxima
import Canon.Published3.Knot.HeightMaxima

/-!
# The maxima of a parametrised knot and of its set of points

## Main results

* `Published3.numHeightMaxima_eq_encard_maxima`: the number of maxima of a knot is that of its set
  of points.
-/

open scoped Manifold

namespace Published3

/-- **The number of maxima** of a parametrised knot is the number of maxima of its set of points. -/
theorem numHeightMaxima_eq_encard_maxima
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    numHeightMaxima K = (Published2.HeightMaxima.maxima K.carrier).encard := by
  rw [Published2.HeightMaxima.maxima_carrier]
  exact congrArg Set.encard (iSup_unique (f := fun i => Knot.heightMaxima (K.component i))).symm

end Published3
