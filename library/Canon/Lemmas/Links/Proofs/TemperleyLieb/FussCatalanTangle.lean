import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleMap

/-!
# The action of tangles on the Fuss–Catalan algebras

A labelled tangle acts on the Fuss–Catalan algebras: every string is replaced by one string of each
colour. `TemperleyLiebB.FussCatalan.tangleValue` is the value of a list of slices, and
`TemperleyLiebB.FussCatalan.tangleMap` the value of a tangle, which is a class of lists of slices up
to isotopy.

## Main results

* `Published.Links.FussCatalanTangle.tangleMap_ofWord`: the value of a tangle is that of every list
  of slices for it.
* `Published.Links.FussCatalanTangle.eq_tangleMap_iff`: this determines the map on tangles.
-/

namespace Published.Links.FussCatalanTangle

open TemperleyLiebB TemperleyLiebB.FussCatalan PlanarAlgebraB

universe u

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K] (a : Fin k → K) {n : ℕ}

/-- The value `TemperleyLiebB.FussCatalan.tangleMap` of a tangle is the value
`TemperleyLiebB.FussCatalan.tangleValue` of every list of slices for this tangle. -/
theorem tangleMap_ofWord (T : TangleB (fun j => FussCatalan K a j) false n n)
    (w : List (Slice fun j => FussCatalan K a j)) (h : Valid false n w n)
    (hw : TangleB.ofWord w h = T) : tangleMap a T = tangleValue a w h := by
  rw [← hw, TemperleyLiebB.FussCatalan.tangleMap_ofWord]

/-- A map from tangles to a Fuss–Catalan algebra is `TemperleyLiebB.FussCatalan.tangleMap` exactly
when its value at the tangle of a list of slices is always `TemperleyLiebB.FussCatalan.tangleValue`
of this list. -/
theorem eq_tangleMap_iff
    (F : TangleB (fun j => FussCatalan K a j) false n n → FussCatalan K a n) :
    F = tangleMap a ↔ ∀ (w : List (Slice fun j => FussCatalan K a j)) (h : Valid false n w n),
      F (TangleB.ofWord w h) = tangleValue a w h := by
  refine ⟨?_, fun hF => funext fun T => ?_⟩
  · rintro rfl w h
    exact tangleMap_ofWord a _ w h rfl
  · obtain ⟨w, h⟩ := T
    exact hF w h

end Published.Links.FussCatalanTangle
