import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Published3.Grid.RectangleCount

/-!
# The homotopy that counts the rectangles containing an `X`

The empty rectangles that contain the `X` of a given column define an endomorphism of the grid
complex. `Published3.Grid.rectangleCount` counts them with signs, and the map
`Grid.Diagram.markedDifferential` counts them without signs.

## Main results

* `Published.Links.MarkingHomotopy.markedDifferential_eq`: the two maps agree for the signs `1`.
* `Published.Links.MarkingHomotopy.rectangleCount_eq_of_two_eq_zero`: if `2 = 0` in the ring of
  coefficients, they agree for all signs.
-/

namespace Published.Links.MarkingHomotopy

open Published3.Grid

variable {n : ℕ} (G : _root_.Grid.Diagram n) (k : Type*) [CommRing k]

/-- **`Grid.Diagram.markedDifferential` agrees with `Published3.Grid.rectangleCount`.** For every
column `j` and over every commutative ring, the count without signs is the count in which every
rectangle has the sign `1`. -/
theorem markedDifferential_eq (j : Fin n) : G.markedDifferential k j =
    rectangleCount G k (fun _ => 1) fun r => r.chain (j, G.X j) = 1 := by
  refine congrArg (Finsupp.linearCombination _) (funext fun x => ?_)
  rw [← Finset.filter_filter, Finset.sum_filter (p := fun r : _root_.Grid.EmptyRectB n =>
    r.rect.chain (j, G.X j) = 1)]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain h | h := r.rect.chain_eq_zero_or_eq_one (j, G.X j)
  · simp [h]
  · simp [h]
    rfl

/-- If `2 = 0` in the ring of coefficients, for instance over the field with two elements, then the
signs do not matter, and the maps are equal for all of them. -/
theorem rectangleCount_eq_of_two_eq_zero (h2 : (2 : k) = 0) (S : _root_.Grid.EmptyRectB n → ℤˣ)
    (j : Fin n) :
    rectangleCount G k S (fun r => r.chain (j, G.X j) = 1) = G.markedDifferential k j := by
  have h (u : ℤˣ) : ((u : ℤ) : MvPolynomial (Fin n) k) = 1 := by
    have h3 : (2 : MvPolynomial (Fin n) k) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
    obtain rfl | rfl := Int.units_eq_one_or u
    · simp
    · simpa [neg_eq_iff_add_eq_zero, one_add_one_eq_two] using h3
  simp [markedDifferential_eq, rectangleCount, h]

end Published.Links.MarkingHomotopy
