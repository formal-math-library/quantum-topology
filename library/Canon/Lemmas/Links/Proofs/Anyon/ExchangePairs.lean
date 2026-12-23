import Canon.Lemmas.Anyon.MeasurementOnly.ThreeProjections
import Canon.Published.Anyon.ExchangePairs

/-!
# The measurements that exchange two anyons, on a line and in convex position

Three forced measurements exchange two anyons of charge `a` with the help of a pair of charges `ā`
and `a`. `Published.Anyon.exchangeProtocol` performs them on the anyons `1`, `2`, `3`, `4` of
charges `a`, `ā`, `a`, `a` in a row. `Anyon.placesFor` lists the measured pairs for anyons in convex
position. There the anyon of charge `ā` has the place `1`, it belongs to all three pairs, and only
the places of the other three anyons are listed.

The row is the case in which the auxiliary pair has the places `1` and `2`. In the other cases the
three anyons of charge `a` have changed their places cyclically.

## Main results

* `Published.Links.ExchangePairs.map_exchangeProtocol`: the protocol measures the listed pairs, if
  each attempt succeeds.
* `Published.Links.ExchangePairs.exists_place_eq`: every convex arrangement of the anyons is one of
  the cases.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat _root_.Anyon

namespace Published.Links.ExchangePairs

open Published.Anyon

/-- The places other than `1`, in the cyclic order that starts behind it. -/
def placeAfter : Fin 3 → Fin 4 :=
  ![2, 3, 0]

/-- The places of the anyons `1`, `2`, `3`, `4` in convex position when the anyon `3` of the
auxiliary pair `2`, `3` has the place `placeAfter k`: the places of `3`, `4`, `1` follow one another
in the cyclic order of the places. -/
def place (k : Fin 3) : Fin 4 → Fin 4 :=
  ![placeAfter (k + 2), 1, placeAfter k, placeAfter (k + 1)]

/-- **The measured pairs.** Let the auxiliary pair be on the segment from the place `1` to the place
`placeAfter k`. When each of its attempts succeeds, `Published.Anyon.exchangeProtocol` measures, for
the braiding or its inverse, three pairs with the place `1` and, in the same order, the places in
the list `Anyon.placesFor`. -/
theorem map_exchangeProtocol (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] (ε : Bool) (k : Fin 3) :
    (List.range 3).map (fun n =>
        ((exchangeProtocol C ε).next (List.replicate n (SimpleClass.unit ℂ C))).map
          fun ij => s(place k ij.1, place k ij.2)) =
      (placesFor ε (placeAfter k)).map fun x => some s(1, x) := by
  have h : (List.range 3).map (fun n =>
      (exchangeProtocol C ε).next (List.replicate n (SimpleClass.unit ℂ C))) =
        if ε then [some (0, 1), some (1, 3), some (1, 2)]
        else [some (1, 3), some (0, 1), some (1, 2)] := by
    cases ε <;> simp [List.range_succ, exchangeProtocol, Measurement.seq, forcedMeasurement,
      List.replicate_succ, Measurement.after]
  have h2 := congrArg (List.map (Option.map fun ij => s(place k ij.1, place k ij.2))) h
  rw [List.map_map] at h2
  refine h2.trans ?_
  clear h h2
  revert ε k
  decide

/-- For any four points in convex position there is a case in which the places are those of the
points, with the anyons `2` and `3` at `p₃` and `p₄`, and the anyons `1` and `4` at `p₁` and `p₂` in
one order or the other. -/
theorem exists_place_eq (e : ConvexArrangement) :
    ∃ k : Fin 3, e.place 3 = placeAfter k ∧
      (place k = e.place ∘ ![0, 2, 3, 1] ∨ place k = e.place ∘ ![1, 2, 3, 0]) := by
  have h := e.place_two
  revert h
  generalize e.place = σ
  revert σ
  decide

end Published.Links.ExchangePairs
