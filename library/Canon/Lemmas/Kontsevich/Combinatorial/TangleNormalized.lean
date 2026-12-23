/-
The normalised combinatorial integral of parenthesised tangles: connected sums and links.
-/
import Canon.Kontsevich.Combinatorial.Integral.Tangle
import Canon.Lemmas.Kontsevich.Combinatorial.CloseSeries

/-!
# The normalised combinatorial integral of parenthesised tangles: lemmas

Connected sums with the components of a tangle commute with each other and with the closure of
lines to circles.  So the normalised integral of a link diagram is that of a tangle without end
points.

## Main results

* `StandardForms.AssociatorIndependence.TangleSeries.toCircles_connectedSum`
* `StandardForms.AssociatorIndependence.toCircles_normalizedIntegral`
-/

open ChordDiagram FurtherTheory Kontsevich StrandChord
open StrandChord.CompletedChordAlgebra (pull)
open StatementNotions.CombinatorialKontsevich (closeSeries closeSeries_pull_beadOn_mul toCircles
  toCircles_integral)

namespace StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R] {u v : NonAssocWord Bool} {a c : ℕ}

/-! ### Connected sums -/

namespace TangleSeries

/-- Every series on the skeleton is the class of one on the lines. -/
theorem exists_mk_eq (z : TangleSeries R a c) : ∃ w, TangleSeries.mk w = z :=
  Submodule.mkQ_surjective _ z

/-- A connected sum of the class of a series on the lines. -/
theorem connectedSum_mk (l : Fin a ⊕ Fin c) (y : Space.Completed R 1)
    (z : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    connectedSum l y (TangleSeries.mk z) =
      TangleSeries.mk (pull R (beadOn l) ((closeStrand R).symm y) * z) := rfl

/-- A circle without chords changes nothing. -/
theorem connectedSum_one (l : Fin a ⊕ Fin c) (z : TangleSeries R a c) :
    connectedSum l 1 z = z := by
  obtain ⟨z, rfl⟩ := exists_mk_eq z
  rw [connectedSum_mk, map_one, map_one, one_mul]

/-- The connected sum with a product is that with one factor after that with the other. -/
theorem connectedSum_mul (l : Fin a ⊕ Fin c) (y y' : Space.Completed R 1)
    (z : TangleSeries R a c) :
    connectedSum l (y * y') z = connectedSum l y (connectedSum l y' z) := by
  obtain ⟨z, rfl⟩ := exists_mk_eq z
  rw [connectedSum_mk, connectedSum_mk, connectedSum_mk, map_mul (closeStrand R).symm,
    map_mul (pull R (beadOn l)), mul_assoc]

/-- Connected sums with the components may be taken in any order. -/
theorem connectedSum_comm (l l' : Fin a ⊕ Fin c) (y y' : Space.Completed R 1)
    (z : TangleSeries R a c) :
    connectedSum l y (connectedSum l' y' z) = connectedSum l' y' (connectedSum l y z) := by
  obtain ⟨z, rfl⟩ := exists_mk_eq z
  rw [connectedSum_mk, connectedSum_mk, connectedSum_mk, connectedSum_mk, ← mul_assoc, ← mul_assoc,
    (CompletedChordAlgebra.commute_pull_beadOn l' _ _).eq]

/-- **On circles it is the connected sum of series on circles.** -/
theorem toCircles_connectedSum (i : Fin c) (y : Space.Completed R 1) (z : TangleSeries R 0 c) :
    toCircles (connectedSum (.inr i) y z) = Space.Completed.connectedSum i y (toCircles z) := by
  obtain ⟨z, rfl⟩ := exists_mk_eq z
  show closeSeries (pull R (beadOn (.inr i)) ((closeStrand R).symm y) * z) =
    Space.Completed.connectedSum i y (closeSeries z)
  rw [closeSeries_pull_beadOn_mul, MulEquiv.apply_symm_apply]

end TangleSeries

/-! ### Links -/

/-- Maxima counted over levels and over their pictures. -/
theorem countP_maxima_eq (ls : List Level) (w : List (ℕ × ℕ)) :
    ((List.finRange ls.length).countP fun j =>
      match ls[j].shape with
      | .cap _ i => decide (((j : ℕ) + 1, i) ∈ w)
      | _ => false) =
    (List.finRange (Level.shapes ls).length).countP fun j =>
      match (Level.shapes ls)[j] with
      | .cap _ i => decide (((j : ℕ) + 1, i) ∈ w)
      | _ => false := by
  have h : (Level.shapes ls).length = ls.length := List.length_map _
  have hr : List.finRange ls.length = (List.finRange (Level.shapes ls).length).map (Fin.cast h) :=
    List.ext_getElem (by simp [h]) (by simp)
  rw [hr, List.countP_map]
  refine List.countP_congr fun j _ => ?_
  rw [Function.comp_apply, show (Level.shapes ls)[j] = ls[(j : ℕ)].shape from List.getElem_map _]
  rfl

/-- **The normalised integral of a link diagram is that of a tangle without end points**: a tangle
diagram with the levels and the walks of a link diagram has its normalised integral, once the lines
are closed to circles. -/
theorem toCircles_normalizedIntegral [Algebra ℚ R] {k : ℕ} (D : ParenthesizedDiagram k)
    (T : TangleDiagram 1 1 0 k) (hs : T.slices = D.slices)
    (hw : ∀ j, T.walk (.inr j) = D.walk j) (Φ : CompletedChordAlgebra R (Fin 3)) :
    toCircles (T.normalizedIntegral Φ) = D.normalizedCombinatorialIntegral Φ := by
  have hmax : ∀ i, T.numMaxima (.inr i) = D.numMaxima i := fun i => by
    have h := hw i
    obtain ⟨slices, joins, walk⟩ := T
    obtain rfl : slices = D.slices := hs
    exact (countP_maxima_eq _ _).trans (by rw [h]; rfl)
  rw [TangleDiagram.normalizedIntegral, ParenthesizedDiagram.normalizedCombinatorialIntegral,
    ← toCircles_integral D T hs hw Φ, List.finRange_zero, List.map_nil, List.nil_append,
    List.foldr_map]
  simp only [hmax]
  induction List.finRange k with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldr_cons, TangleSeries.toCircles_connectedSum, ih, List.foldr_cons]

end StandardForms.AssociatorIndependence
