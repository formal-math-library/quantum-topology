import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ClosureFramedChord
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues

/-!
# Closed Jacobi diagrams of the closure of one strand

Closing the strand of a chord diagram on one strand gives a chord diagram on a circle, and the
map `λ` turns it into a closed Jacobi diagram. The composite is a homomorphism of algebras from
the chord diagrams on one strand, with stacking, to the closed Jacobi diagrams, with the
connected sum, and it sends the diagram with one chord to the circle with one chord, which is
the image of the strut under the symmetrization map.

* `Jacobi.ofChordSpace_closure_mul`, `Jacobi.ofChordSpace_closure_one`: the composite is
  multiplicative and keeps the unit.
* `Jacobi.ofChordSpace_closure_chord`: the value on the diagram with one chord.
-/

noncomputable section

namespace StrandChord

open ChordDiagram

namespace Diagram

/-- The Gauss word of the closure of one strand with one chord has one letter, twice. -/
theorem closureWord_chord_diag (i : Fin 1) : (chord i i).closureWord [i] = [0, 0] := by
  have ho : ∀ s : Fin 1, s ∈ [i] := fun s => by
    rw [Subsingleton.elim s i]
    exact List.mem_singleton_self _
  rw [closureWord_eq_firstPlaces ho (List.nodup_singleton i), List.flatMap_singleton,
    strandLetters_chord_diag, if_pos rfl]
  unfold firstPlaces
  simp

end Diagram

end StrandChord

namespace Jacobi

open StrandChord ChordDiagram TangleDiagram SmallDiagram

section product

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- On one strand the map `λ` after the closure is multiplicative: stacking goes to the connected
sum of closed diagrams. -/
theorem ofChordSpace_closure_mul (a b : ChordAlgebra k (Fin 1)) :
    ofChordSpace k (ChordAlgebra.closure k [0] (a * b)) =
      ofChordSpace k (ChordAlgebra.closure k [0] a) *
        ofChordSpace k (ChordAlgebra.closure k [0] b) := by
  rw [ChordAlgebra.closure_single_mul, ofChordSpace_mul]

/-- On one strand the map `λ` after the closure sends the unit to the unit. -/
theorem ofChordSpace_closure_one :
    ofChordSpace k (ChordAlgebra.closure k [0] (1 : ChordAlgebra k (Fin 1))) = 1 := by
  rw [ChordAlgebra.closure_single_one, ChordDiagram.Space.one_eq_of, ofChordSpace_of_mk,
    ClosedSpace.one_def]
  exact of_chordTangle_nil k _

end product

/-- The map `λ` sends the closure of one strand with one chord to the circle with one chord. -/
theorem ofChordSpace_closure_of_chord (k : Type*) [CommRing k] :
    ofChordSpace k (ChordAlgebra.closure k [0]
        (ChordAlgebra.of k (Fin 1) (StrandChord.Diagram.chord 0 0))) =
      TangleSpace.of k _ strut := by
  have ho : ∀ s : Fin 1, s ∈ ([0] : List (Fin 1)) := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self _
  have hv : ∀ a ∈ [0, 0], [0, 0].count a = 2 := by decide
  rw [ChordAlgebra.closure_of k ho, ofChordSpace_of_mk,
    chordTangle_eq_of_eq (Diagram.closureWord_chord_diag 0) _ hv]
  exact of_chordTangle_theta k hv

variable (k : Type*) [Field k] [CharZero k]

/-- The map `λ` sends the closure of one strand with one chord to the image of the strut under
the symmetrization map. -/
theorem ofChordSpace_closure_chord :
    ofChordSpace k (ChordAlgebra.closure k [0]
        (ChordAlgebra.of k (Fin 1) (StrandChord.Diagram.chord 0 0))) =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (TangleSpace.of k _ strut) := by
  rw [symmetrizationAt_of_strut, ofChordSpace_closure_of_chord]

end Jacobi

end
