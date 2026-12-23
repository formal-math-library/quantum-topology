import Canon.Lemmas.Links2.Proofs.HorizontalChord.Combed
import Canon.Lemmas.Links2.Proofs.HorizontalChord.MapsOut
import Canon.Other.Proofs.FiniteType.Magnus

/-!
# Adding a last strand to a series of horizontal chord diagrams

The proof on the Magnus expansion of pure braids adds a last strand without chords to a series of
horizontal chord diagrams. Along the isomorphism with the official algebras this is the official
homomorphism given by the inclusion of the first strands, and on the terms of the series it is the
official map that adds a strand.

## Main results

* `Published2.Links.HorizontalChord.seriesEquiv_addStrand`: the homomorphism of a map of strands.
* `Published2.Links.HorizontalChord.component_seriesEquiv_addStrand`: the terms of the series.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram Published2.Links.ChordDiagram

variable (R : Type*) [CommRing R] {n : ℕ}

/-- **Adding a last strand to a series** of horizontal chord diagrams on `n` strands is the official
homomorphism given by the partial map from `n + 1` strands to `n` strands that is the identity on
the first `n` strands and not defined on the last one. -/
theorem seriesEquiv_addStrand
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R n)) :
    seriesEquiv R (n + 1) (Canon.addStrand R n x) =
      HorizontalStrandMap.strandMapSeries R (fun j => Fin.lastCases none some j)
        (seriesEquiv R n x) :=
  seriesEquiv_strandMapSeries R _ x

/-- The homomorphism given by this partial map is the official map that adds a last strand without
chords. -/
theorem strandMap_lastCases :
    HorizontalStrandMap.strandMap R (fun j => Fin.lastCases none some j) =
      CombedChords.addStrand R n := by
  have h (i : Fin n) : ({a | (Fin.lastCases none some a : Option (Fin n)) = some i} :
      Finset (Fin (n + 1))) = {i.castSucc} := by
    ext a
    obtain ⟨a, rfl⟩ | rfl := a.eq_castSucc_or_eq_last
    · simp
    · simp [(Fin.castSucc_lt_last i).ne']
  refine HorizontalAlgebra.algHom_ext fun c => ?_
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  change HorizontalStrandMap.strandMap R _ (HorizontalAlgebra.chord R i j hij) =
    HorizontalAlgebra.inclSucc R n (HorizontalAlgebra.chord R i j hij)
  rw [HorizontalStrandMap.strandMap_chord, HorizontalAlgebra.inclSucc_chord, h, h,
    Finset.sum_singleton, Finset.sum_singleton, dif_neg]

/-- **The terms of the series**: adding a last strand to a series adds a last strand without chords
to its term of every degree. -/
theorem component_seriesEquiv_addStrand
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree R n)) (d : ℕ) :
    GradedCompletion.component _ d (seriesEquiv R (n + 1) (Canon.addStrand R n x)) =
      CombedChords.addStrand R n (GradedCompletion.component _ d (seriesEquiv R n x)) := by
  rw [seriesEquiv_addStrand, HorizontalStrandMap.strandMapSeries, GradedCompletion.component_map,
    strandMap_lastCases]

end Published2.Links.HorizontalChord

end
