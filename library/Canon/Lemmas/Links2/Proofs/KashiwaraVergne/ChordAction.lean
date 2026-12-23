/-
The action of horizontal chord diagrams on noncommutative series: the one of the proofs and the
official one.
-/
import Canon.Lemmas.Links2.Proofs.HorizontalChord.Antipode
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Chord
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Derivation
import Canon.Published2.KashiwaraVergne.ChordAction

/-!
# The action of horizontal chord diagrams on series

The chord between two strands acts on noncommutative formal series in the strand variables by a
tangential derivation.  The action of the proofs and the official one, of combinations of diagrams
and of series of diagrams, are conjugate by the isomorphisms of the algebras of series, for every
field of coefficients.

## Main results

* `Published2.Links.KashiwaraVergne.conj_action`: the actions of combinations of diagrams agree.
* `Published2.Links.KashiwaraVergne.conj_seriesAction`: the actions of series of diagrams agree.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

open Published2.Links.ChordDiagram (horizontalEquiv horizontalEquiv_chord)
open Published2.KashiwaraVergne (chordAction chordSeriesAction)

variable {K : Type*} [Field K] {n : ℕ}

/-- **The actions of horizontal chord diagrams on series agree.** -/
theorem conj_action (x : Canon.HorizontalChordAlgebra K n) :
    (seriesEquiv K (Fin n)).toLinearEquiv.conj (Canon.HorizontalChordAlgebra.action x) =
      chordAction K n (horizontalEquiv K n x) := by
  let f : Canon.HorizontalChordAlgebra K n →ₐ[K] Module.End K (KV.Ass K (Fin n)) :=
    ((seriesEquiv K (Fin n)).toLinearEquiv.conjAlgEquiv K).toAlgHom.comp
      Canon.HorizontalChordAlgebra.action
  let g : Canon.HorizontalChordAlgebra K n →ₐ[K] Module.End K (KV.Ass K (Fin n)) :=
    (chordAction K n).comp (horizontalEquiv K n).toAlgHom
  refine DFunLike.congr_fun (f := f) (g := g)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => ?_) x
  by_cases h : i = j
  · rw [h, Canon.chord_self, map_zero, map_zero]
  · refine (congrArg _ (Canon.HorizontalChordAlgebra.action_chord i j)).trans
      ((conj_toEnd (Canon.TangentialDerivation.chordDerivation i j)).trans ?_)
    refine (congrArg KV.tupleDer (seriesEquiv_coord_chordDerivation h)).trans ?_
    exact ((congrArg (chordAction K n) (horizontalEquiv_chord K h)).trans
      (_root_.ChordDiagram.HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h)).symm

/-- **The actions of series of horizontal chord diagrams on series agree.** -/
theorem conj_seriesAction
    (x : Canon.gradedCompletion (Canon.HorizontalChordAlgebra.degree K n)) :
    (seriesEquiv K (Fin n)).toLinearEquiv.conj (Canon.HorizontalChordAlgebra.seriesAction x) =
      chordSeriesAction n (HorizontalChord.seriesEquiv K n x) := by
  refine LinearMap.ext fun f => ?_
  refine (seriesEquiv_seriesSum _).trans (congrArg KV.Ass.sum (funext fun k => ?_))
  exact LinearMap.congr_fun (conj_action (Canon.GradedCompletion.component k x)) f

end Published2.Links.KashiwaraVergne

end
