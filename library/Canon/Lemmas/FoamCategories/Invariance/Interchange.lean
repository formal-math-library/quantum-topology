/-
Two pieces side by side are met in either order.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarTurnCrossings

/-!
# The interchange of two pieces side by side

* `FoamCat.nonempty_pathComplex_interchange`: the first kind of move of regular isotopy, at a
  stage with one pair to spare, if the composites of opposite Rickard complexes commute along the
  raising letters right of them.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody HomologicalComplex PresentedBicategory
  Diagram.Layered

namespace FoamCat

variable {k : Type u} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- A piece of a link diagram is a cup, a cap or a crossing. -/
theorem piece_cases (g : Piece (Strand n) PEmpty.{1}) :
    (∃ z, g = Piece.cup z ∨ g = Piece.cap z) ∨ ∃ x y over, g = Piece.cross x y over := by
  rcases g with f | z | z | ⟨x, y, over⟩
  · exact f.elim
  · exact .inl ⟨z, .inr rfl⟩
  · exact .inl ⟨z, .inl rfl⟩
  · exact .inr ⟨x, y, over, rfl⟩

/-- **Two pieces side by side are met in either order.** -/
theorem nonempty_pathComplex_interchange (hΦ : IsFoamation n Φ)
    (hcomm : ∀ (i j : Fin (2 * s - 1)) (inverse : Bool), (i : ℕ) < j →
      ∀ (nu nu' : Fin (2 * s) → ℤ) (hl : wordAct (act (glRoot (2 * s))) [((1 : ℤˣ), j)] nu = nu'),
        CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
          (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0))
    (g h : Piece (Strand n) PEmpty.{1}) (mid p q w w' : List (Strand n))
    (hw : IsTanglePath w ([(([], g, mid ++ h.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ mid, h, [])].map (Layer.whisker p q)) w')
    (hw' : IsTanglePath w ([((g.dom Strand.reverse PEmpty.elim ++ mid, h, []) : LinkLayer n),
      ([], g, mid ++ h.cod Strand.reverse PEmpty.elim)].map (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage s ([(([], g, mid ++ h.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ mid, h, [])].map (Layer.whisker p q)))
    (hfit' : FitsStage s ([((g.dom Strand.reverse PEmpty.elim ++ mid, h, []) : LinkLayer n),
      ([], g, mid ++ h.cod Strand.reverse PEmpty.elim)].map (Layer.whisker p q)))
    (hspare : FitsStage (s - 1) ([(([], g, mid ++ h.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ mid, h, [])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw').1) := by
  rcases piece_cases g with hg | ⟨x, y, over, rfl⟩ <;>
    rcases piece_cases h with hh | ⟨x', y', over', rfl⟩
  · exact nonempty_pathComplex_turns hΦ hg hh mid p q w w' hw hw' he hfit hfit'
  · exact nonempty_pathComplex_turn_crossing hcomm p mid q x' y' over' hΦ hg w w' hw hw' he hspare
  · exact nonempty_pathComplex_crossing_turn hΦ x y over hh mid p q w w' hw hw' he hfit
  · exact nonempty_pathComplex_crossings Φ hΦ.additive hΦ.rickardBounded x y x' y' over over'
      mid p q w w' hw hw' hfit

end FoamCat

end
