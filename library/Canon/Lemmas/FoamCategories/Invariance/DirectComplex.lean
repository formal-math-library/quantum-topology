/-
The complex of a diagram without turning its crossings.
-/
import Canon.FoamCategories.FoamComplex

/-!
# The complex of a diagram without turning its crossings

Every crossing has a shifted Rickard complex at its node, also when a strand runs to the right.  The
composites of these complexes are what the moves are checked on.  For diagrams with left-directed
crossings they are the complexes of the diagrams.

* `FoamCat.directComplex`: the composite of these complexes.
* `FoamCat.ladderComplex_eq_directComplex`: **left-directed crossings**.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory KacMoody Diagram.Layered

namespace FoamCat

variable {k : Type u} [CommRing k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The composite of the complexes of the layers with no crossing turned. -/
def directComplex (hΦ : IsFoamation n Φ) {u v : List (Strand n)} (ls : List (LinkLayer n))
    (h : IsTanglePath u ls v) :
    BoundedHomComplex (completedObj Φ (stageWeight s u)) (completedObj Φ (stageWeight s v)) :=
  pathComplex (fun w => completedObj Φ (stageWeight s w))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) ls u v h

/-- A layer without a crossing to turn has its own complex. -/
theorem layerUdotComplex_eq_layerComplex (hΦ : IsFoamation n Φ) (l : LinkLayer n)
    (hl : ∀ x y over, l.2.1 = Piece.cross x y over → x.forward = true ∧ y.forward = true) :
    layerUdotComplex hΦ l = layerComplex Φ hΦ.additive hΦ.rickardBounded l := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · rfl
  · rfl
  · obtain ⟨hx, hy⟩ := hl x y over rfl
    exact if_pos (by rw [hx, hy]; rfl)

/-- The complex of a layer is direct, or the composite of direct ones. -/
theorem layerUdotComplex_eq (hΦ : IsFoamation n Φ) (l : LinkLayer n) :
    layerUdotComplex hΦ l = layerComplex Φ hΦ.additive hΦ.rickardBounded l ∨
      ∃ ls h, layerUdotComplex hΦ l = directComplex hΦ ls h := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · exact .inl rfl
  · exact .inl rfl
  · by_cases h : (x.forward && y.forward) = true
    · exact .inl (if_pos h)
    · exact .inr ⟨_, _, if_neg h⟩

/-- **Left-directed crossings** are not turned. -/
theorem ladderComplex_eq_directComplex (hΦ : IsFoamation n Φ) :
    ∀ {ls : List (LinkLayer n)} {u v : List (Strand n)} (h : IsTanglePath u ls v),
      (∀ l ∈ ls, ∀ x y over, l.2.1 = Piece.cross x y over → x.forward = true ∧ y.forward = true) →
      ladderComplex hΦ ls h = directComplex hΦ ls h
  | [], _, _, _, _ => rfl
  | l :: ls, _, v, h, hl => by
    obtain ⟨rfl, h₂⟩ := h
    have e := ladderComplex_eq_directComplex hΦ h₂ fun l' hl' => hl l' (List.mem_cons_of_mem l hl')
    exact congrArg₂ hcompComplex (layerUdotComplex_eq_layerComplex hΦ l (hl l List.mem_cons_self)) e

end FoamCat

end
