import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle

/-!
# Stable tangles of official diagrams

The proofs turn a planar matching into a stable tangle. Composites of official diagrams go to
products, and of two diagrams side by side the right one is shifted.

## Main results

* `stableDiagram`: the stable tangle of an official diagram.
* `stableDiagram_mul`, `stableDiagram_tensor`: the operations.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open Canon Canon.TL CategoryTheory
open TemperleyLiebB (Diagram)

variable {R : Type*} [CommRing R] {δ : R} {m n m' n' k : ℕ}

variable (δ) in
/-- The stable tangle, in the sense of the proofs, of an official diagram. -/
def stableDiagram (a : Diagram m n) : Canon.TL.StableTangle δ :=
  stableOf (diagram δ ((matchingEquiv m n).symm a))

/-- The stable tangle does not change when the numbers of points are written differently. -/
theorem stableDiagram_cast (h : m = m') (h' : n = n') (a : Diagram m n) :
    stableDiagram δ (cast (congrArg₂ Diagram h h') a) = stableDiagram δ a := by
  subst h h'
  rfl

/-- Straight strands are the unit. -/
theorem stableDiagram_id (n : ℕ) : stableDiagram δ (Diagram.id n) = 1 := by
  rw [← matchingEquiv_id, stableDiagram, Equiv.symm_apply_apply, diagram_id, stableOf_id]

/-- Stable tangles of diagrams are stacked. -/
theorem stableDiagram_mul (a : Diagram m n) (b : Diagram n k) :
    stableDiagram δ b * stableDiagram δ a = δ ^ a.loops b • stableDiagram δ (a.comp b) := by
  obtain ⟨D, rfl⟩ := (matchingEquiv m n).surjective a
  obtain ⟨E, rfl⟩ := (matchingEquiv n k).surjective b
  simp only [stableDiagram, ← matchingEquiv_comp, Equiv.symm_apply_apply, stableOf_mul,
    diagram_comp, map_smul, loopCount_eq]

/-- Of two diagrams side by side the right one is shifted. -/
theorem stableDiagram_tensor (a : Diagram m n) (b : Diagram m' n') :
    stableDiagram δ (a.tensor b) =
      stableDiagram δ a * (stableStrands δ).sh m (stableDiagram δ b) := by
  obtain ⟨D, rfl⟩ := (matchingEquiv m n).surjective a
  obtain ⟨E, rfl⟩ := (matchingEquiv m' n').surjective b
  rw [← matchingEquiv_tensor]
  simp only [stableDiagram, Equiv.symm_apply_apply]
  rw [sh_stableOf, ← stableOf_padRight (k := n') rfl rfl (diagram δ D), padRight_apply, castHom_rfl,
    stableOf_mul, tensorHom_comp, Category.id_comp, Category.comp_id, tensorHom_diagram]

end Published2.Links.TemperleyLieb
