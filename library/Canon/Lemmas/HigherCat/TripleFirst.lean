import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.TripleSpace

/-!
# Triples of arrows from their first edge and their last face

* `HigherFusion.Condensation.isWeakEquivalence_face₀_first_app`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A triple of arrows is determined by its first edge and its last face. -/
theorem isWeakEquivalence_face₀_first_app (hX : IsNFoldSegal X) (x y z w : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (X.tripleFace₃ x y z w ≫ X.compFirst x y z)
      (X.tripleFace₀ x y z w)).app K) := by
  let S := X.curry ⋙ (evaluation _ _).obj K
  have h : IsSegalSpace S := hX.1.isSegalSpace_curry_comp_evaluation K.unop
  let p : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun o =>
    (X.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) o
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := h.1 3
  exact tetraSpace.isWeakEquivalence_lift_edge_face₀ S (p x) (p y) (p z) (p w)
    (h.2 1 2)

end HigherFusion.Condensation
