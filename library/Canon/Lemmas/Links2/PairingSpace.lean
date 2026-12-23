/-
The structure maps of the symmetric monoidal Segal space of an ordered commutative monoid.
-/
import Canon.Lemmas.CobordismLow.DimensionOne.OrderedMonoid
import Canon.Lemmas.Links2.HomotopyFibrePoint

/-!
# The Segal space of an ordered commutative monoid on pairs of elements

## Main results

* `Published2.NondegeneratePairing.element_fold`: a pair goes to the product of its elements.
* `Published2.NondegeneratePairing.element_unit`: the unit is the element `1`.
* `Published2.NondegeneratePairing.exists_pair`: any two elements form a pair.
-/

universe u

open CategoryTheory HigherCat NUpleSimplicialSpace

namespace Published2.NondegeneratePairing

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The image of a pair of elements under the fold is the product of the two elements. -/
theorem element_fold (t : ((orderedGamma M).obj (2 : ℕ)).Obj) :
    orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.ofFun ![1, 1])) t) =
      orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 0)) t) *
        orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 1)) t) := by
  let c : MonoidChain M 2 := orderNerve.pt (P := MonoidChain M 2) t
  refine (MonoidChain.push_step _ c (0 : Fin 1)).trans ?_
  rw [Fin.prod_univ_two]
  exact congrArg₂ (· * ·) (MonoidChain.push_segalMorphism 0 c).symm
    (MonoidChain.push_segalMorphism 1 c).symm

/-- The unit object is the element `1`. -/
theorem element_unit (t : ((orderedGamma M).obj (0 : ℕ)).Obj) :
    orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.unitHom (1 : ℕ))) t) = 1 :=
  (MonoidChain.push_step _ (orderNerve.pt (P := MonoidChain M 0) t) (0 : Fin 1)).trans
    (Finset.prod_of_isEmpty _)

/-- Any two elements form a pair. -/
theorem exists_pair (a b : M) : ∃ t : ((orderedGamma M).obj (2 : ℕ)).Obj,
    orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 0)) t) = a ∧
      orderedGamma.element (objMap ((orderedGamma M).map (SegalGamma.segalMorphism 2 1)) t) = b := by
  let c : MonoidChain M 2 := MonoidChain.ofList (List.ofFn ![a, b]) 2
  exact ⟨monoidNerve.point c,
    (MonoidChain.push_segalMorphism 0 c).trans (MonoidChain.ofList_ofFn_step ![a, b] 0),
    (MonoidChain.push_segalMorphism 1 c).trans (MonoidChain.ofList_ofFn_step ![a, b] 1)⟩

end Published2.NondegeneratePairing
