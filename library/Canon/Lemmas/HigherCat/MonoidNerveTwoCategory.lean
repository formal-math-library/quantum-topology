import Canon.HigherCat.HomotopyTwoCategory
import Canon.Lemmas.HigherCat.MonoidNerveFibre
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The homotopy 2-category of the double nerve of an ordered monoid

The homotopy 2-category of the double nerve of a monoid with a partial order compatible with the
product has one object up to equality of values: arrows are given by elements, composed by the
product with the identity `1`, and a 2-morphism is an inequality. An adjunction is a pair of
inequalities.

## Main statements

* `HigherCat.monoidFibre.value_horizontalComp`, `value_unitArrow`.
* `HigherCat.monoidFibre.nonempty_adjunction_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace monoidFibre

section Preorder

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- The element of the unit arrow is `1`. -/
theorem value_unitArrow (a : (space M).Obj) : value (unitArrow (space M) a) = 1 := by
  have h := chain_faceFunctor (SimplexCategory.σ 0) (a := ![a]) (b := ![a, a])
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (vertexSelf (space M) a)
  exact (congrArg (fun c : MonoidChain M 1 => c.1 0 1) h).trans
    ((chain (vertexSelf (space M) a)).2.1 _ _ (Subsingleton.elim (α := Fin 1) _ _).le)

end Preorder

section PartialOrder

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- Composition of arrows is the product of their elements, first arrow first. -/
theorem value_horizontalComp (hS : IsNFoldSegal (space M)) {a b c : (space M).Obj}
    (f : ArrowCat (space M) a b) (g : ArrowCat (space M) b c) :
    value ((horizontalComp hS a b c).obj (f, g)) = value f * value g := by
  have := isEquivalence_twoEdges hS a b c
  obtain ⟨t, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (space M).twoEdges a b c) (f, g)
  refine (value_eq_of_iso hS ((horizontalComp hS a b c).mapIso e.symm ≪≫
    ((triangleCell hS a b c).app t).symm)).trans ?_
  refine (value_longEdge t).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact value_eq_of_iso hS ((CategoryTheory.Prod.fst _ _).mapIso e)
  · exact value_eq_of_iso hS ((CategoryTheory.Prod.snd _ _).mapIso e)

/-- An adjunction of two arrows is a pair of inequalities between their elements. -/
theorem nonempty_adjunction_iff (hS : IsNFoldSegal (space M)) {a b : (space M).Obj}
    (f : ArrowCat (space M) a b) (g : ArrowCat (space M) b a) :
    letI := homotopyTwoCategory (space M) hS
    Nonempty (Bicategory.Adjunction (a := a) (b := b) f g) ↔
      1 ≤ value f * value g ∧ value g * value f ≤ 1 := by
  let := homotopyTwoCategory (space M) hS
  constructor
  · rintro ⟨adj⟩
    have h₁ := (nonempty_hom_iff_value hS (unitArrow (space M) a)
      ((horizontalComp hS a b a).obj (f, g))).1 ⟨adj.unit⟩
    have h₂ := (nonempty_hom_iff_value hS ((horizontalComp hS b a b).obj (g, f))
      (unitArrow (space M) b)).1 ⟨adj.counit⟩
    rw [value_unitArrow, value_horizontalComp] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [← value_unitArrow a, ← value_horizontalComp hS f g] at h₁
    rw [← value_unitArrow b, ← value_horizontalComp hS g f] at h₂
    obtain ⟨η⟩ := (nonempty_hom_iff_value hS _ _).2 h₁
    obtain ⟨ε⟩ := (nonempty_hom_iff_value hS _ _).2 h₂
    exact ⟨{ unit := η
             counit := ε
             left_triangle := (subsingleton_hom hS _ _).elim _ _
             right_triangle := (subsingleton_hom hS _ _).elim _ _ }⟩

end PartialOrder

end monoidFibre

end HigherCat
