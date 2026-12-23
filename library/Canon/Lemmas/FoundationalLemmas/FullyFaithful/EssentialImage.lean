import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Types.Basic

/-!
# Essential surjectivity asks for invertible edges

In the category of a one-point and a two-point set there are maps both ways between the two
objects, and no bijection: the functor at the point is not essentially surjective.
-/

universe u

open CategoryTheory Simplicial SSet

namespace FoundationalLemmas.FullyFaithful

/-- Objects of the nerve of a category that are isomorphic as vertices are isomorphic. -/
theorem nonempty_iso_of_isIsomorphic {C : Type u} [Category.{u} C] {x y : (nerve C) _⦋0⦌}
    (h : SSet.IsIsomorphic x y) : Nonempty (nerveEquiv x ≅ nerveEquiv y) := by
  obtain ⟨e, he⟩ := h
  have h₀ : CategoryTheory.IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := he
  have := (Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve C)))).map_isIso
      (Truncated.HomotopyCategory.homMk e.toTruncated)
  have key : (Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((truncation 2).obj (nerve C)))).map
        (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e :=
    Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  rw [key] at this
  have hi : CategoryTheory.IsIso (nerve.homEquiv e) := this
  exact ⟨asIso (nerve.homEquiv e)⟩

/-- The functor at the one-point set, into the category of a one-point and a two-point set, is
not essentially surjective, though there are maps to and from the two-point set. -/
theorem not_isEssentiallySurjective_const_point :
    ¬ SSet.Quasicategory.IsEssentiallySurjective
      (SSet.const (nerveEquiv.symm true) :
        nerve (InducedCategory Type fun b : Bool => if b then PUnit.{1} else Bool) ⟶
          nerve (InducedCategory Type fun b : Bool => if b then PUnit.{1} else Bool)) := by
  intro h
  obtain ⟨x, hx⟩ := h (nerveEquiv.symm false)
  obtain ⟨i⟩ := nonempty_iso_of_isIsomorphic hx
  have e : PUnit.{1} ≃ Bool := ((inducedFunctor _).mapIso i).toEquiv
  exact Bool.noConfusion (e.symm.injective (Subsingleton.elim (e.symm true) (e.symm false)))

end FoundationalLemmas.FullyFaithful
