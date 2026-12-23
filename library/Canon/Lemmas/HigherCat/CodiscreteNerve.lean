import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Nerves of codiscrete categories

The codiscrete category on a type has exactly one arrow between any two objects. Its nerve is a
Kan complex, contractible when the type is not empty, whose vertices are the elements of the
type. Applying this construction to the sets of simplices of a simplicial set `S` gives a
simplicial space with the same combinatorics as `S` in which every level is contractible.

## Main statements

* `HigherCat.kanComplex_nerve_codiscrete`: the nerve of a codiscrete category is a Kan complex.
* `HigherCat.isWeakEquivalence_nerveMap_functorOfFun`: a function out of a nonempty type induces
  a weak homotopy equivalence of nerves of codiscrete categories.
* `HigherCat.π₀_mk_eq_nerve_codiscrete`: the nerve of a codiscrete category is connected.
* `HigherCat.isPullback_of_isPullback_nerveMap_functorOfFun`: a pullback square between nerves of
  codiscrete categories, induced by functions, lies over a pullback square of types.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- The nerve of the codiscrete category on a type is a Kan complex. -/
theorem kanComplex_nerve_codiscrete (T : Type u) : SSet.KanComplex (nerve (Codiscrete T)) := by
  let : Groupoid (Codiscrete T) := { inv := fun _ => ⟨⟩ }
  exact kanComplex_nerve_of_groupoid _

/-- A function out of a nonempty type induces an equivalence between the codiscrete categories,
hence a weak homotopy equivalence between their nerves. -/
theorem isWeakEquivalence_nerveMap_functorOfFun {S T : Type u} [Nonempty S] (f : S → T) :
    IsWeakEquivalence (nerveMap (Codiscrete.functorOfFun f)) := by
  have : (Codiscrete.functorOfFun f).IsEquivalence :=
    { faithful := ⟨fun _ => rfl⟩
      full := ⟨fun _ => ⟨⟨⟩, rfl⟩⟩
      essSurj := ⟨fun _ => ⟨Codiscrete.mk (Classical.arbitrary S),
        ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩⟩⟩⟩ }
  exact isWeakEquivalence_nerveMap_of_isEquivalence _

/-- The nerve of a codiscrete category is connected: any two of its vertices are joined by an
edge, so they lie in one path component. -/
theorem π₀_mk_eq_nerve_codiscrete (T : Type u) (a b : (nerve (Codiscrete T)) _⦋0⦌) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  exact SSet.π₀.sound (nerve.edgeMk (⟨⟩ : x ⟶ y))

/-- The vertices of the nerve of the codiscrete category on a type are the elements of the
type. -/
def nerveCodiscreteVertexIso (T : Type u) : (nerve (Codiscrete T)) _⦋0⦌ ≅ T :=
  (nerveEquiv.trans codiscreteEquiv).toIso

/-- On vertices, the map of nerves of codiscrete categories induced by a function is that
function. -/
theorem nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom {S T : Type u} (f : S → T) :
    (nerveMap (Codiscrete.functorOfFun f)).app (op ⦋0⦌) ≫ (nerveCodiscreteVertexIso T).hom =
      (nerveCodiscreteVertexIso S).hom ≫ ↾f := by
  ext x
  rfl

/-- A pullback square between nerves of codiscrete categories, all four of whose maps are
induced by functions, lies over a pullback square of types: the square of the functions. -/
theorem isPullback_of_isPullback_nerveMap_functorOfFun {A B C D : Type u} {a : A → B}
    {b : A → C} {f : B → D} {g : C → D}
    (h : IsPullback (nerveMap (Codiscrete.functorOfFun a)) (nerveMap (Codiscrete.functorOfFun b))
      (nerveMap (Codiscrete.functorOfFun f)) (nerveMap (Codiscrete.functorOfFun g))) :
    IsPullback (↾a) (↾b) (↾f) (↾g) :=
  (h.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))).of_iso
    (nerveCodiscreteVertexIso A) (nerveCodiscreteVertexIso B) (nerveCodiscreteVertexIso C)
    (nerveCodiscreteVertexIso D) (nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom a)
    (nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom b)
    (nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom f)
    (nerveMap_functorOfFun_app_comp_nerveCodiscreteVertexIso_hom g)

end HigherCat
