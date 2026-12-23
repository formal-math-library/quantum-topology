/-
Values of 1-morphisms of the dicategory object of morphisms.
-/
import Canon.Lemmas.FurtherNotions.Dicategory.Arrow
import Canon.Lemmas.TensorCat.SingleObjAction
import Canon.StatementNotions.Dicategory.MoveEnds
import Mathlib.Data.Int.Order.Units

/-!
# 1-morphisms that are morphisms

In the dicategory object of a symmetric monoidal groupoid `G`, the 1-morphisms are the morphisms of
`G`, and the isomorphisms of 1-cells are the commutative squares.

## Main definitions

* `FurtherNotions.CategoryObjects.arrowValue`: the morphism that a 1-morphism is.

## Main results

* `FurtherNotions.CategoryObjects.hasSquare_iff`: isomorphisms are commutative squares.
* `FurtherNotions.CategoryObjects.exists_tensorHom_ne`: tensor products depend on their first factor.
-/

universe u

noncomputable section

namespace FurtherNotions.CategoryObjects

open CategoryTheory MonoidalCategory FieldTheoryResults StatementNotions HomBicategory

variable {G : Type u} [SmallCategory G] [MonoidalCategory G] [SymmetricCategory G] [IsGroupoid G]
  {a a' b b' : G}

/-- The morphism of `G` that a 1-morphism is. -/
def arrowValue (D : HomBicategory (arrowDicategory G) a b) : a ⟶ b :=
  eqToHom D.2.1.symm ≫ (show Arrow G from D.1).hom ≫ eqToHom D.2.2

/-- The 1-morphism that a morphism of `G` is. -/
def ofArrow (f : a ⟶ b) : HomBicategory (arrowDicategory G) a b :=
  ⟨Arrow.mk f, rfl, rfl⟩

@[simp]
theorem arrowValue_ofArrow (f : a ⟶ b) : arrowValue (ofArrow f) = f :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- **Isomorphisms of 1-cells are commutative squares.** -/
theorem hasSquare_iff {D : HomBicategory (arrowDicategory G) a a'}
    {E : HomBicategory (arrowDicategory G) b b'} {φ : a ⟶ b} {ψ : a' ⟶ b'} :
    HasSquare (arrowDicategory G) φ ψ D.1 E.1 ↔ arrowValue D ≫ ψ = φ ≫ arrowValue E := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  have hD := arrowValue_ofArrow D.hom
  have hE := arrowValue_ofArrow E.hom
  refine ⟨fun ⟨e, hs, ht⟩ => ?_, fun h => ?_⟩
  · obtain rfl := eq_of_isEqUpTo hs
    obtain rfl := eq_of_isEqUpTo ht
    exact (congrArg (· ≫ _) hD).trans (e.hom.w.symm.trans (congrArg (_ ≫ ·) hE).symm)
  · let iso {x y : G} (f : x ⟶ y) : x ≅ y := asIso f
    exact ⟨Arrow.isoMk (iso φ) (iso ψ)
      ((congrArg (φ ≫ ·) hE).symm.trans (h.symm.trans (congrArg (· ≫ ψ) hD))),
      isEqUpTo_refl _, isEqUpTo_refl _⟩

/-- Two 1-morphisms are isomorphic over every morphism of their sources. -/
theorem exists_hasSquare_source (D : HomBicategory (arrowDicategory G) a a')
    (E : HomBicategory (arrowDicategory G) b b') (φ : a ⟶ b) :
    ∃ ψ : a' ⟶ b', HasSquare (arrowDicategory G) φ ψ D.1 E.1 :=
  ⟨inv (arrowValue D) ≫ φ ≫ arrowValue E, hasSquare_iff.2 (IsIso.hom_inv_id_assoc _ _)⟩

/-- Two 1-morphisms are isomorphic over every morphism of their targets. -/
theorem exists_hasSquare_target (D : HomBicategory (arrowDicategory G) a a')
    (E : HomBicategory (arrowDicategory G) b b') (ψ : a' ⟶ b') :
    ∃ φ : a ⟶ b, HasSquare (arrowDicategory G) φ ψ D.1 E.1 :=
  ⟨arrowValue D ≫ ψ ≫ inv (arrowValue E), hasSquare_iff.2 (by simp)⟩

/-- The tensor product of morphisms of a symmetric monoidal groupoid depends on the first one, and
not only on its ends. -/
theorem exists_tensorHom_ne : ∃ (G : Type) (_ : SmallCategory G) (_ : MonoidalCategory G)
    (_ : SymmetricCategory G) (_ : IsGroupoid G) (a : G) (f g : a ⟶ a), f ⊗ₘ 𝟙 a ≠ g ⊗ₘ 𝟙 a :=
  letI := SingleObj.commMonoidalCategory ℤˣ
  ⟨SingleObj ℤˣ, inferInstance, inferInstance, { braiding := fun _ _ => Iso.refl _ }, inferInstance,
    SingleObj.star ℤˣ, (1 : ℤˣ), (-1 : ℤˣ), show (1 * 1 : ℤˣ) ≠ -1 * 1 by decide⟩

end FurtherNotions.CategoryObjects
