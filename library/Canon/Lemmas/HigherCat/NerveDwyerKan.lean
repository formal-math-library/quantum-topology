import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.DiscreteHom

/-!
# Equivalences of categories give Dwyer–Kan equivalences of nerves

For the nerve of a category, viewed as a 1-uple simplicial space with discrete levels, this
file proves the two facts that make a functor which is bijective on morphisms and hits every
object up to isomorphism into a Dwyer–Kan equivalence of nerves.

## Main results

* `HigherCat.discreteSpace.isEquivalentObj_nerve_of_iso`: isomorphic objects of a category are
  equivalent objects of its nerve.
* `HigherCat.discreteSpace.isDwyerKanEquivalence_map_nerveMap`: the nerve of a fully faithful
  and essentially surjective functor is a Dwyer–Kan equivalence.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace discreteSpace

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- In the nerve of a category, the arrows of two composable morphisms and of their composite
are the two sides and the composite of a composition witness, up to the relation
`IsEquivalentObj` on the spaces of arrows. -/
theorem nerve_exists_comp_quot {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (h : ((discreteSpace.obj (nerve C)).homSpace (nerveEquiv.symm x) (nerveEquiv.symm z)).Obj)
    (hh : f ≫ g = nerveHomEquiv x z h) :
    ∃ t : ((discreteSpace.obj (nerve C)).compSpace (nerveEquiv.symm x) (nerveEquiv.symm y)
        (nerveEquiv.symm z)).Obj,
      Quot.mk (IsEquivalentObj _) (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t) =
          Quot.mk _ ((nerveHomEquiv x y).symm f) ∧
        Quot.mk (IsEquivalentObj _) (objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t) =
          Quot.mk _ ((nerveHomEquiv y z).symm g) ∧
        Quot.mk (IsEquivalentObj _)
          (objMap ((discreteSpace.obj (nerve C)).compComposite _ _ _) t) = Quot.mk _ h := by
  obtain ⟨t, h1, h2, h3⟩ := (nerve_exists_comp_iff ((nerveHomEquiv x y).symm f)
    ((nerveHomEquiv y z).symm g) h).2
    (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hh)
  exact ⟨t, Quot.sound h1, Quot.sound h2, Quot.sound h3⟩

/-- Isomorphic objects of a category are equivalent objects of its nerve, viewed as a 1-uple
simplicial space with discrete levels. -/
theorem isEquivalentObj_nerve_of_iso {x y : C} (e : x ≅ y) :
    IsEquivalentObj (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) := by
  have h₁ := nerve_exists_comp_quot e.hom e.inv
    ((discreteSpace.obj (nerve C)).idHom (nerveEquiv.symm x))
    (e.hom_inv_id.trans (nerveHomEquiv_idHom x).symm)
  have h₂ := nerve_exists_comp_quot e.inv e.hom
    ((discreteSpace.obj (nerve C)).idHom (nerveEquiv.symm y))
    (e.inv_hom_id.trans (nerveHomEquiv_idHom y).symm)
  exact (IsEquivalentObj.eq_2 0 (discreteSpace.obj (nerve C)) (nerveEquiv.symm x)
    (nerveEquiv.symm y)).mpr ⟨Quot.mk _ ((nerveHomEquiv x y).symm e.hom),
      Quot.mk _ ((nerveHomEquiv y x).symm e.inv), h₁, h₂⟩

/-- A functor that is bijective on the morphisms between any two objects and whose image meets
every isomorphism class of objects induces a Dwyer–Kan equivalence between the nerves of its
source and target, viewed as 1-uple simplicial spaces with discrete levels. -/
theorem isDwyerKanEquivalence_map_nerveMap (F : C ⥤ D)
    (hF : ∀ x x' : C, Function.Bijective (F.map : (x ⟶ x') → (F.obj x ⟶ F.obj x')))
    (hE : ∀ d : D, ∃ c : C, Nonempty (F.obj c ≅ d)) :
    IsDwyerKanEquivalence (discreteSpace.map (nerveMap F)) := by
  have ess : ∀ y : (nerve D) _⦋0⦌, ∃ x : (nerve C) _⦋0⦌,
      IsEquivalentObj (discreteSpace.obj (nerve D)) ((nerveMap F).app (op ⦋0⦌) x) y := fun y => by
    obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨c, ⟨e⟩⟩ := hE d
    refine ⟨nerveEquiv.symm c, ?_⟩
    rw [nerveMap_app_nerveEquiv_symm F c]
    exact isEquivalentObj_nerve_of_iso e
  have key : ∀ x x' : (nerve C) _⦋0⦌,
      IsDwyerKanEquivalence (homSpaceMap (discreteSpace.map (nerveMap F)) x x') :=
    fun x x' => (isWeakEquivalence_homSpaceMap_nerveMap_iff F x x').2 (hF _ _)
  exact ⟨ess, key⟩

end discreteSpace

end HigherCat
