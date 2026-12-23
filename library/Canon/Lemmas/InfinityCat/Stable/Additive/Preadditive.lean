import Canon.Lemmas.InfinityCat.Stable.Additive.Biproduct
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.OfBiproducts

/-!
# The homotopy category of a stable ∞-category is additive

Biproducts make the morphisms of the homotopy category commutative monoids, and the complement
of the codiagonal of each object gives minus the identity (Lurie, *Higher algebra*,
Lemma 1.1.2.9).

## Main definitions and results

* `InfinityCat.hoPreadditive`: the preadditive structure.
* `InfinityCat.hasFiniteBiproducts_hoFunctor`: finite biproducts.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open CategoryTheory.SemiadditiveOfBinaryBiproducts

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

attribute [local instance] addCommMonoidHomOfHasBinaryBiproducts

/-- Every morphism into an object of a category with biproducts has an additive inverse as soon as
the codiagonal of the object has a complement. -/
theorem exists_add_eq_zero_of_complement {D : Type*} [Category D] [HasZeroMorphisms D]
    [HasBinaryBiproducts D] {X Y : D} (f : X ⟶ Y) {w : Y ⟶ Y ⊞ Y}
    (hw : w ≫ biprod.snd = 𝟙 Y) (hw' : w ≫ biprod.desc (𝟙 Y) (𝟙 Y) = 0) :
    ∃ g : X ⟶ Y, g + f = 0 := by
  refine ⟨f ≫ w ≫ biprod.fst, ?_⟩
  have e : (w ≫ biprod.fst) + 𝟙 Y = 0 := by
    rw [add_eq_left_addition]
    refine Eq.trans ?_ hw'
    congr 1
    ext <;> simp [hw]
  calc (f ≫ w ≫ biprod.fst) + f = f ≫ (w ≫ biprod.fst) + f ≫ 𝟙 Y := by rw [Category.comp_id]
    _ = f ≫ ((w ≫ biprod.fst) + 𝟙 Y) := (comp_add _ _ _).symm
    _ = 0 := by rw [e, comp_zero]

/-- Morphisms of the homotopy category of a stable ∞-category have additive inverses. -/
theorem exists_add_eq_zero [HasZeroMorphisms (hoFunctor.obj C)]
    [HasBinaryBiproducts (hoFunctor.obj C)] (hC : IsStableCategory C)
    {X Y : hoFunctor.obj C} (f : X ⟶ Y) : ∃ g : X ⟶ Y, g + f = 0 := by
  have := hC.quasicategory
  obtain ⟨y, rfl⟩ : ∃ y, hoObj y = Y := ⟨Y.as.as, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : C _⦋0⦌, hoObj Z = (hoObj y ⊞ hoObj y) := ⟨(hoObj y ⊞ hoObj y).as.as, rfl⟩
  let e : hoObj Z ≅ hoObj y ⊞ hoObj y := eqToIso hZ
  obtain ⟨w, hw, hw'⟩ := exists_complement hC (x := y) (y := y) (biprod.inl ≫ e.inv)
    (biprod.inr ≫ e.inv) (e.hom ≫ biprod.desc (𝟙 (hoObj y)) (𝟙 (hoObj y))) (e.hom ≫ biprod.snd)
    (by simp) (by simp) (by simp)
  exact exists_add_eq_zero_of_complement f (w := w ≫ e.hom)
    ((Category.assoc _ _ _).trans hw) ((Category.assoc _ _ _).trans hw')

/-- **The homotopy category of a stable ∞-category is preadditive.** -/
@[instance_reducible]
def hoPreadditive (hC : IsStableCategory C) : Preadditive (hoFunctor.obj C) :=
  haveI := hC.quasicategory
  haveI := hasZeroObject_hoFunctor hC.exists_zero
  letI : HasZeroMorphisms (hoFunctor.obj C) := HasZeroObject.zeroMorphismsOfZeroObject
  haveI := hasBinaryBiproducts_hoFunctor hC
  { homGroup := fun X Y =>
      let M : AddCommMonoid (X ⟶ Y) := addCommMonoidHomOfHasBinaryBiproducts X Y
      { M with
        neg := fun f => (exists_add_eq_zero hC f).choose
        neg_add_cancel := fun f => (exists_add_eq_zero hC f).choose_spec
        zsmul := letI : Neg (X ⟶ Y) := ⟨fun f => (exists_add_eq_zero hC f).choose⟩; zsmulRec }
    add_comp := fun _ _ _ f f' g => add_comp f f' g
    comp_add := fun _ _ _ f g g' => comp_add f g g' }

/-- The homotopy category of a stable ∞-category has finite biproducts. -/
theorem hasFiniteBiproducts_hoFunctor (hC : IsStableCategory C) :
    letI := hoPreadditive hC
    HasFiniteBiproducts (hoFunctor.obj C) := by
  let := hoPreadditive hC
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hC
  have : HasFiniteProducts (hoFunctor.obj C) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end InfinityCat
