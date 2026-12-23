/-
The laws of horizontal composition of bounded complexes, up to isomorphism.
-/
import Canon.FoamCategories.ComplexComposite
import Canon.Lemmas.FoamCategories.Complexes.Associativity
import Canon.Lemmas.MatrixFactorization.ComplexEquiv
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The laws of horizontal composition of bounded complexes

* `FoamCat.mapBifunctorSingleIso`: the composite of an object in degree `0` with a complex.
* `FoamCat.hcompComplexLeftUnitor`: the identity complex is a left unit.
* `FoamCat.hcompComplexAssociator`: horizontal composition is associative.
* `FoamCat.hcompComplexHomotopyEquiv`: it respects homotopy equivalences.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

universe w v u

namespace FoamCat

section Single

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] [HasZeroObject C₁]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  (X : C₁) (L : CochainComplex C₂ ℤ)
  [HasMapBifunctor ((single C₁ (ComplexShape.up ℤ) 0).obj X) L F (ComplexShape.up ℤ)]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The inclusion of the only summands of the composite of an object in degree `0` with a
complex, as a map of complexes. -/
def mapBifunctorSingleHom :
    ((F.obj X).mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      mapBifunctor ((single C₁ (ComplexShape.up ℤ) 0).obj X) L F (ComplexShape.up ℤ) where
  f m := (F.map (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv).app (L.X m) ≫
    ιMapBifunctor _ L F (ComplexShape.up ℤ) 0 m m (zero_add m)
  comm' m m' h := by
    have h₀ : m + 1 = m' := h
    subst h₀
    rw [Functor.mapHomologicalComplex_obj_d, Category.assoc]
    change (F.map _).app (L.X m) ≫ ιMapBifunctor _ L F _ 0 m m _ ≫
      (mapBifunctor.D₁ _ L F _ m (m + 1) + mapBifunctor.D₂ _ L F _ m (m + 1)) = _
    rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl) m (m + 1)
        (by simp; omega),
      mapBifunctor.d₂_eq _ _ _ _ 0 (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl) (m + 1)
        (zero_add _), single_obj_d, Functor.map_zero]
    simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The composite of an object in degree `0` with a complex is the image of the complex. -/
def mapBifunctorSingleIso :
    ((F.obj X).mapHomologicalComplex (ComplexShape.up ℤ)).obj L ≅
      mapBifunctor ((single C₁ (ComplexShape.up ℤ) 0).obj X) L F (ComplexShape.up ℤ) :=
  Hom.isoOfComponents
    (fun m =>
      { hom := (mapBifunctorSingleHom F X L).f m
        inv := mapBifunctorDesc fun i j hij => if hi : i = 0 then
          (F.map (singleObjXIsoOfEq (ComplexShape.up ℤ) 0 X i hi).hom).app (L.X j) ≫
            eqToHom (by
              have h₀ : i + j = m := hij
              obtain rfl : j = m := by omega
              rfl) else 0
        hom_inv_id := by
          simp only [mapBifunctorSingleHom, Category.assoc, ι_mapBifunctorDesc, dite_true,
            eqToHom_refl, Category.comp_id]
          change (F.map (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv ≫
            F.map (singleObjXSelf (ComplexShape.up ℤ) 0 X).hom).app (L.X m) = _
          rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
          rfl
        inv_hom_id := mapBifunctor.hom_ext fun i j hij => by
          have h₀ : i + j = m := hij
          rw [Category.comp_id, ι_mapBifunctorDesc_assoc]
          by_cases hi : i = 0
          · subst hi
            obtain rfl : j = m := by omega
            simp only [dite_true, eqToHom_refl, Category.comp_id, mapBifunctorSingleHom,
              ← Category.assoc]
            change (F.map (singleObjXSelf (ComplexShape.up ℤ) 0 X).hom ≫
              F.map (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv).app (L.X j) ≫ _ = _
            rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
            exact Category.id_comp _
          · exact ((F.flip.obj (L.X j)).map_isZero
              (isZero_single_obj_X (ComplexShape.up ℤ) 0 X i hi)).eq_of_src _ _ })
    fun m m' h => (mapBifunctorSingleHom F X L).comm m m'

end Single

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

/-- Homotopy equivalent factors give homotopy equivalent horizontal composites. -/
def hcompComplexHomotopyEquiv {a b c : B} {K K' : BoundedHomComplex a b}
    {L L' : BoundedHomComplex b c} (e : HomotopyEquiv K.1 K'.1) (f : HomotopyEquiv L.1 L'.1) :
    HomotopyEquiv (hcompComplex K L).1 (hcompComplex K' L').1 :=
  haveI := precomposing_additive a b c
  haveI : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  mapBifunctorHomotopyEquiv (precomposing a b c) (ComplexShape.up ℤ) e f

/-- The identity complex is a left unit for horizontal composition. -/
def hcompComplexLeftUnitor {a b : B} (L : BoundedHomComplex a b) :
    (hcompComplex (identityComplex a) L).1 ≅ L.1 :=
  haveI := precomposing_additive a a b
  haveI : ∀ g : a ⟶ a, ((precomposing a a b).obj g).Additive := precomposing_obj_additive a a b
  haveI : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  haveI : HasMapBifunctor ((single (a ⟶ a) (ComplexShape.up ℤ) 0).obj (𝟙 a)) L.1
      (precomposing a a b) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a a b) (identityComplex a).2 L.2
  (mapBifunctorSingleIso (precomposing a a b) (𝟙 a) L.1).symm ≪≫
    Hom.isoOfComponents (fun m => λ_ (L.1.X m)) fun m m' _ =>
      (leftUnitor_naturality (L.1.d m m')).symm

/-- Horizontal composition of bounded complexes is associative. -/
def hcompComplexAssociator {a b c d : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (M : BoundedHomComplex c d) :
    (hcompComplex (hcompComplex K L) M).1 ≅ (hcompComplex K (hcompComplex L M)).1 :=
  haveI := precomposing_additive a b c
  haveI := precomposing_additive b c d
  haveI := precomposing_additive a b d
  haveI := precomposing_additive a c d
  haveI : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  haveI : ∀ g : b ⟶ c, ((precomposing b c d).obj g).Additive := precomposing_obj_additive b c d
  haveI : ∀ g : a ⟶ b, ((precomposing a b d).obj g).Additive := precomposing_obj_additive a b d
  haveI : ∀ g : a ⟶ c, ((precomposing a c d).obj g).Additive := precomposing_obj_additive a c d
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  haveI := hasMapBifunctor_of_isBounded (precomposing b c d) L.2 M.2
  haveI : HasMapBifunctor (mapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ)) M.1
      (precomposing a c d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a c d) (hcompComplex K L).2 M.2
  haveI : HasMapBifunctor K.1 (mapBifunctor L.1 M.1 (precomposing b c d) (ComplexShape.up ℤ))
      (precomposing a b d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b d) K.2 (hcompComplex L M).2
  haveI := hasGoodTrifunctor₁₂Obj_of_isBounded (precomposing a b c) (precomposing a c d)
    K.1 L.1 M.1 K.2 L.2
  haveI := hasGoodTrifunctor₂₃Obj_of_isBounded (precomposing a b d) (precomposing b c d)
    K.1 L.1 M.1 L.2 M.2
  let α : bifunctorComp₁₂ (precomposing a b c) (precomposing a c d) ≅
      bifunctorComp₂₃ (precomposing a b d) (precomposing b c d) :=
    NatIso.ofComponents (fun f => NatIso.ofComponents (fun g =>
      (associatorNatIsoRight f g d)) fun η => by
        ext h
        exact associator_naturality_middle f η h)
      fun η => by
        ext g h
        exact associator_naturality_left η g h
  mapBifunctorAssociator α K.1 L.1 M.1 (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

end FoamCat

end
