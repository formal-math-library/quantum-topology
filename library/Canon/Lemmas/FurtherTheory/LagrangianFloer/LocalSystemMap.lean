/-
Pull back of local systems of double covers.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemSections

/-!
# Pull back of local systems of double covers

A map of double covers over a map `G` of the bases, which separates the two sheets, pulls back odd
functions.  This gives a map from the local system of one cover to the direct image of that of the
other one.

## Main definitions

* `FurtherTheory.LagrangianFloer.localSystemMap`: the map of local systems.

## Main results

* `FurtherTheory.LagrangianFloer.localSystemMap_localSection`: its values on odd functions.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Map

variable {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}

/-- A map of double covers which separates the sheets commutes with their exchange. -/
theorem map_sheetSwap {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {G : U' → U}
    {m : Q' → Q} (hm : ∀ y, p (m y) = G (p' y)) (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)
    (y : Q') :
    m (hp'.sheetSwap y) = hp.sheetSwap (m y) := by
  refine Set.eq_of_ne_of_ncard_preimage_eq_two hp.2 (y := m y) ?_ ?_ (hp.otherPoint_ne _)
    (hp.apply_otherPoint _)
  · exact fun e => hp'.otherPoint_ne y (hm' _ _ (hp'.apply_otherPoint y) e)
  · exact (hm _).trans ((congrArg G (hp'.apply_otherPoint y)).trans (hm y).symm)

variable (k : Type) [CommRing k] (hp : IsDoubleCovering p) (hp' : IsDoubleCovering p')
  (G : C(U', U)) (m : C(Q', Q)) (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)

include hm in
theorem mapsTo_preimage (V : Set U) : Set.MapsTo m (p' ⁻¹' (G ⁻¹' V)) (p ⁻¹' V) := fun y hy => by
  rwa [Set.mem_preimage, hm]

/-- The pull back of odd functions along a map of double covers. -/
def oddFunctionPresheafMap : oddFunctionPresheaf k hp ⟶
    (Opens.map (TopCat.ofHom G)).op ⋙ oddFunctionPresheaf k hp' where
  app V :=
    have hV := mapsTo_preimage G m hm V.unop.1
    ModuleCat.ofHom ((LinearMap.funLeft k k (hV.restrict m _ _)).restrict fun s hs =>
      ⟨hs.1.comp_continuous (m.continuous.restrict hV), fun y h h' =>
        (congrArg s (Subtype.ext (map_sheetSwap hm hm' y))).trans
          (hs.2 (m y) (hV h) (map_sheetSwap hm hm' y ▸ hV h'))⟩)

/-- The map from the local system of a double cover to the direct image of that of another one. -/
def localSystemMap :
    localSystem k hp ⟶ (directImageFunctor k (TopCat.ofHom G)).obj (localSystem k hp') :=
  (CochainComplex.singleFunctor _ 0).map ⟨sheafifyLift _
      (oddFunctionPresheafMap k hp hp' G m hm hm' ≫ Functor.whiskerLeft
        (Opens.map (TopCat.ofHom G)).op (toSheafify _ (oddFunctionPresheaf k hp')))
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom G)).obj _).property⟩ ≫
    (HomologicalComplex.singleMapHomologicalComplex _ _ 0).inv.app _

end Map

/-- The value in degree zero of a map of objects as a map of complexes. -/
theorem singleObjXSelf_inv_comp_map {C D : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [Category D] [Preadditive D] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {A : D}
    {B : C} (x : A ⟶ F.obj B) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫
        ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map x ≫
          (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app B).f 0 =
      x ≫ F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv := by
  have h {X Y A B C : D} (e : X ≅ A) (f : Y ≅ B) (x : A ⟶ B) (y : B ⟶ C) :
      e.inv ≫ (e.hom ≫ x ≫ f.inv) ≫ f.hom ≫ y = x ≫ y := by simp
  rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  exact h _ _ _ _

variable {k : Type} [CommRing k] {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q]
  {p : Q → U} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'} (hp : IsDoubleCovering p)
  (hp' : IsDoubleCovering p') (G : C(U', U)) (m : C(Q', Q)) (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)

/-- The map of local systems pulls back the sections given by odd functions. -/
theorem localSystemMap_localSection (V : Opens (TopCat.of U)) (s : oddFunctions k hp V) :
    ((localSystemMap k hp hp' G m hm hm').f 0).hom.app (op V) (localSection k hp V s) =
      localSection k hp' ((Opens.map (TopCat.ofHom G)).obj V)
        ((oddFunctionPresheafMap k hp hp' G m hm hm').app (op V) s) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom G)
  let S := (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U')) (ModuleCat.{0} k)).obj
    (oddFunctionPresheaf k hp')
  let φ := oddFunctionPresheafMap k hp hp' G m hm hm' ≫ Functor.whiskerLeft
    (Opens.map (TopCat.ofHom G)).op (toSheafify (Opens.grothendieckTopology (TopCat.of U'))
      (oddFunctionPresheaf k hp'))
  let x : (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} k)).obj
    (oddFunctionPresheaf k hp) ⟶ F.obj S := ⟨sheafifyLift _ φ (F.obj S).property⟩
  have h := singleObjXSelf_inv_comp_map F x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun a => a.hom) h) (op V))
    ((toSheafify (Opens.grothendieckTopology (TopCat.of U)) (oddFunctionPresheaf k hp)).app
        (op V) s)).trans ?_
  refine congrArg ((F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S).inv).hom.app
    (op V)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift _ φ _) (op V)) s

end FurtherTheory.LagrangianFloer

end
