/-
Maps of local systems of double covers compose.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemMap

/-!
# Maps of local systems of double covers compose

## Main results

* `FurtherTheory.LagrangianFloer.localSystemMap_comp`
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- Maps of objects to the images of others compose also as maps of complexes. -/
theorem single_map_comp_map {A A' A'' : Type*} [Category A] [Category A'] [Category A''] [Abelian A]
    [Abelian A'] [Abelian A''] (F : A' ⥤ A) [F.Additive] (F' : A'' ⥤ A') [F'.Additive]
    {X : A} {X' : A'} {X'' : A''} (s : X ⟶ F.obj X') (s' : X' ⟶ F'.obj X'') :
    ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).map s ≫
        (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app X') ≫
      (F.mapHomologicalComplex _).map ((HomologicalComplex.single A' _ 0).map s' ≫
        (HomologicalComplex.singleMapHomologicalComplex F' _ 0).inv.app X'') =
    (HomologicalComplex.single A _ 0).map (s ≫ F.map s') ≫
      (HomologicalComplex.singleMapHomologicalComplex (F' ⋙ F) _ 0).inv.app X'' := by
  have key {X₀ Y₀ U₀ : A} {Z₀ W₀ : A'} {V₀ : A''} (x : X₀ ≅ X) (y : Y₀ ≅ F.obj X') (z : Z₀ ≅ X')
      (w : W₀ ≅ F'.obj X'') (v : V₀ ≅ X'') (u : U₀ ≅ F.obj (F'.obj X'')) :
      ((x.hom ≫ s ≫ y.inv) ≫ y.hom ≫ F.map z.inv) ≫
          F.map ((z.hom ≫ s' ≫ w.inv) ≫ w.hom ≫ F'.map v.inv) =
        (x.hom ≫ (s ≫ F.map s') ≫ u.inv) ≫ u.hom ≫ F.map (F'.map v.inv) := by
    simp
  refine HomologicalComplex.from_single_hom_ext ?_
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f]
  exact key _ _ _ _ _ _

variable (k : Type) [CommRing k] {U U' U'' Q Q' Q'' : Type} [TopologicalSpace U]
  [TopologicalSpace U'] [TopologicalSpace U''] [TopologicalSpace Q] [TopologicalSpace Q']
  [TopologicalSpace Q''] {p : Q → U} {p' : Q' → U'} {p'' : Q'' → U''} (hp : IsDoubleCovering p)
  (hp' : IsDoubleCovering p') (hp'' : IsDoubleCovering p'') (G : C(U', U)) (m : C(Q', Q))
  (hm : ∀ y, p (m y) = G (p' y)) (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) (G' : C(U'', U'))
  (m' : C(Q'', Q')) (hn : ∀ y, p' (m' y) = G' (p'' y))
  (hn' : ∀ y z, p'' y = p'' z → m' y = m' z → y = z)
  (hr : ∀ y, p (m (m' y)) = G (G' (p'' y)))
  (hr' : ∀ y z, p'' y = p'' z → m (m' y) = m (m' z) → y = z)

/-- Pull backs of odd functions compose. -/
theorem oddFunctionPresheafMap_comp : oddFunctionPresheafMap k hp hp' G m hm hm' ≫
      Functor.whiskerLeft (Opens.map (TopCat.ofHom G)).op
        (oddFunctionPresheafMap k hp' hp'' G' m' hn hn') =
    oddFunctionPresheafMap k hp hp'' (G.comp G') (m.comp m') hr hr' :=
  rfl

/-- Maps of local systems of double covers compose. -/
theorem localSystemMap_comp : localSystemMap k hp hp' G m hm hm' ≫
      (directImageFunctor k (TopCat.ofHom G)).map (localSystemMap k hp' hp'' G' m' hn hn') =
    localSystemMap k hp hp'' (G.comp G') (m.comp m') hr hr' := by
  refine (single_map_comp_map (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom G))
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom G')) _ _).trans
    (congrArg (fun s => (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map s ≫ _) ?_)
  refine ObjectProperty.hom_ext _ ?_
  refine sheafify_hom_ext _ _ _ ((TopCat.Sheaf.pushforward (ModuleCat.{0} k)
    (TopCat.ofHom (G.comp G'))).obj _).property ?_
  refine Eq.trans ?_ (toSheafify_sheafifyLift _ _ _).symm
  let L := (Functor.whiskeringLeft _ _ (ModuleCat.{0} k)).obj (Opens.map (TopCat.ofHom G)).op
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map _)
    (toSheafify_sheafifyLift _ _ _)).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (oddFunctionPresheafMap k hp hp' G m hm hm' ≫ ·) ((L.map_comp _ _).symm.trans
    ((congrArg L.map (toSheafify_sheafifyLift _ _ _)).trans (L.map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Functor.whiskerLeft
    (Opens.map (TopCat.ofHom (G.comp G'))).op (toSheafify _ (oddFunctionPresheaf k hp'')))
      (oddFunctionPresheafMap_comp k hp hp' hp'' G m hm hm' G' m' hn hn' hr hr'))

end FurtherTheory.LagrangianFloer

end
