/-
Isomorphisms from the inverse images of a complex of sheaves.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PullbackCoherence

/-!
# Isomorphisms from the inverse images of a complex of sheaves

Isomorphisms, in the derived category, from the inverse images of a complex `K` along several maps
may be compatible with maps between their sources.

## Main results

* `FurtherTheory.LagrangianFloer.InverseImageIso.exists_isCompatible`
* `FurtherTheory.LagrangianFloer.InverseImageIso.IsCompatible.comp_iff`: compatibility along a
  composite.
-/

open CategoryTheory Limits TopologicalSpace Topology Set

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section InverseImage

variable {k : Type} [Ring k] {X S S' : TopCat.{0}} {x : S ⟶ X} {x' : S' ⟶ X}
  {K K' : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
  {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
  {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ}

namespace InverseImageIso

/-- Compatibility of isomorphisms from inverse images, with the inverse image functor on morphisms
of the derived category. -/
theorem isCompatible_iff_derivedMap {θ : InverseImageIso k x K V} {θ' : InverseImageIso k x' K V'}
    {c : S' ⟶ S} {hc : c ≫ x = x'} {p : inverseImage k c V ⟶ V'} :
    θ.IsCompatible θ' c hc p ↔
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (sheafPullbackComp k c x ≪≫
        eqToIso (by rw [hc])).hom (ComplexShape.up ℤ)).app K) ≫ Iso.hom θ' =
      derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) θ.hom ≫ DerivedCategory.Q.map p := by
  simp only [derivedMap, Category.assoc]
  exact Iff.rfl

/-- The isomorphism from the inverse image of an isomorphic complex. -/
def of (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj K') (θ : InverseImageIso k x K V) :
    InverseImageIso k x K' V :=
  (derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) x) e).symm ≪≫ θ

/-- The isomorphisms from the inverse images of an isomorphic complex are compatible. -/
theorem IsCompatible.of (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj K')
    {θ : InverseImageIso k x K V} {θ' : InverseImageIso k x' K V'} {c : S' ⟶ S}
    {hc : c ≫ x = x'} {p : inverseImage k c V ⟶ V'} (h : θ.IsCompatible θ' c hc p) :
    (θ.of e).IsCompatible (θ'.of e) c hc p := by
  have h₁ := derivedMap_natural (sheafPullbackComp k c x ≪≫ eqToIso (by rw [hc])).hom e.inv
  have h₂ := derivedMap_derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) x)
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) e.inv
  refine isCompatible_iff_derivedMap.2 (Eq.trans (Eq.trans (Category.assoc _ _ _).symm
    (congrArg (· ≫ Iso.hom θ') h₁)) ?_)
  refine Eq.trans (Category.assoc _ _ _) (Eq.trans
    (congrArg (fun a => derivedMap _ e.inv ≫ a) (isCompatible_iff_derivedMap.1 h)) ?_)
  rw [← h₂]
  exact Eq.trans (Category.assoc _ _ _).symm (congrArg (· ≫ DerivedCategory.Q.map p)
    (derivedMap_comp (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) _ _).symm)

/-- On a homeomorphic space, complexes with isomorphic inverse images are isomorphic. -/
theorem nonempty_iso [IsIso x] (θ : InverseImageIso k x K V) (θ' : InverseImageIso k x K' V) :
    Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj K') :=
  ⟨(DerivedCategory.Q.mapIso (inverseImageInvIso x K)).symm ≪≫
    derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) (inv x)) (Iso.trans θ θ'.symm) ≪≫
    DerivedCategory.Q.mapIso (inverseImageInvIso x K')⟩

end InverseImageIso

end InverseImage

section Composite

/-- Maps of complexes which agree in the derived category agree there also after a shift. -/
theorem Q_map_shift_eq {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {K L : CochainComplex C ℤ} {x y : K ⟶ L}
    (h : DerivedCategory.Q.map x = DerivedCategory.Q.map y) (a : ℤ) :
    DerivedCategory.Q.map ((shiftFunctor _ a).map x) =
      DerivedCategory.Q.map ((shiftFunctor _ a).map y) := by
  have hc (z : K ⟶ L) := (DerivedCategory.Q.commShiftIso a).hom.naturality z
  refine (cancel_mono ((DerivedCategory.Q.commShiftIso a).hom.app L)).1 ?_
  exact (hc x).trans ((congrArg (fun z => _ ≫ (shiftFunctor _ a).map z) h).trans (hc y).symm)

variable {k : Type} [Ring k] {X S S' S'' : TopCat.{0}} {x : S ⟶ X} {x' : S' ⟶ X} {x'' : S'' ⟶ X}
  {K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
  {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
  {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ}
  {V'' : CochainComplex (S''.Sheaf (ModuleCat.{0} k)) ℤ}

/-- A quasi-isomorphism from an inverse image remains one after a shift. -/
theorem quasiIso_inverseImageShift {c : S' ⟶ S} (p : inverseImage k c V ⟶ V') [QuasiIso p] (a : ℤ) :
    QuasiIso (inverseImageShift p a) :=
  have h : QuasiIso ((shiftFunctor _ a).map p) := inferInstance
  (quasiIso_iff_comp_left (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c).mapHomologicalComplex
    (ComplexShape.up ℤ)).commShiftIso a |>.hom.app V) ((shiftFunctor _ a).map p)).2 h

/-- Composites of maps from inverse images, after a shift. -/
theorem Q_map_inverseImageShift_comp {c : S' ⟶ S} {p : inverseImage k c V ⟶ V'} {c' : S'' ⟶ S'}
    {p' : inverseImage k c' V' ⟶ V''} {r : inverseImage k (c' ≫ c) V ⟶ V''}
    (e : DerivedCategory.Q.map (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c').mapHomologicalComplex
        (ComplexShape.up ℤ)).map p) ≫ DerivedCategory.Q.map p' =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (sheafPullbackComp k c' c).hom
        (ComplexShape.up ℤ)).app V) ≫ DerivedCategory.Q.map r) (a : ℤ) :
    DerivedCategory.Q.map (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c').mapHomologicalComplex
        (ComplexShape.up ℤ)).map (inverseImageShift p a)) ≫
        DerivedCategory.Q.map (inverseImageShift p' a) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (sheafPullbackComp k c' c).hom
        (ComplexShape.up ℤ)).app (V⟦a⟧)) ≫ DerivedCategory.Q.map (inverseImageShift r a) := by
  let L {Y Z : TopCat.{0}} (f : Y ⟶ Z) := TopCat.Sheaf.pullback (ModuleCat.{0} k) f
  let F := (L c ⋙ L c').mapHomologicalComplex (ComplexShape.up ℤ)
  have e' := Q_map_shift_eq ((DerivedCategory.Q.map_comp _ _).trans
    (e.trans (DerivedCategory.Q.map_comp _ _).symm)) a
  have h := congrArg (DerivedCategory.Q.map ((F.commShiftIso a).hom.app V) ≫ ·) e'
  refine Eq.trans ?_ (h.trans ?_)
  · refine (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map ?_).trans (DerivedCategory.Q.map_comp _ _))
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    exact (congrArg₂ (· ≫ ·) (congrArg (L c').map (Category.id_comp _)) (Category.id_comp _)).trans
      (Category.id_comp _).symm
  · refine (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map ?_).trans (DerivedCategory.Q.map_comp _ _))
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _)).symm

namespace InverseImageIso

/-- The inverse image of an isomorphism along a map and a quasi-isomorphism. -/
theorem exists_isCompatible (θ : InverseImageIso k x K V) (c : S' ⟶ S) (hc : c ≫ x = x')
    (p : inverseImage k c V ⟶ V') [IsIso (DerivedCategory.Q.map p)] :
    ∃ θ' : InverseImageIso k x' K V', θ.IsCompatible θ' c hc p := by
  let a := (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (sheafPullbackComp k c x ≪≫
    eqToIso (by rw [hc])) (ComplexShape.up ℤ)).app K))
  refine ⟨a.symm ≪≫ derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) θ ≪≫
    (asIso (DerivedCategory.Q.map p) : DerivedCategory.Q.obj (inverseImage k c V) ≅ _),
      isCompatible_iff_derivedMap.2 ?_⟩
  exact a.hom_inv_id_assoc _

/-- **Inverse images of isomorphisms along a composite.** -/
theorem IsCompatible.comp_iff {θ : InverseImageIso k x K V} {θ' : InverseImageIso k x' K V'}
    {θ'' : InverseImageIso k x'' K V''} {c : S' ⟶ S} {hc : c ≫ x = x'} {p : inverseImage k c V ⟶ V'}
    (h : θ.IsCompatible θ' c hc p) {c' : S'' ⟶ S'} {hc' : c' ≫ x' = x''}
    {p' : inverseImage k c' V' ⟶ V''} {hr : (c' ≫ c) ≫ x = x''}
    {r : inverseImage k (c' ≫ c) V ⟶ V''}
    (e : DerivedCategory.Q.map (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c').mapHomologicalComplex
        (ComplexShape.up ℤ)).map p) ≫ DerivedCategory.Q.map p' =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (sheafPullbackComp k c' c).hom
        (ComplexShape.up ℤ)).app V) ≫ DerivedCategory.Q.map r) :
    θ'.IsCompatible θ'' c' hc' p' ↔ θ.IsCompatible θ'' (c' ≫ c) hr r := by
  subst hc hc'
  have key {C : Type _} [Category C] {X₀ X₁ X₂ X₃ Y₁ Y₂ Z : C} (a : X₀ ≅ X₁) {b : X₁ ⟶ X₂}
      {t : X₂ ⟶ Z} {u : X₁ ⟶ X₃} {v : X₃ ⟶ Z} (a' : X₀ ≅ Y₁) {b' : Y₁ ⟶ X₂} {u' : Y₁ ⟶ Y₂}
      {v' : Y₂ ⟶ Z} (h₁ : a.hom ≫ b = a'.hom ≫ b') (h₂ : a.hom ≫ u ≫ v = a'.hom ≫ u' ≫ v') :
      b ≫ t = u ≫ v ↔ b' ≫ t = u' ≫ v' := by
    rw [← cancel_epi a.hom, ← cancel_epi a'.hom, reassoc_of% h₁, h₂]
  let L {Y Z : TopCat.{0}} (f : Y ⟶ Z) := TopCat.Sheaf.pullback (ModuleCat.{0} k) f
  let A := (NatIso.mapHomologicalComplex (sheafPullbackComp k c x) (ComplexShape.up ℤ)).app K
  let B := (NatIso.mapHomologicalComplex (sheafPullbackComp k c' c) (ComplexShape.up ℤ)).app
    (inverseImage k x K)
  have h₁ := isCompatible_iff_derivedMap.1 h
  rw [isCompatible_iff_derivedMap, isCompatible_iff_derivedMap]
  refine key (derivedIso (L c') (DerivedCategory.Q.mapIso A)) (DerivedCategory.Q.mapIso B) ?_ ?_
  · refine (congrArg (· ≫ _) (derivedMap_map (L c') A.hom)).trans ?_
    refine (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map ?_).trans (DerivedCategory.Q.map_comp _ _))
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((sheafPullbackComp_assoc k c' c x
      (K.X n)).trans (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
  · have h₂ : Iso.hom (DerivedCategory.Q.mapIso A) ≫ Iso.hom θ' = derivedMap (L c) θ.hom ≫
        DerivedCategory.Q.map p := by
      refine Eq.trans (congrArg (fun a => DerivedCategory.Q.map a ≫ Iso.hom θ') ?_) h₁
      exact HomologicalComplex.Hom.ext (funext fun n => (Category.comp_id _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((derivedMap_comp (L c') _ _).symm.trans ((congrArg (derivedMap (L c')) h₂).trans
        (derivedMap_comp (L c') _ _)))).trans ?_)
    refine (congrArg (· ≫ _) (congrArg₂ (· ≫ ·) (derivedMap_derivedMap (L c) (L c') θ.hom)
      (derivedMap_map (L c') p))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ DerivedCategory.Q.map r) ?_).trans
      (Category.assoc _ _ _))
    exact (derivedMap_natural (sheafPullbackComp k c' c).hom θ.hom).symm

end InverseImageIso

end Composite

end FurtherTheory.LagrangianFloer

end
