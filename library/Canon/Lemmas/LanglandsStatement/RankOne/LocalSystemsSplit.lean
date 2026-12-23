import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.InfinityCat.PathFibreProduct.UnitFibreSplit
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartExtension
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique

/-!
# Rigidification of local systems with values in a group stack

An operation `m` of a left fibration `W` on itself acts on the mapping object of `N` and `W`
pointwise, and evaluation at a section carries this action to `m`.  If the shear of `m` is an
equivalence, so is that of the action, as maps into a mapping object are determined by their
adjuncts.  With translation at a point `e` homotopic to the identity this splits the mapping object
as the product of `W` with the maps that are rigidified at the section.

For `W` a classifying stack of a commutative group this splits the stack of local systems as the
rigidified local systems times the classifying stack.

## Main results

* `InfinityCat.mappingFibration.exists_isEquivalenceOver_rigidified_prod`
* `InfinityCat.mappingFibration.exists_isEquivalenceOver_rigidified_prod_translation`: at each
  section of the rigidified maps the splitting is a translation.
* `LanglandsStatement.exists_isEquivalenceOver_rigidified_prod`
* `LanglandsStatement.exists_isEquivalenceOver_rigidified_prod_translation`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

open pathFibreProduct

variable {S : SSet.{u}} {N W : Over S}

/-- The product of a mapping object with its target. -/
abbrev pairObj (N W : Over S) : Over S :=
  Over.mk (pullback.snd (mappingFibration N W).hom W.hom ≫ W.hom)

/-- The family in a pair. -/
abbrev pairFamily (N W : Over S) : pairObj N W ⟶ mappingFibration N W :=
  Over.homMk (U := pairObj N W) (pullback.fst _ _) pullback.condition

/-- A value of a family together with the point of the target. -/
def pairValue (N W : Over S) :
    pullback (pairObj N W).hom N.hom ⟶ pullback W.hom W.hom :=
  pullback.lift (uncurry (pairFamily N W)).left
    (pullback.fst (pairObj N W).hom N.hom ≫ pullback.snd _ W.hom)
    ((Over.w (uncurry (pairFamily N W))).trans
      (pullback.condition.symm.trans (Category.assoc _ _ _).symm))

theorem pairValue_fst (N W : Over S) :
    pairValue N W ≫ pullback.fst W.hom W.hom = (uncurry (pairFamily N W)).left :=
  pullback.lift_fst _ _ _

theorem pairValue_snd (N W : Over S) : pairValue N W ≫ pullback.snd W.hom W.hom =
    pullback.fst (pairObj N W).hom N.hom ≫ pullback.snd _ W.hom :=
  pullback.lift_snd _ _ _

/-- An operation acts on mapping objects pointwise. -/
theorem exists_pointwise [SSet.Quasicategory S] (hW : SSet.leftFibrations W.hom)
    (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W) :
    ∃ a : pairObj N W ⟶ mappingFibration N W,
      (uncurry a).left = pairValue N W ≫ m.left := by
  have hP : SSet.leftFibrations (pairObj N W).hom := SSet.leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _
      (leftFibrations_hom hW)) hW
  obtain ⟨a, ha⟩ := exists_uncurry_eq (N := N) hP
    (Over.homMk (U := Over.mk (pullback.snd (pairObj N W).hom N.hom ≫ N.hom))
      (pairValue N W ≫ m.left) (by
        rw [Category.assoc, Over.w m]
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) (pairValue_snd N W))).trans
          ((Category.assoc _ _ _).trans pullback.condition)))
  exact ⟨a, congrArg CommaMorphism.left ha⟩

/-- Shears of pointwise operations compose as the shears of the operations do. -/
theorem areNaturallyEquivalentOver_shearMap_comp [SSet.Quasicategory S]
    (hW : SSet.leftFibrations W.hom) {m₁ m₂ : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W}
    (h : AreNaturallyEquivalentOver W.hom ((shearMap m₁).left ≫ m₂.left)
      (pullback.fst W.hom W.hom))
    {a₁ a₂ : pairObj N W ⟶ mappingFibration N W}
    (h₁ : (uncurry a₁).left = pairValue N W ≫ m₁.left)
    (h₂ : (uncurry a₂).left = pairValue N W ≫ m₂.left) :
    AreNaturallyEquivalentOver (overSource (mappingFibration N W) W).hom
      (shearMap a₁ ≫ shearMap a₂).left (𝟙 _) := by
  have hM : SSet.leftFibrations (mappingFibration N W).hom := leftFibrations_hom hW
  have hP : SSet.leftFibrations (pairObj N W).hom := SSet.leftHornInclusions.{u}.rlp.comp_mem _ _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hM) hW
  let t : pairObj N W ⟶ pairObj N W := Over.homMk (U := pairObj N W) (shearMap a₁).left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) (shearMap_left_snd a₁)))
  have hta : (t ≫ pairFamily N W) = a₁ := Over.OverMorphism.ext (shearMap_left_fst a₁)
  -- the shear on values
  have hv : pairsMap t.left (Over.w t) N.hom ≫ pairValue N W =
      pairValue N W ≫ (shearMap m₁).left := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairValue_fst N W)).trans ?_)
      rw [← uncurry_comp_left t (pairFamily N W), hta, h₁]
      exact ((congrArg (_ ≫ ·) (shearMap_left_fst m₁).symm).trans (Category.assoc _ _ _).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairValue_snd N W)).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) (shearMap_left_snd a₁)).trans
        (((congrArg (_ ≫ ·) (shearMap_left_snd m₁)).trans (pairValue_snd N W)).symm.trans
          (Category.assoc _ _ _).symm)
  have key : AreNaturallyEquivalentOver (mappingFibration N W).hom (t ≫ a₂).left
      (pairFamily N W).left := by
    refine areNaturallyEquivalentOver_of_uncurry hP hW ?_
    have e : (uncurry (t ≫ a₂)).left = pairValue N W ≫ (shearMap m₁).left ≫ m₂.left :=
      (uncurry_comp_left t a₂).trans ((congrArg (_ ≫ ·) h₂).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ m₂.left) hv).trans (Category.assoc _ _ _))))
    rw [e, ← pairValue_fst N W]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h
  refine areNaturallyEquivalentOver_overSource hM hW
    ((Over.w (shearMap a₁ ≫ shearMap a₂)).trans (Category.id_comp _).symm) ?_
  rw [Category.id_comp]
  have e₂ : (shearMap a₁ ≫ shearMap a₂).left ≫ pullback.fst _ _ = (t ≫ a₂).left :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (shearMap_left_fst a₂))
  rw [e₂]
  exact key

/-- The product of a section with `W`. -/
abbrev sectionProd {K : Over S} (z : Over.mk (𝟙 S) ⟶ K) :
    W ⟶ Over.mk (pullback.snd K.hom W.hom ≫ W.hom) :=
  Over.homMk (U := W) (V := Over.mk (pullback.snd K.hom W.hom ≫ W.hom))
    (graphSection (toBase W ≫ z)).left ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.hom) (graphSection_left_snd _)).trans (Category.id_comp _)))

/-- **Rigidification splitting.** If the shear of an operation `m` on `W` is an equivalence and
translation at `e` is homotopic to the identity, the mapping object is the product of `W` with
the maps rigidified at the section, and evaluation at it is the projection. -/
theorem exists_isEquivalenceOver_rigidified_prod_translation [SSet.Quasicategory S]
    (hW : SSet.leftFibrations W.hom) (σ : Over.mk (𝟙 S) ⟶ N) (e : Over.mk (𝟙 S) ⟶ W)
    (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W)
    (hm : IsEquivalenceOver (pullback.snd W.hom W.hom ≫ W.hom)
      (pullback.snd W.hom W.hom ≫ W.hom) (shearMap m).left)
    (he : AreNaturallyEquivalentOver W.hom (translation m e).left (𝟙 W.left)) :
    ∃ Φ : Over.mk (pullback.snd (pathFibreProduct (evalSection σ W) e).hom W.hom ≫ W.hom) ⟶
        mappingFibration N W,
      IsEquivalenceOver (pullback.snd (pathFibreProduct (evalSection σ W) e).hom W.hom ≫ W.hom)
          (mappingFibration N W).hom Φ.left ∧
        AreNaturallyEquivalentOver W.hom (Φ.left ≫ (evalSection σ W).left)
          (pullback.snd (pathFibreProduct (evalSection σ W) e).hom W.hom) ∧
        ∀ (z : Over.mk (𝟙 S) ⟶ pathFibreProduct (evalSection σ W) e) (σ' : Over.mk (𝟙 S) ⟶ N),
          AreNaturallyEquivalentOver W.hom (sectionProd z ≫ Φ ≫ evalSection σ' W).left
            (translation m (z ≫ fst (evalSection σ W) e ≫ evalSection σ' W)).left := by
  have : SSet.Quasicategory W.left := DerivedGeometry.quasicategory_of_leftFibrations hW
  have := hW.innerFibration
  have hM : SSet.leftFibrations (mappingFibration N W).hom := leftFibrations_hom hW
  have hWW : SSet.leftFibrations (overSource W W).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hW
  have hWW' : SSet.leftFibrations ((overSource W W).hom ≫ W.hom) :=
    SSet.leftHornInclusions.{u}.rlp.comp_mem _ _ hWW hW
  have hMW : SSet.leftFibrations (overSource (mappingFibration N W) W).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _ hM
  have hMW' : SSet.leftFibrations ((overSource (mappingFibration N W) W).hom ≫ W.hom) :=
    SSet.leftHornInclusions.{u}.rlp.comp_mem _ _ hMW hW
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := isEquivalenceOver_changeBase hW hWW hWW (shearMap m) hm
  -- the inverse operation
  let m' : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W :=
    Over.homMk (U := Over.mk (pullback.snd W.hom W.hom ≫ W.hom))
      (g ≫ pullback.fst W.hom W.hom)
      (((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)).trans (congrArg (· ≫ W.hom) hg))
  have hgm : (shearMap m').left = g :=
    pullback.hom_ext (shearMap_left_fst m') ((shearMap_left_snd m').trans hg.symm)
  have hq := SSet.leftFibrations.isCoCartesianFibration hW
  have h₁ : AreNaturallyEquivalentOver W.hom ((shearMap m).left ≫ m'.left)
      (pullback.fst W.hom W.hom) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
      (pullback.fst W.hom W.hom) pullback.condition (hg₁.compBase (w := W.hom) hWW')
    rw [Category.id_comp, Category.assoc] at h
    exact CatTransfer.areNaturallyEquivalentOver_symm hq h
  have h₂ : AreNaturallyEquivalentOver W.hom ((shearMap m').left ≫ m.left)
      (pullback.fst W.hom W.hom) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom)
      (pullback.fst W.hom W.hom) pullback.condition (hg₂.compBase (w := W.hom) hWW')
    rw [Category.id_comp, Category.assoc, shearMap_left_fst m, ← hgm] at h
    exact h
  obtain ⟨a, ha⟩ := exists_pointwise (N := N) hW m
  obtain ⟨a', ha'⟩ := exists_pointwise (N := N) hW m'
  have hshear : IsEquivalenceOver ((overSource (mappingFibration N W) W).hom ≫ W.hom)
      ((overSource (mappingFibration N W) W).hom ≫ W.hom) (shearMap a).left :=
    IsEquivalenceOver.compBase hMW' hMW'
      ⟨Over.w (shearMap a), (shearMap a').left, Over.w (shearMap a'),
        CatTransfer.areNaturallyEquivalentOver_symm
          (SSet.leftFibrations.isCoCartesianFibration hMW)
          (areNaturallyEquivalentOver_shearMap_comp hW h₁ ha ha'),
        areNaturallyEquivalentOver_shearMap_comp hW h₂ ha' ha⟩
  -- evaluation carries the pointwise operation to the operation
  have hev : a.left ≫ (evalSection σ W).left =
      (overSourceMap (evalSection σ W) W).left ≫ m.left := by
    refine (comp_evalSection_left σ a).trans ((congrArg (_ ≫ ·) ha).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.left) ?_)))
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pairValue_fst, overSourceMap_left_fst]
      exact (comp_evalSection_left σ (pairFamily N W)).symm
    · rw [Category.assoc, pairValue_snd, overSourceMap_left_snd]
      exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)
  obtain ⟨Φ, hΦ, hp, hΦa⟩ := exists_isEquivalenceOver_unitFibre_prod_action
    (evalSection σ W) e a m hM hW hshear hm
    (hev.symm ▸ CatTransfer.areNaturallyEquivalentOver_rfl _) he
  refine ⟨Φ, hΦ, hp, fun z σ' => ?_⟩
  have := hM.innerFibration
  let ι := fst (evalSection σ W) e
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := W.hom) (evalSection σ' W).left
    (Over.w _) (CatTransfer.areNaturallyEquivalentOver_comp_left (sectionProd z).left hΦa)
  -- the action at a section is translation by the value of the section
  let f : W ⟶ pairObj N W := Over.homMk (U := W) (V := pairObj N W)
    ((sectionProd z).left ≫ (overSourceMap ι W).left) (by
      refine Eq.trans ?_ (Over.w (sectionProd z))
      rw [Category.assoc]
      refine congrArg ((sectionProd z).left ≫ ·) ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) (overSourceMap_left_snd _ _)))
  have hf₁ : f ≫ pairFamily N W = toBase W ≫ z ≫ ι := by
    refine Over.OverMorphism.ext ((Category.assoc _ _ _).trans ?_)
    refine (congrArg ((sectionProd z).left ≫ ·) (overSourceMap_left_fst _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι.left)
      (graphSection_left_fst _)).trans ?_)
    exact Category.assoc _ _ _
  have hf₂ : f.left ≫ pullback.snd (mappingFibration N W).hom W.hom = 𝟙 W.left := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (overSourceMap_left_snd _ _)).trans ?_)
    exact graphSection_left_snd _
  have key : (f ≫ a ≫ evalSection σ' W).left =
      (translation m (z ≫ ι ≫ evalSection σ' W)).left := by
    rw [← Category.assoc f a, comp_evalSection_left, uncurry_comp_left, ha,
      ← Category.assoc, ← Category.assoc]
    change _ = (graphSection _).left ≫ m.left
    refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
    · rw [graphSection_left_fst, show toBase W ≫ z ≫ ι ≫ evalSection σ' W =
          (toBase W ≫ z ≫ ι) ≫ evalSection σ' W by simp only [Category.assoc], ← hf₁]
      simp only [Category.assoc, pairValue_fst]
      rw [← uncurry_comp_left f (pairFamily N W)]
      exact ((congrArg CommaMorphism.left (Category.assoc f (pairFamily N W)
        (evalSection σ' W))).symm.trans (comp_evalSection_left σ' (f ≫ pairFamily N W))).symm
    · rw [graphSection_left_snd]
      simp only [Category.assoc, pairValue_snd]
      rw [pullback.lift_fst_assoc]
      refine (congrArg (fun x => _ ≫ x) ((Category.assoc _ _ _).trans
        (congrArg (fun x => _ ≫ x) hf₂))).trans ?_
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (pullback.lift_fst _ _ _)
  rw [← key]
  simp only [Over.comp_left, Category.assoc] at h ⊢
  exact h

/-- **Rigidification splitting.** If the shear of an operation `m` on `W` is an equivalence and
translation at `e` is homotopic to the identity, the mapping object is the product of `W` with
the maps rigidified at the section, and evaluation at it is the projection. -/
theorem exists_isEquivalenceOver_rigidified_prod [SSet.Quasicategory S]
    (hW : SSet.leftFibrations W.hom) (σ : Over.mk (𝟙 S) ⟶ N) (e : Over.mk (𝟙 S) ⟶ W)
    (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W)
    (hm : IsEquivalenceOver (pullback.snd W.hom W.hom ≫ W.hom)
      (pullback.snd W.hom W.hom ≫ W.hom) (shearMap m).left)
    (he : AreNaturallyEquivalentOver W.hom (translation m e).left (𝟙 W.left)) :
    ∃ Φ : Over.mk (pullback.snd (pathFibreProduct (evalSection σ W) e).hom W.hom ≫ W.hom) ⟶
        mappingFibration N W,
      IsEquivalenceOver (pullback.snd (pathFibreProduct (evalSection σ W) e).hom W.hom ≫ W.hom)
          (mappingFibration N W).hom Φ.left ∧
        AreNaturallyEquivalentOver W.hom (Φ.left ≫ (evalSection σ W).left)
          (pullback.snd (pathFibreProduct (evalSection σ W) e).hom W.hom) :=
  let ⟨Φ, hΦ, hp, _⟩ := exists_isEquivalenceOver_rigidified_prod_translation hW σ e m hm he
  ⟨Φ, hΦ, hp⟩

end InfinityCat.mappingFibration

namespace LanglandsStatement

open DerivedGeometry InfinityCat InfinityCat.pathFibreProduct

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} (Z : Prestack k)

/-- **Rigidification of local systems.** Local systems with values in a stack with an operation
whose shear is an equivalence and a neutral point are the local systems rigidified at a rational
point times the stack. -/
theorem exists_isEquivalenceOver_rigidified_prod
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
    (m : Over.mk (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) ⟶ Z.obj)
    (hm : IsEquivalenceOver (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom)
      (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) (shearMap m).left)
    (he : AreNaturallyEquivalentOver Z.obj.hom (translation m e).left (𝟙 Z.obj.left)) :
    ∃ Φ : Over.mk (pullback.snd
          (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
          Z.obj.hom ≫ Z.obj.hom) ⟶ (localSystems X Z).obj,
      IsEquivalenceOver (pullback.snd
          (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
          Z.obj.hom ≫ Z.obj.hom) (localSystems X Z).obj.hom Φ.left ∧
        AreNaturallyEquivalentOver Z.obj.hom
          (Φ.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
          (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom) := by
  have := animatedAlgebras.quasicategory k
  exact mappingFibration.exists_isEquivalenceOver_rigidified_prod Z.property (pointSection p) e m
    hm he

/-- **Rigidified local systems act by translation.** In the splitting at a rational point the value
at any other section of a rigidified local system is translation by its value there. -/
theorem exists_isEquivalenceOver_rigidified_prod_translation
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)
    (m : Over.mk (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) ⟶ Z.obj)
    (hm : IsEquivalenceOver (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom)
      (pullback.snd Z.obj.hom Z.obj.hom ≫ Z.obj.hom) (shearMap m).left)
    (he : AreNaturallyEquivalentOver Z.obj.hom (translation m e).left (𝟙 Z.obj.left)) :
    ∃ Φ : Over.mk (pullback.snd
          (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
          Z.obj.hom ≫ Z.obj.hom) ⟶ (localSystems X Z).obj,
      IsEquivalenceOver (pullback.snd
          (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
          Z.obj.hom ≫ Z.obj.hom) (localSystems X Z).obj.hom Φ.left ∧
        AreNaturallyEquivalentOver Z.obj.hom
          (Φ.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
          (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom) ∧
        ∀ (z : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
            pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
          (σ' : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj),
          AreNaturallyEquivalentOver Z.obj.hom
            (mappingFibration.sectionProd z ≫ Φ ≫ mappingFibration.evalSection σ' Z.obj).left
            (translation m (z ≫ pathFibreProduct.fst
              (mappingFibration.evalSection (pointSection p) Z.obj) e ≫
              mappingFibration.evalSection σ' Z.obj)).left := by
  have := animatedAlgebras.quasicategory k
  exact mappingFibration.exists_isEquivalenceOver_rigidified_prod_translation
    Z.property (pointSection p) e m
    hm he

end LanglandsStatement
