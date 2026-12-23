/-
The centre of a finite tensor category and its actions on bimodule categories, read on the copies
in one universe.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.CentreMap
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Product
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.SmallFunctor

/-!
# Actions of the Drinfeld centre on the copy in one universe

* `FurtherTheory.smallLeftIso M`, `FurtherTheory.smallRightIso M`: the actions of the Drinfeld
  centres by bimodule endofunctors of `M` are those on the copy of `M`.
* `FurtherTheory.smallCentreMap α`: a functor between Drinfeld centres, read on the copies.
* `FurtherTheory.exists_monoidal_small_iff`: a functor between Drinfeld centres turns the right
  action on `M` into the left one exactly when it does so on the copies.
-/

noncomputable section

universe w v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

variable (C) in
/-- The centre of a tensor category, read on the copy. -/
abbrev smallCentre : DrinfeldCenter C.carrier ⥤ DrinfeldCenter (smallTensorCat C).carrier :=
  centreMap (smallUp C)

/-- The half-braiding on the copy. -/
theorem halfBraiding_smallCentre (z : Center C.carrier) (c : (smallTensorCat C).carrier) :
    DrinfeldCenter.halfBraiding ((smallCentre C).obj z) c = (smallUp C).mapIso (z.2.β c.1) :=
  Iso.ext ((halfBraiding_centreMap (smallUp C) z c.1).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- The bimodule endofunctors, read on the copy, as linear monoidal categories. -/
def smallOppositeEnd : M.oppositeEndCat ⥤ (smallBimodCat M).oppositeEndCat :=
  smallEnd M

instance : (smallOppositeEnd M).Monoidal :=
  inferInstanceAs (smallEnd M).Monoidal

instance : (smallOppositeEnd M).IsEquivalence :=
  inferInstanceAs (smallEnd M).IsEquivalence

/-- The left lineator of the action of a central object on the copy. -/
theorem smallFunctor_actCenterObj_δₗ (z : Center C.carrier) (c : (smallTensorCat C).carrier)
    (m : (smallBimodCat M).carrier) :
    δₗ ((smallBimodCat M).actCenterObj ((smallCentre C).obj z)).toFunctor c m =
      δₗ (smallFunctor (M.actCenterObj z)).toFunctor c m := by
  change (αₗ ((smallUp C).obj z.1) c m).inv ≫
    (DrinfeldCenter.halfBraiding ((smallCentre C).obj z) c).hom ⊵ₗ m ≫
      (αₗ c ((smallUp C).obj z.1) m).hom = _
  rw [halfBraiding_smallCentre z c]
  rfl

/-- The left action of the centre, read on the copy. -/
def smallLeftIso :
    (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) ⋙ smallOppositeEnd M ≅
      smallCentre C ⋙ (smallBimodCat M).leftCentreFunctor ⋙
        DrinfeldCenter.forget (smallBimodCat M).oppositeEndCat :=
  NatIso.ofComponents (fun z => FinBimodCat.isoMk₂ (F := smallFunctor (M.actCenterObj z))
      (G := (smallBimodCat M).actCenterObj ((smallCentre C).obj z))
      (fun m => Iso.refl ((smallFunctor (M.actCenterObj z)).toFunctor.obj m))
      (fun g => (Category.comp_id _).trans
        (Category.id_comp ((smallFunctor (M.actCenterObj z)).toFunctor.map g)).symm)
      (fun c m => (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_id c _)).trans
        ((Category.comp_id _).trans ((smallFunctor_actCenterObj_δₗ M z c m).symm.trans
          (Category.id_comp _).symm)))
      (fun m d => (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft d _)).trans
        ((Category.comp_id _).trans (Category.id_comp
          (δᵣ (smallFunctor (M.actCenterObj z)).toFunctor m d)).symm)))
    (fun {z z'} f => BimoduleFunctor.hom_ext (by
      ext m
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The comparison of the left actions is monoidal. -/
instance : NatTrans.IsMonoidal (smallLeftIso M).hom where
  unit := BimoduleFunctor.hom_ext (by
    ext m
    let u : m ⟶ 𝟙_ (smallTensorCat C).carrier ⊙ₗ m := (λₗ[(smallTensorCat C).carrier] m).inv
    change (𝟙 m ≫ 𝟙 m ≫ u) ≫ 𝟙 _ = (𝟙 m ≫ u) ≫ 𝟙 (𝟙_ (smallTensorCat C).carrier) ⊵ₗ m
    simp)
  tensor a b := BimoduleFunctor.hom_ext (by
    ext m
    let a' := (smallUp C).obj a.1
    let b' := (smallUp C).obj b.1
    let q : b' ⊙ₗ a' ⊙ₗ m ⟶ (a' ⊗ b') ⊙ₗ m :=
      (αₗ b' a' m).inv ≫ (DrinfeldCenter.halfBraiding ((smallCentre C).obj b) a').hom ⊵ₗ m
    have hq : q = (αₗ b' a' m).inv ≫
      ((smallUp C).map (b.2.β a.1).hom : b' ⊗ a' ⟶ a' ⊗ b') ⊵ₗ m :=
        congrArg (fun t => (αₗ b' a' m).inv ≫ t.hom ⊵ₗ m) (halfBraiding_smallCentre b a')
    refine Eq.trans (b := (𝟙 _ ≫ 𝟙 _ ≫ q) ≫ 𝟙 _) ?_ ?_
    · rw [hq]
      rfl
    · change _ = (b' ⊴ₗ 𝟙 (a' ⊙ₗ m) ≫ 𝟙 _) ≫ (𝟙 _ ≫ q) ≫ 𝟙 (a' ⊗ b') ⊵ₗ m
      simp)

/-- The right lineator of the right action of a central object on the copy. -/
theorem smallFunctor_actCenterRightObj_δᵣ (z : Center D.carrier) (m : (smallBimodCat M).carrier)
    (d : (smallTensorCat D).carrier) :
    δᵣ ((smallBimodCat M).actCenterRightObj ((smallCentre D).obj z)).toFunctor m d =
      δᵣ (smallFunctor (M.actCenterRightObj z)).toFunctor m d := by
  change (αᵣ m d ((smallUp D).obj z.1)).inv ≫
    m ⊴ᵣ (DrinfeldCenter.halfBraiding ((smallCentre D).obj z) d).inv ≫
      (αᵣ m ((smallUp D).obj z.1) d).hom = _
  rw [halfBraiding_smallCentre z d]
  rfl

/-- The right action of the centre, read on the copy. -/
def smallRightIso :
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) ⋙ smallOppositeEnd M ≅
      smallCentre D ⋙ (smallBimodCat M).rightCentreFunctor ⋙
        DrinfeldCenter.forget (smallBimodCat M).oppositeEndCat :=
  NatIso.ofComponents (fun z => FinBimodCat.isoMk₂ (F := smallFunctor (M.actCenterRightObj z))
      (G := (smallBimodCat M).actCenterRightObj ((smallCentre D).obj z))
      (fun m => Iso.refl ((smallFunctor (M.actCenterRightObj z)).toFunctor.obj m))
      (fun g => (Category.comp_id _).trans
        (Category.id_comp ((smallFunctor (M.actCenterRightObj z)).toFunctor.map g)).symm)
      (fun c m => (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_id c _)).trans
        ((Category.comp_id _).trans (Category.id_comp
          (δₗ (smallFunctor (M.actCenterRightObj z)).toFunctor c m)).symm))
      (fun m d => (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft d _)).trans
        ((Category.comp_id _).trans ((smallFunctor_actCenterRightObj_δᵣ M z m d).symm.trans
          (Category.id_comp _).symm))))
    (fun {z z'} f => BimoduleFunctor.hom_ext (by
      ext m
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The comparison of the right actions is monoidal. -/
instance : NatTrans.IsMonoidal (smallRightIso M).hom where
  unit := BimoduleFunctor.hom_ext (by
    ext m
    let u : m ⟶ m ⊙ᵣ 𝟙_ (smallTensorCat D).carrier := (ρᵣ m).inv
    change (𝟙 m ≫ 𝟙 m ≫ u) ≫ 𝟙 _ = (𝟙 m ≫ u) ≫ m ⊴ᵣ 𝟙 (𝟙_ (smallTensorCat D).carrier)
    simp)
  tensor a b := BimoduleFunctor.hom_ext (by
    ext m
    let a' := (smallUp D).obj a.1
    let b' := (smallUp D).obj b.1
    let q : (m ⊙ᵣ a') ⊙ᵣ b' ⟶ m ⊙ᵣ (a' ⊗ b') := (αᵣ m a' b').inv
    change (𝟙 _ ≫ 𝟙 _ ≫ q) ≫ 𝟙 _ = (𝟙 (m ⊙ᵣ a') ⊵ᵣ b' ≫ 𝟙 _) ≫ (𝟙 _ ≫ q) ≫ m ⊴ᵣ 𝟙 (a' ⊗ b')
    simp)

variable (C) in
/-- The centre of a tensor category and that of its copy. -/
def smallCentreEquiv : DrinfeldCenter C.carrier ≌ DrinfeldCenter (smallTensorCat C).carrier :=
  (smallCentre C).asEquivalence

instance : (smallCentreEquiv C).functor.Braided :=
  inferInstanceAs (smallCentre C).Braided

instance : (smallCentreEquiv C).inverse.Braided :=
  inverseBraided (smallCentreEquiv C)

instance : (smallCentreEquiv C).IsMonoidal :=
  isMonoidal_inverseMonoidal (smallCentreEquiv C)

/-- A functor between centres, read on the copies. -/
def smallCentreMap (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier) :
    DrinfeldCenter (smallTensorCat D).carrier ⥤ DrinfeldCenter (smallTensorCat C).carrier :=
  (smallCentreEquiv D).inverse ⋙ α ⋙ smallCentre C

variable (α : DrinfeldCenter D.carrier ⥤ DrinfeldCenter C.carrier)

instance [α.Monoidal] : (smallCentreMap α).Monoidal :=
  inferInstanceAs ((smallCentreEquiv D).inverse ⋙ α ⋙ smallCentre C).Monoidal

instance [α.Braided] : (smallCentreMap α).Braided :=
  inferInstanceAs ((smallCentreEquiv D).inverse ⋙ α ⋙ smallCentre C).Braided

instance [α.IsEquivalence] : (smallCentreMap α).IsEquivalence :=
  inferInstanceAs ((smallCentreEquiv D).inverse ⋙ α ⋙ smallCentre C).IsEquivalence

/-- The functor read on the copies, after the passage to the copies. -/
def smallCentreMapIso : smallCentre D ⋙ smallCentreMap α ≅ α ⋙ smallCentre C :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (smallCentreEquiv D).unitIso.symm (α ⋙ smallCentre C) ≪≫
      (α ⋙ smallCentre C).leftUnitor

instance [α.Monoidal] : NatTrans.IsMonoidal (smallCentreMapIso α).hom := by
  have : NatTrans.IsMonoidal (smallCentreEquiv D).unitIso.hom :=
    (inferInstance : NatTrans.IsMonoidal (smallCentreEquiv D).unit)
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator (smallCentreEquiv D).functor (smallCentreEquiv D).inverse
        (α ⋙ smallCentre C)).inv ≫
      Functor.whiskerRight (smallCentreEquiv D).unitIso.inv (α ⋙ smallCentre C) ≫
        (α ⋙ smallCentre C).leftUnitor.hom))

/-- A functor between the centres turns the right action into the left one exactly when it does so
on the copies. -/
theorem exists_monoidal_small_iff [α.Monoidal] :
    (∃ φ : CentreAutoequivalence.Turning M α, NatTrans.IsMonoidal φ.hom) ↔
      ∃ φ : CentreAutoequivalence.Turning (smallBimodCat M) (smallCentreMap α),
        NatTrans.IsMonoidal φ.hom := by
  let L := M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let R := M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let L' := (smallBimodCat M).leftCentreFunctor ⋙
    DrinfeldCenter.forget (smallBimodCat M).oppositeEndCat
  let R' := (smallBimodCat M).rightCentreFunctor ⋙
    DrinfeldCenter.forget (smallBimodCat M).oppositeEndCat
  let U := smallOppositeEnd M
  let i : L ⋙ U ≅ smallCentre C ⋙ L' := smallLeftIso M
  have : NatTrans.IsMonoidal i.hom := inferInstanceAs (NatTrans.IsMonoidal (smallLeftIso M).hom)
  let j : R ⋙ U ≅ smallCentre D ⋙ R' := smallRightIso M
  have : NatTrans.IsMonoidal j.hom := inferInstanceAs (NatTrans.IsMonoidal (smallRightIso M).hom)
  let i' : (α ⋙ L) ⋙ U ≅ smallCentre D ⋙ (smallCentreMap α ⋙ L') :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft α i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (smallCentreMapIso α).symm L' ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal i'.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator α L U).hom ≫ Functor.whiskerLeft α i.hom ≫
      (Functor.associator α (smallCentre C) L').inv ≫
        Functor.whiskerRight (smallCentreMapIso α).inv L' ≫
          (Functor.associator (smallCentre D) (smallCentreMap α) L').hom))
  have h := exists_monoidal_iso_iff (smallCentre D) U i' j
  exact h

end FurtherTheory
