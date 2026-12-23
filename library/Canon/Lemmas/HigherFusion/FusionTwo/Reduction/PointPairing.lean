/-
The pairing of the 1-morphisms out of the unit of a monoidal bicategory.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConjugationAction
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap

/-!
# The pairing of 1-morphisms out of the unit

For 1-morphisms `x : I ⟶ X` and `y : I ⟶ Y` out of the unit `I` their product read at `I` is
`I ⟶ I ⊗ I ⟶ X ⊗ Y`. An endomorphism of `I` before `x` or before `y` acts on it before the
product, by the units of the multiplication of `End I`.

## Main definitions and results

* `HigherFusion.Reduction.pointPair`: the pairing.
* `HigherFusion.Reduction.pairActFst`, `HigherFusion.Reduction.pairActSnd`: the two actions, with
  their laws.
* `HigherFusion.Reduction.pairAct_crossed`: the two orders differ by the braiding of `End I`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion.UnitBraiding
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  {X Y : M}

/-- The product of two 1-morphisms out of the unit, read at the unit. -/
abbrev pointPair (x : U.unit ⟶ X) (y : U.unit ⟶ Y) : U.unit ⟶ S.tensorObj X Y :=
  U.rInvApp U.unit ≫ S.tensorHom x y

/-- The product of two 2-morphisms, read at the unit. -/
abbrev pointPair₂ {x x' : U.unit ⟶ X} {y y' : U.unit ⟶ Y} (s : x ⟶ x') (t : y ⟶ y') :
    pointPair U x y ⟶ pointPair U x' y' :=
  U.rInvApp U.unit ◁ S.tensor.map₂ (s ×ₘ t)

@[reassoc]
theorem pointPair₂_comp {x x' x'' : U.unit ⟶ X} {y y' y'' : U.unit ⟶ Y} (s : x ⟶ x')
    (s' : x' ⟶ x'') (t : y ⟶ y') (t' : y' ⟶ y'') :
    pointPair₂ U s t ≫ pointPair₂ U s' t' = pointPair₂ U (s ≫ s') (t ≫ t') :=
  (Bicategory.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (U.rInvApp U.unit ◁ ·) (S.tensor.map₂_comp _ _).symm)

theorem pointPair₂_id (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    pointPair₂ U (𝟙 x) (𝟙 y) = 𝟙 (pointPair U x y) :=
  (congrArg (U.rInvApp U.unit ◁ ·) (S.tensor.map₂_id _)).trans (Bicategory.whiskerLeft_id _ _)

/-- An endomorphism before the first factor. -/
def pairActFst (c : EndMonoidal U.unit) (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    pointPair U (c ≫ x) y ≅ c ≫ pointPair U x y :=
  (shiftAct S.tensor (unitEquivalence U) (mulLeftIso U c) (x ×ₘ y) ≪≫
    whiskerLeftIso _ (S.tensor.map₂Iso (Iso.prod (Iso.refl (c ≫ x)) (λ_ y)))).symm

/-- An endomorphism before the second factor. -/
def pairActSnd (θ : U.lApp U.unit ≅ U.rApp U.unit) (c : EndMonoidal U.unit) (x : U.unit ⟶ X)
    (y : U.unit ⟶ Y) : pointPair U x (c ≫ y) ≅ c ≫ pointPair U x y :=
  (shiftAct S.tensor (unitEquivalence U) (mulRightIso U θ c) (x ×ₘ y) ≪≫
    whiskerLeftIso _ (S.tensor.map₂Iso (Iso.prod (λ_ x) (Iso.refl (c ≫ y))))).symm

theorem pairActFst_naturality {c c' : EndMonoidal U.unit} (g : c ⟶ c') {x x' : U.unit ⟶ X}
    {y y' : U.unit ⟶ Y} (s : x ⟶ x') (t : y ⟶ y') :
    U.rInvApp U.unit ◁ S.tensor.map₂ ((g ▷ x ≫ c' ◁ s) ×ₘ t) ≫ (pairActFst U c' x' y').hom =
      (pairActFst U c x y).hom ≫ g ▷ pointPair U x y ≫
        c' ◁ U.rInvApp U.unit ◁ S.tensor.map₂ (s ×ₘ t) := by
  rw [← Iso.inv_comp_eq]
  refine (cancel_mono (pairActFst U c' x' y').inv).1 ?_
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := shiftAct_naturality S.tensor (unitEquivalence U) (mulLeftIso U c) (mulLeftIso U c')
    (η := g) (η' := g ×ₘ 𝟙 (𝟙 U.unit)) (mulLeftIso_naturality U g)
    (x := x ×ₘ y) (x' := x' ×ₘ y') (s ×ₘ t)
  simp only [Category.assoc] at h
  simp only [pairActFst, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom]
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))).symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (U.rInvApp U.unit ◁ ·) ?_).trans (Bicategory.whiskerLeft_comp _ _ _))
  change S.tensor.map₂ _ ≫ S.tensor.map₂ _ = S.tensor.map₂ _ ≫ S.tensor.map₂ _
  rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
  refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_)
  · change 𝟙 (c ≫ x) ≫ g ▷ x ≫ c' ◁ s = (g ▷ x ≫ c' ◁ s) ≫ 𝟙 (c' ≫ x')
    simp
  · change (λ_ y).hom ≫ t = (𝟙 (𝟙 U.unit) ▷ y ≫ 𝟙 U.unit ◁ t) ≫ (λ_ y').hom
    simp

theorem pairActSnd_naturality (θ : U.lApp U.unit ≅ U.rApp U.unit)
    {c c' : EndMonoidal U.unit} (g : c ⟶ c') {x x' : U.unit ⟶ X}
    {y y' : U.unit ⟶ Y} (s : x ⟶ x') (t : y ⟶ y') :
    U.rInvApp U.unit ◁ S.tensor.map₂ (s ×ₘ (g ▷ y ≫ c' ◁ t)) ≫ (pairActSnd U θ c' x' y').hom =
      (pairActSnd U θ c x y).hom ≫ g ▷ pointPair U x y ≫
        c' ◁ U.rInvApp U.unit ◁ S.tensor.map₂ (s ×ₘ t) := by
  rw [← Iso.inv_comp_eq]
  refine (cancel_mono (pairActSnd U θ c' x' y').inv).1 ?_
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := shiftAct_naturality S.tensor (unitEquivalence U) (mulRightIso U θ c)
    (mulRightIso U θ c')
    (η := g) (η' := 𝟙 (𝟙 U.unit) ×ₘ g) (mulRightIso_naturality U θ g)
    (x := x ×ₘ y) (x' := x' ×ₘ y') (s ×ₘ t)
  simp only [Category.assoc] at h
  simp only [pairActSnd, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom]
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
    ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))).symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (U.rInvApp U.unit ◁ ·) ?_).trans (Bicategory.whiskerLeft_comp _ _ _))
  change S.tensor.map₂ _ ≫ S.tensor.map₂ _ = S.tensor.map₂ _ ≫ S.tensor.map₂ _
  rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
  refine congrArg S.tensor.map₂ (Prod.ext ?_ ?_)
  · change (λ_ x).hom ≫ s = (𝟙 (𝟙 U.unit) ▷ x ≫ 𝟙 U.unit ◁ s) ≫ (λ_ x').hom
    simp
  · change 𝟙 (c ≫ y) ≫ g ▷ y ≫ c' ◁ t = (g ▷ y ≫ c' ◁ t) ≫ 𝟙 (c' ≫ y')
    simp

/-- The first unit of the multiplication is a section compatible with composition. -/
theorem mulLeftIso_section (c d : EndMonoidal U.unit) :
    (((unitEquivalence U).endFunctorCompIso (S.tensorHom c (𝟙 U.unit))
          (S.tensorHom d (𝟙 U.unit))).hom ≫
        (unitEquivalence U).hom ◁ (S.tensor.mapComp (c ×ₘ 𝟙 U.unit) (d ×ₘ 𝟙 U.unit)).inv ▷
          (unitEquivalence U).inv) ≫
      (unitEquivalence U).hom ◁ S.tensor.map₂ (𝟙 (c ≫ d) ×ₘ (λ_ (𝟙 U.unit)).hom) ▷
          (unitEquivalence U).inv ≫
        (mulLeftIso U (c ≫ d)).hom =
    (mulLeftIso U c).hom ▷ ((unitEquivalence U).hom ≫ S.tensorHom d (𝟙 U.unit) ≫
          (unitEquivalence U).inv) ≫
      c ◁ (mulLeftIso U d).hom := by
  refine Eq.trans ?_ ((mulLeftIso_comp U c d).trans (MonoidalCategory.tensorHom_def _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Eq.trans ?_
    (mul_μ U (c, MonoidalCategoryStruct.tensorUnit _) (d, MonoidalCategoryStruct.tensorUnit _)
      (𝟙 (c ≫ d) ×ₘ (λ_ (𝟙 U.unit)).hom)).symm))
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact Category.assoc _ _ _

/-- The action before the first factor is associative. -/
theorem pairActFst_comp (c d : EndMonoidal U.unit) (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (α_ c d (pointPair U x y)).hom ≫ c ◁ (pairActFst U d x y).inv ≫
        (pairActFst U c (d ≫ x) y).inv ≫ U.rInvApp U.unit ◁ S.tensor.map₂ ((α_ c d x).inv ×ₘ 𝟙 y) =
      (pairActFst U (c ≫ d) x y).inv := by
  simp only [pairActFst, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom]
  have h := shiftAct_comp S.tensor (unitEquivalence U) (mulLeftIso U c) (mulLeftIso U d)
    (mulLeftIso U (c ≫ d)) (μ := 𝟙 (c ≫ d) ×ₘ (λ_ (𝟙 U.unit)).hom)
    (mulLeftIso_section U c d) (x ×ₘ y)
  have hw := shiftAct_whiskerLeft S.tensor (unitEquivalence U) (mulLeftIso U c)
    (x := (d ×ₘ 𝟙 U.unit) ≫ (x ×ₘ y)) (x' := (d ≫ x) ×ₘ y) (𝟙 (d ≫ x) ×ₘ (λ_ y).hom)
  refine Eq.trans ?_ (congrArg (fun z => z ≫ U.rInvApp U.unit ◁
    S.tensor.map₂ (𝟙 ((c ≫ d) ≫ x) ×ₘ (λ_ y).hom)) h)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm
  refine congrArg ((α_ c d (pointPair U x y)).hom ≫ ·) ?_
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  refine Eq.trans ?_ (Bicategory.whiskerLeft_comp _ _ _)
  refine Eq.trans (congrArg (fun z => _ ≫ z) (Bicategory.whiskerLeft_comp _ _ _).symm) ?_
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U.rInvApp U.unit ◁ ·) ?_)
  change S.tensor.map₂ _ ≫ S.tensor.map₂ _ ≫ S.tensor.map₂ _ = S.tensor.map₂ _ ≫ S.tensor.map₂ _
  refine Eq.trans ?_ (S.tensor.map₂_comp _ _)
  refine (congrArg (fun z => _ ≫ z) (S.tensor.map₂_comp _ _).symm).trans
    ((S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_)))
  · change c ◁ 𝟙 (d ≫ x) ≫ 𝟙 (c ≫ d ≫ x) ≫ (α_ c d x).inv =
      ((α_ c d x).inv ≫ 𝟙 (c ≫ d) ▷ x) ≫ 𝟙 ((c ≫ d) ≫ x)
    simp
  · change 𝟙 U.unit ◁ (λ_ y).hom ≫ (λ_ y).hom ≫ 𝟙 y =
      ((α_ (𝟙 U.unit) (𝟙 U.unit) y).inv ≫ (λ_ (𝟙 U.unit)).hom ▷ y) ≫ (λ_ y).hom
    simp

/-- The second unit of the multiplication is a section compatible with composition. -/
theorem mulRightIso_section (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit) :
    (((unitEquivalence U).endFunctorCompIso (S.tensorHom (𝟙 U.unit) c)
          (S.tensorHom (𝟙 U.unit) d)).hom ≫
        (unitEquivalence U).hom ◁ (S.tensor.mapComp (𝟙 U.unit ×ₘ c) (𝟙 U.unit ×ₘ d)).inv ▷
          (unitEquivalence U).inv) ≫
      (unitEquivalence U).hom ◁ S.tensor.map₂ ((λ_ (𝟙 U.unit)).hom ×ₘ 𝟙 (c ≫ d)) ▷
          (unitEquivalence U).inv ≫
        (mulRightIso U θ (c ≫ d)).hom =
    (mulRightIso U θ c).hom ▷ ((unitEquivalence U).hom ≫ S.tensorHom (𝟙 U.unit) d ≫
          (unitEquivalence U).inv) ≫
      c ◁ (mulRightIso U θ d).hom := by
  refine Eq.trans ?_ ((mulRightIso_comp U θ c d).trans (MonoidalCategory.tensorHom_def _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Eq.trans ?_
    (mul_μ U (MonoidalCategoryStruct.tensorUnit _, c) (MonoidalCategoryStruct.tensorUnit _, d)
      ((λ_ (𝟙 U.unit)).hom ×ₘ 𝟙 (c ≫ d))).symm))
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact Category.assoc _ _ _

/-- The action before the second factor is associative. -/
theorem pairActSnd_comp (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit)
    (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (α_ c d (pointPair U x y)).hom ≫ c ◁ (pairActSnd U θ d x y).inv ≫
        (pairActSnd U θ c x (d ≫ y)).inv ≫
          U.rInvApp U.unit ◁ S.tensor.map₂ (𝟙 x ×ₘ (α_ c d y).inv) =
      (pairActSnd U θ (c ≫ d) x y).inv := by
  simp only [pairActSnd, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom]
  have h := shiftAct_comp S.tensor (unitEquivalence U) (mulRightIso U θ c) (mulRightIso U θ d)
    (mulRightIso U θ (c ≫ d)) (μ := (λ_ (𝟙 U.unit)).hom ×ₘ 𝟙 (c ≫ d))
    (mulRightIso_section U θ c d) (x ×ₘ y)
  have hw := shiftAct_whiskerLeft S.tensor (unitEquivalence U) (mulRightIso U θ c)
    (x := (𝟙 U.unit ×ₘ d) ≫ (x ×ₘ y)) (x' := x ×ₘ (d ≫ y)) ((λ_ x).hom ×ₘ 𝟙 (d ≫ y))
  refine Eq.trans ?_ (congrArg (fun z => z ≫ U.rInvApp U.unit ◁
    S.tensor.map₂ ((λ_ x).hom ×ₘ 𝟙 ((c ≫ d) ≫ y))) h)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm
  refine congrArg ((α_ c d (pointPair U x y)).hom ≫ ·) ?_
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  refine Eq.trans ?_ (Bicategory.whiskerLeft_comp _ _ _)
  refine Eq.trans (congrArg (fun z => _ ≫ z) (Bicategory.whiskerLeft_comp _ _ _).symm) ?_
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U.rInvApp U.unit ◁ ·) ?_)
  change S.tensor.map₂ _ ≫ S.tensor.map₂ _ ≫ S.tensor.map₂ _ = S.tensor.map₂ _ ≫ S.tensor.map₂ _
  refine Eq.trans ?_ (S.tensor.map₂_comp _ _)
  refine (congrArg (fun z => _ ≫ z) (S.tensor.map₂_comp _ _).symm).trans
    ((S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_)))
  · change 𝟙 U.unit ◁ (λ_ x).hom ≫ (λ_ x).hom ≫ 𝟙 x =
      ((α_ (𝟙 U.unit) (𝟙 U.unit) x).inv ≫ (λ_ (𝟙 U.unit)).hom ▷ x) ≫ (λ_ x).hom
    simp
  · change c ◁ 𝟙 (d ≫ y) ≫ 𝟙 (c ≫ d ≫ y) ≫ (α_ c d y).inv =
      ((α_ c d y).inv ≫ 𝟙 (c ≫ d) ▷ y) ≫ 𝟙 ((c ≫ d) ≫ y)
    simp

/-- The multiplication at `(c, d)` read as `c ≫ d`. -/
def leftFirstIso (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit) :
    (unitEquivalence U).hom ≫ S.tensorHom c d ≫ (unitEquivalence U).inv ≅ c ≫ d :=
  whiskerLeftIso (U.rInvApp U.unit) (U.endTensorLeftFirst θ c d).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (U.rCounitIso U.unit) (c ≫ d) ≪≫ λ_ (c ≫ d)

/-- The multiplication at `(c, d)` read as `d ≫ c`. -/
def rightFirstIso (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit) :
    (unitEquivalence U).hom ≫ S.tensorHom c d ≫ (unitEquivalence U).inv ≅ d ≫ c :=
  whiskerLeftIso (U.rInvApp U.unit) (U.endTensorRightFirst θ c d).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (U.rCounitIso U.unit) (d ≫ c) ≪≫ λ_ (d ≫ c)

/-- The two readings differ by the interchange. -/
theorem leftFirstIso_endSwap (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit) :
    (U.endSwap θ c d).hom = (leftFirstIso U θ c d).inv ≫ (rightFirstIso U θ c d).hom := by
  rw [endSwap_eq]
  change _ = ((((λ_ (c ≫ d)).inv ≫ (U.rCounitIso U.unit).inv ▷ (c ≫ d)) ≫ (α_ _ _ _).hom) ≫
      U.rInvApp U.unit ◁ (U.endTensorLeftFirst θ c d).hom) ≫ _
  exact congrArg (fun z => z ≫ _)
    ((congrArg (fun z => z ≫ _) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (fun z => _ ≫ z) (Category.assoc _ _ _)))).symm

theorem leftFirstIso_section (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit) :
    (((unitEquivalence U).endFunctorCompIso (S.tensorHom c (𝟙 U.unit))
          (S.tensorHom (𝟙 U.unit) d)).hom ≫
        (unitEquivalence U).hom ◁ (S.tensor.mapComp (c ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ d)).inv ▷
          (unitEquivalence U).inv) ≫
      (unitEquivalence U).hom ◁ S.tensor.map₂ ((ρ_ c).hom ×ₘ (λ_ d).hom) ▷
          (unitEquivalence U).inv ≫
        (leftFirstIso U θ c d).hom =
    (mulLeftIso U c).hom ▷ ((unitEquivalence U).hom ≫ S.tensorHom (𝟙 U.unit) d ≫
          (unitEquivalence U).inv) ≫
      c ◁ (mulRightIso U θ d).hom := by
  refine Eq.trans ?_ ((mul_endTensorLeftFirst U θ c d).trans (MonoidalCategory.tensorHom_def _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) (Eq.trans ?_
    (mul_μ U (c, MonoidalCategoryStruct.tensorUnit _) (MonoidalCategoryStruct.tensorUnit _, d)
      ((ρ_ c).hom ×ₘ (λ_ d).hom)).symm) ?_)
  · rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    exact Category.assoc _ _ _
  · rfl

theorem rightFirstIso_section (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit) :
    (((unitEquivalence U).endFunctorCompIso (S.tensorHom (𝟙 U.unit) d)
          (S.tensorHom c (𝟙 U.unit))).hom ≫
        (unitEquivalence U).hom ◁ (S.tensor.mapComp (𝟙 U.unit ×ₘ d) (c ×ₘ 𝟙 U.unit)).inv ▷
          (unitEquivalence U).inv) ≫
      (unitEquivalence U).hom ◁ S.tensor.map₂ ((λ_ c).hom ×ₘ (ρ_ d).hom) ▷
          (unitEquivalence U).inv ≫
        (rightFirstIso U θ c d).hom =
    (mulRightIso U θ d).hom ▷ ((unitEquivalence U).hom ≫ S.tensorHom c (𝟙 U.unit) ≫
          (unitEquivalence U).inv) ≫
      d ◁ (mulLeftIso U c).hom := by
  refine Eq.trans ?_ ((mul_endTensorRightFirst U θ c d).trans
    (MonoidalCategory.tensorHom_def _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) (Eq.trans ?_
    (mul_μ U (MonoidalCategoryStruct.tensorUnit _, d) (c, MonoidalCategoryStruct.tensorUnit _)
      ((λ_ c).hom ×ₘ (ρ_ d).hom)).symm) ?_)
  · rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    exact Category.assoc _ _ _
  · rfl

/-- The two actions in one order are the action of the pair. -/
theorem pairActFst_snd (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit)
    (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (α_ c d (pointPair U x y)).hom ≫ c ◁ (pairActSnd U θ d x y).inv ≫
        (pairActFst U c x (d ≫ y)).inv =
      (shiftAct S.tensor (unitEquivalence U) (leftFirstIso U θ c d) (x ×ₘ y)).hom := by
  simp only [pairActFst, pairActSnd, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom]
  refine Eq.trans ?_ (shiftAct_comp S.tensor (unitEquivalence U) (mulLeftIso U c)
    (mulRightIso U θ d) (leftFirstIso U θ c d) (μ := (ρ_ c).hom ×ₘ (λ_ d).hom)
    (leftFirstIso_section U θ c d) (x ×ₘ y))
  have hw := shiftAct_whiskerLeft S.tensor (unitEquivalence U) (mulLeftIso U c)
    (x := (𝟙 U.unit ×ₘ d) ≫ (x ×ₘ y)) (x' := x ×ₘ (d ≫ y)) ((λ_ x).hom ×ₘ 𝟙 (d ≫ y))
  refine congrArg ((α_ c d (pointPair U x y)).hom ≫ ·) ?_
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U.rInvApp U.unit ◁ ·) ?_)
  refine (S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
  · change c ◁ (λ_ x).hom ≫ 𝟙 (c ≫ x) = (α_ c (𝟙 U.unit) x).inv ≫ (ρ_ c).hom ▷ x
    simp
  · change 𝟙 U.unit ◁ 𝟙 (d ≫ y) ≫ (λ_ (d ≫ y)).hom = (α_ (𝟙 U.unit) d y).inv ≫ (λ_ d).hom ▷ y
    simp

/-- The two actions in the other order are the action of the pair. -/
theorem pairActSnd_fst (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit)
    (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (α_ d c (pointPair U x y)).hom ≫ d ◁ (pairActFst U c x y).inv ≫
        (pairActSnd U θ d (c ≫ x) y).inv =
      (shiftAct S.tensor (unitEquivalence U) (rightFirstIso U θ c d) (x ×ₘ y)).hom := by
  simp only [pairActFst, pairActSnd, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom]
  refine Eq.trans ?_ (shiftAct_comp S.tensor (unitEquivalence U) (mulRightIso U θ d)
    (mulLeftIso U c) (rightFirstIso U θ c d) (μ := (λ_ c).hom ×ₘ (ρ_ d).hom)
    (rightFirstIso_section U θ c d) (x ×ₘ y))
  have hw := shiftAct_whiskerLeft S.tensor (unitEquivalence U) (mulRightIso U θ d)
    (x := (c ×ₘ 𝟙 U.unit) ≫ (x ×ₘ y)) (x' := (c ≫ x) ×ₘ y) (𝟙 (c ≫ x) ×ₘ (λ_ y).hom)
  refine congrArg ((α_ d c (pointPair U x y)).hom ≫ ·) ?_
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U.rInvApp U.unit ◁ ·) ?_)
  refine (S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))
  · change 𝟙 U.unit ◁ 𝟙 (c ≫ x) ≫ (λ_ (c ≫ x)).hom = (α_ (𝟙 U.unit) c x).inv ≫ (λ_ c).hom ▷ x
    simp
  · change d ◁ (λ_ y).hom ≫ 𝟙 (d ≫ y) = (α_ d (𝟙 U.unit) y).inv ≫ (ρ_ d).hom ▷ y
    simp

/-- **The two orders of the actions differ by the interchange of `End I`.** -/
theorem pairAct_crossed (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit)
    (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (α_ c d (pointPair U x y)).hom ≫ c ◁ (pairActSnd U θ d x y).inv ≫
        (pairActFst U c x (d ≫ y)).inv =
      (U.endSwap θ c d).hom ▷ pointPair U x y ≫ (α_ d c (pointPair U x y)).hom ≫
        d ◁ (pairActFst U c x y).inv ≫ (pairActSnd U θ d (c ≫ x) y).inv := by
  refine (pairActFst_snd U θ c d x y).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (pairActSnd_fst U θ c d x y)).symm)
  simp only [shiftAct, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (Bicategory.comp_whiskerRight _ _ _)
  refine congrArg (· ▷ _) ?_
  rw [leftFirstIso_endSwap, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An invertible comparison `𝟙 ≫ p ⟶ p` compatible with composing the identity is the unitor. -/
theorem eq_leftUnitor {a : M} {p : U.unit ⟶ a} (u : 𝟙 U.unit ≫ p ⟶ p) [IsIso u]
    (h : 𝟙 U.unit ◁ u ≫ u = (α_ _ _ _).inv ≫ (λ_ (𝟙 U.unit)).hom ▷ p ≫ u) :
    u = (λ_ p).hom := by
  rw [← Category.assoc (α_ _ _ _).inv, cancel_mono] at h
  refine (Bicategory.whiskerLeft_iff u (λ_ p).hom).1 ?_
  rw [h]
  bicategory

/-- The action of the identity before the first factor is the unitor. -/
theorem pairActFst_one (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (pairActFst U (𝟙 U.unit) x y).inv ≫
        pointPair₂ U (λ_ x).hom (𝟙 y) =
      (λ_ (pointPair U x y)).hom := by
  have hW : IsIso (pointPair₂ U (λ_ x).hom (𝟙 y)) := ⟨pointPair₂ U (λ_ x).inv (𝟙 y),
    by rw [pointPair₂_comp, Iso.hom_inv_id, Category.id_comp, pointPair₂_id],
    by rw [pointPair₂_comp, Iso.inv_hom_id, Category.id_comp, pointPair₂_id]⟩
  refine eq_leftUnitor U _ ?_
  have hn : 𝟙 U.unit ◁ pointPair₂ U (λ_ x).hom (𝟙 y) ≫ (pairActFst U (𝟙 U.unit) x y).inv =
      (pairActFst U (𝟙 U.unit) (𝟙 U.unit ≫ x) y).inv ≫
        pointPair₂ U (𝟙 U.unit ◁ (λ_ x).hom) (𝟙 y) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    refine Eq.trans ?_ (((congrArg (_ ≫ ·)
      (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _))).trans
      (congrArg (_ ≫ ·) (Category.id_comp _))).symm.trans
      (pairActFst_naturality U (𝟙 (𝟙 U.unit)) (λ_ x).hom (𝟙 y)).symm) |>.trans ?_
    · rfl
    · simp [pointPair₂]
  have hg : (λ_ (𝟙 U.unit)).hom ▷ pointPair U x y ≫ (pairActFst U (𝟙 U.unit) x y).inv =
      (pairActFst U (𝟙 U.unit ≫ 𝟙 U.unit) x y).inv ≫
        pointPair₂ U ((λ_ (𝟙 U.unit)).hom ▷ x) (𝟙 y) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    refine Eq.trans ?_ ((pairActFst_naturality U (λ_ (𝟙 U.unit)).hom (𝟙 x) (𝟙 y)).symm) |>.trans ?_
    · exact congrArg (_ ≫ ·) (Category.comp_id _).symm |>.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        ((congrArg (𝟙 U.unit ◁ ·) (pointPair₂_id U x y)).trans
          (Bicategory.whiskerLeft_id _ _)).symm))
    · simp [pointPair₂]
  have hc := pairActFst_comp U (𝟙 U.unit) (𝟙 U.unit) x y
  rw [Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% hn, reassoc_of% hg,
    ← hc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [pointPair₂_comp, pointPair₂_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Eq.trans ?_
    (pointPair₂_comp U (α_ _ _ _).inv _ (𝟙 y) _).symm))
  congr 1
  · simp
  · simp

/-- The action of the identity before the second factor is the unitor. -/
theorem pairActSnd_one (θ : U.lApp U.unit ≅ U.rApp U.unit) (x : U.unit ⟶ X)
    (y : U.unit ⟶ Y) :
    (pairActSnd U θ (𝟙 U.unit) x y).inv ≫
        pointPair₂ U (𝟙 x) (λ_ y).hom =
      (λ_ (pointPair U x y)).hom := by
  have hW : IsIso (pointPair₂ U (𝟙 x) (λ_ y).hom) := ⟨pointPair₂ U (𝟙 x) (λ_ y).inv,
    by rw [pointPair₂_comp, Iso.hom_inv_id, Category.id_comp, pointPair₂_id],
    by rw [pointPair₂_comp, Iso.inv_hom_id, Category.id_comp, pointPair₂_id]⟩
  refine eq_leftUnitor U _ ?_
  have hn : 𝟙 U.unit ◁ pointPair₂ U (𝟙 x) (λ_ y).hom ≫ (pairActSnd U θ (𝟙 U.unit) x y).inv =
      (pairActSnd U θ (𝟙 U.unit) x (𝟙 U.unit ≫ y)).inv ≫
        pointPair₂ U (𝟙 x) (𝟙 U.unit ◁ (λ_ y).hom) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    refine Eq.trans ?_ (((congrArg (_ ≫ ·)
      (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _))).trans
      (congrArg (_ ≫ ·) (Category.id_comp _))).symm.trans
      (pairActSnd_naturality U θ (𝟙 (𝟙 U.unit)) (𝟙 x) (λ_ y).hom).symm) |>.trans ?_
    · rfl
    · simp [pointPair₂]
  have hg : (λ_ (𝟙 U.unit)).hom ▷ pointPair U x y ≫ (pairActSnd U θ (𝟙 U.unit) x y).inv =
      (pairActSnd U θ (𝟙 U.unit ≫ 𝟙 U.unit) x y).inv ≫
        pointPair₂ U (𝟙 x) ((λ_ (𝟙 U.unit)).hom ▷ y) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    refine Eq.trans ?_ ((pairActSnd_naturality U θ (λ_ (𝟙 U.unit)).hom (𝟙 x) (𝟙 y)).symm)
      |>.trans ?_
    · exact congrArg (_ ≫ ·) (Category.comp_id _).symm |>.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        ((congrArg (𝟙 U.unit ◁ ·) (pointPair₂_id U x y)).trans
          (Bicategory.whiskerLeft_id _ _)).symm))
    · simp [pointPair₂]
  have hc := pairActSnd_comp U θ (𝟙 U.unit) (𝟙 U.unit) x y
  rw [Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% hn, reassoc_of% hg,
    ← hc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [pointPair₂_comp, pointPair₂_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Eq.trans ?_
    (pointPair₂_comp U (𝟙 x) _ (α_ _ _ _).inv _).symm))
  congr 1
  · simp
  · simp

/-- Associativity of the action before the first factor, in the direction of the comparison. -/
theorem pairActFst_comp_hom (c d : EndMonoidal U.unit) (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (pairActFst U (c ≫ d) x y).hom ≫ (α_ c d (pointPair U x y)).hom =
      pointPair₂ U (α_ c d x).hom (𝟙 y) ≫
        (pairActFst U c (d ≫ x) y).hom ≫ c ◁ (pairActFst U d x y).hom := by
  rw [← Iso.eq_inv_comp, ← pairActFst_comp]
  simp only [Category.assoc]
  rw [pointPair₂_comp_assoc U (α_ c d x).inv, Iso.inv_hom_id, Category.id_comp, pointPair₂_id,
    Category.id_comp, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id]

/-- Associativity of the action before the second factor, in the direction of the comparison. -/
theorem pairActSnd_comp_hom (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit)
    (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (pairActSnd U θ (c ≫ d) x y).hom ≫ (α_ c d (pointPair U x y)).hom =
      pointPair₂ U (𝟙 x) (α_ c d y).hom ≫
        (pairActSnd U θ c x (d ≫ y)).hom ≫ c ◁ (pairActSnd U θ d x y).hom := by
  rw [← Iso.eq_inv_comp, ← pairActSnd_comp]
  simp only [Category.assoc]
  rw [pointPair₂_comp_assoc U (𝟙 x), Iso.inv_hom_id, Category.id_comp, pointPair₂_id,
    Category.id_comp, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id]

/-- The two orders, in the direction of the comparisons. -/
theorem pairAct_crossed_hom (θ : U.lApp U.unit ≅ U.rApp U.unit) (c d : EndMonoidal U.unit)
    (x : U.unit ⟶ X) (y : U.unit ⟶ Y) :
    (pairActSnd U θ d (c ≫ x) y).hom ≫ d ◁ (pairActFst U c x y).hom ≫
        (α_ d c (pointPair U x y)).inv ≫ (U.endSwap θ c d).inv ▷ pointPair U x y ≫
          (α_ c d (pointPair U x y)).hom =
      (pairActFst U c x (d ≫ y)).hom ≫ c ◁ (pairActSnd U θ d x y).hom := by
  have h := pairAct_crossed U θ c d x y
  rw [← cancel_epi (pairActFst U c x (d ≫ y)).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (c ◁ (pairActSnd U θ d x y).inv), ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, ← cancel_epi (α_ c d (pointPair U x y)).hom, Category.comp_id,
    reassoc_of% h]
  simp

end HigherFusion.Reduction

end
