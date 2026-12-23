import Canon.Lemmas.CategoryTheory.CentralMonad.Unbend
import Canon.Lemmas.TensorCat.Shimizu.CentrePairing
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation

/-!
# The conjugation coend of the unit object

A conjugation coend `T` of the unit object has a universal natural family `𝟙 ⊗ X ⟶ X ⊗ T`. The
evaluation of `X` bends it to a family `Xᘁ ⊗ X ⟶ T`, and this makes `T` a coend of `Xᘁ ⊗ X`.
Every such coend arises from exactly one conjugation coend of the unit object.

In a braided category `TensorCat.IsDualCoend.conjCoend` makes a conjugation coend of the unit object
from a coend of `L ⊗ ᘁL`. It is the coend of `Xᘁ ⊗ X` that the substitution `L = Xᘁ` gives.

## Main definitions

* `Published.Links.ConjCoendUnit.leg`: the family `Xᘁ ⊗ X ⟶ T`.
* `Published.Links.ConjCoendUnit.coendEquiv`: conjugation coends of the unit object are the same as
  coends of `Xᘁ ⊗ X`.

## Main results

* `Published.Links.ConjCoendUnit.coendEquiv_conjCoend`: the coend of
  `TensorCat.IsDualCoend.conjCoend`.
* `Published.Links.ConjCoendUnit.coendEquiv_conjCoend_toLeftCoendLeg`: every coend of `Xᘁ ⊗ X` is of
  this form.
-/

universe v u

namespace Published.Links.ConjCoendUnit

open CategoryTheory MonoidalCategory TensorCat CentralMonad

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The family `Xᘁ ⊗ X ⟶ T` of a conjugation coend `T` of the unit object: its universal family
`𝟙 ⊗ X ⟶ X ⊗ T`, bent by the evaluation of `X`. -/
def leg (K : ConjCoend (𝟙_ C)) (X : C) : (Xᘁ : C) ⊗ X ⟶ K.T :=
  (tensorLeftHomEquiv X X (Xᘁ : C) K.T).symm ((λ_ X).inv ≫ K.u X)

/-- The family on `Xᘁ ⊗ X` is the one on `Xᘁ ⊗ 𝟙 ⊗ X` without the unit object. -/
theorem leg_eq (K : ConjCoend (𝟙_ C)) (X : C) :
    leg K X = (Xᘁ : C) ◁ (λ_ X).inv ≫ unbend K X := by
  rw [leg, tensorLeftHomEquiv_symm_naturality]
  rfl

/-- Inserting the unit object into a dinatural family on `Xᘁ ⊗ X`. -/
theorem isDinatural_insert {W : C} {g : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ W}
    (hg : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ g X = (Yᘁ : C) ◁ f ≫ g Y) :
    IsDinatural (V := 𝟙_ C) fun X => (Xᘁ : C) ◁ (λ_ X).hom ≫ g X := fun A B f => by
  rw [← whisker_exchange_assoc, hg, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, leftUnitor_naturality]

/-- A conjugation coend of the unit object is a coend of `Xᘁ ⊗ X`. -/
theorem isRightDualCoend_leg (K : ConjCoend (𝟙_ C)) : IsRightDualCoend K.T (leg K) where
  dinatural X Y f := by
    rw [leg_eq, leg_eq, ← whisker_exchange_assoc, isDinatural_unbend K f,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      leftUnitor_inv_naturality]
  universal Z g hg := by
    obtain ⟨t, ht, hu⟩ := existsUnique_unbend_comp K _ (isDinatural_insert hg)
    refine ⟨t, fun X => ?_, fun t' ht' => hu t' fun X => ?_⟩
    · rw [leg_eq, Category.assoc, ht, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · rw [← ht', leg_eq, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The conjugation coend of the unit object that a coend of `Xᘁ ⊗ X` gives. -/
noncomputable def ofCoend {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : IsRightDualCoend F j) :
    ConjCoend (𝟙_ C) :=
  conjCoendOfUniversal (fun X => (Xᘁ : C) ◁ (λ_ X).hom ≫ j X) (isDinatural_insert h.dinatural)
    fun {W} g hg => by
      obtain ⟨t, ht, hu⟩ := h.universal (fun X => (Xᘁ : C) ◁ (λ_ X).inv ≫ g X) fun X Y f => by
        rw [← whisker_exchange_assoc, hg f, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, leftUnitor_inv_naturality]
      refine ⟨t, fun X => ?_, fun t' ht' => hu t' fun X => ?_⟩
      · rw [Category.assoc, ht, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      · rw [← ht', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The family on `Xᘁ ⊗ X` of the conjugation coend is the given one. -/
theorem leg_ofCoend {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : IsRightDualCoend F j) :
    leg (ofCoend h) = j := by
  have hj (X : C) : (Xᘁ : C) ◁ (λ_ X).inv ≫ (Xᘁ : C) ◁ (λ_ X).hom ≫ j X = j X := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact funext fun X => (leg_eq _ X).trans <|
    (congrArg _ ((tensorLeftHomEquiv _ X (Xᘁ : C) F).symm_apply_apply _)).trans (hj X)

/-- A conjugation coend of the unit object is determined by its family on `Xᘁ ⊗ X`. -/
theorem ofCoend_leg (K : ConjCoend (𝟙_ C)) : ofCoend (isRightDualCoend_leg K) = K := by
  have ext : ∀ {K K' : ConjCoend (𝟙_ C)}, K.T = K'.T → HEq K.u K'.u → K = K'
    | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, .rfl => rfl
  have hK (X : C) : (Xᘁ : C) ◁ (λ_ X).hom ≫ leg K X = unbend K X := by
    rw [leg_eq, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact ext rfl <| heq_of_eq <| funext fun X =>
    (congrArg (tensorLeftHomEquiv _ X (Xᘁ : C) K.T) (hK X)).trans (bend_unbend K X)

/-- The conjugation coends of the unit object are the coends of `Xᘁ ⊗ X`. -/
noncomputable def coendEquiv : ConjCoend (𝟙_ C) ≃
    {p : Σ F : C, ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F // IsRightDualCoend p.1 p.2} where
  toFun K := ⟨⟨K.T, leg K⟩, isRightDualCoend_leg K⟩
  invFun p := ofCoend p.2
  left_inv := ofCoend_leg
  right_inv p := Subtype.ext (Sigma.ext rfl (heq_of_eq (leg_ofCoend p.2)))

variable [LeftRigidCategory C] [BraidedCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The conjugation coend that a coend of `L ⊗ ᘁL` gives in a braided category has, on `Xᘁ ⊗ X`, the
family of the coend at `L = Xᘁ`. -/
theorem leg_conjCoend (h : IsDualCoend (𝟭 C) F i) : leg h.conjCoend = toRightCoendLeg i := by
  funext X
  set e := leftDualOfRightDualIso X with he
  have hu : (λ_ X).inv ≫ coendConjFamily i X =
      e.inv ≫ dualCoaction i (Xᘁ : C) ≫ e.hom ▷ F := by
    have hn := coendConjFamily_natural h.1 e.hom
    rw [coendConjFamily_leftDual h.1] at hn
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, leftUnitor_inv_naturality_assoc, hn,
      Category.assoc, Iso.inv_hom_id_assoc]
  have hi : (Xᘁ : C) ◁ dualCoaction i (Xᘁ : C) ≫ (α_ _ _ _).inv ≫
      ε_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) ▷ F ≫ (λ_ F).hom = i (Xᘁ : C) := by
    have key : dualCoaction i (Xᘁ : C) = tensorLeftHomEquiv _ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) F (i _) := by
      simp [dualCoaction, tensorLeftHomEquiv]
    rw [key]
    exact (tensorLeftHomEquiv _ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) F).symm_apply_apply _
  calc
    _ = (Xᘁ : C) ◁ ((λ_ X).inv ≫ coendConjFamily i X) ≫ (α_ _ _ _).inv ≫
          ε_ X (Xᘁ : C) ▷ F ≫ (λ_ F).hom := rfl
    _ = (Xᘁ : C) ◁ e.inv ≫ (Xᘁ : C) ◁ dualCoaction i (Xᘁ : C) ≫ (α_ _ _ _).inv ≫
          ((Xᘁ : C) ◁ e.hom ≫ ε_ X (Xᘁ : C)) ▷ F ≫ (λ_ F).hom := by
      rw [hu]; monoidal
    _ = toRightCoendLeg i X := by
      rw [he, whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation, hi, toRightCoendLeg]

/-- **The conjugation coend of the unit object is the coend of `Xᘁ ⊗ X`.** For a coend `F` of
`L ⊗ ᘁL` in a braided category, `TensorCat.IsDualCoend.conjCoend` is the conjugation coend of the
`TensorCat.IsRightDualCoend` on the same object `F` that the substitution `L = Xᘁ` gives. -/
theorem coendEquiv_conjCoend (h : IsDualCoend (𝟭 C) F i) :
    coendEquiv h.conjCoend = ⟨⟨F, toRightCoendLeg i⟩, isRightDualCoend_toRightCoendLeg h⟩ :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (leg_conjCoend h)))

/-- Every coend of `Xᘁ ⊗ X` in a braided category, a `TensorCat.IsRightDualCoend`, is the one of
`TensorCat.IsDualCoend.conjCoend` for the coend of `L ⊗ ᘁL` on the same object. -/
theorem coendEquiv_conjCoend_toLeftCoendLeg {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (h : IsRightDualCoend F j) :
    coendEquiv h.isDualCoend_toLeftCoendLeg.conjCoend = ⟨⟨F, j⟩, h⟩ :=
  Subtype.ext <| Sigma.ext rfl <| heq_of_eq <|
    (leg_conjCoend _).trans (toRightCoendLeg_toLeftCoendLeg h.dinatural)

end Published.Links.ConjCoendUnit
