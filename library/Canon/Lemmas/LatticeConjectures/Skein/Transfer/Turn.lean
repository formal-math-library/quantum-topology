/-
A capped root turned to the other side of a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.OpenVertex
import Canon.Lemmas.LatticeConjectures.Skein.Model.CouponBend
import Canon.Lemmas.TensorCat.DualKink

/-!
# The root of a vertex turned to the last place

A morphism out of the unit whose first factor is capped against an object, which is then bent up
on the right, is the morphism with that factor moved to the last place, on either side of the
others, with the full twist of that side. For a root in two sheets the factor of the top sheet
moves in front and that of the bottom sheet behind.

## Main definitions

* `LatticeConjectures.Skein.capBend`: a first factor capped against an object.
* `LatticeConjectures.Skein.capTranspose`: a cap as a morphism into the dual.
* `LatticeConjectures.Skein.rootRotate`, `LatticeConjectures.Skein.rootLanes`: a word turned to
  have its root last, and the lanes that read it so.

## Main results

* `LatticeConjectures.Skein.bend_capBend_front`, `LatticeConjectures.Skein.bend_capBend_behind`:
  a capped factor is turned in front of or behind the others.
* `LatticeConjectures.Skein.bend_capBend_sheets`: a capped pair of two sheets.
* `LatticeConjectures.Skein.bend_capBend_create`: the root of an open word turned to the last
  place.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism out of the unit with its first factor capped against `Z`. -/
def capBend {Z R W : C} (e : Z ⊗ R ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ R ⊗ W) : Z ⟶ W :=
  (ρ_ Z).inv ≫ Z ◁ v ≫ (α_ Z R W).inv ≫ e ▷ W ≫ (λ_ W).hom

variable [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A cap against `Z` as a morphism into its dual, by the cup of the other side. -/
def capTranspose {Z R : C} (e : Z ⊗ R ⟶ 𝟙_ C) : R ⟶ Zᘁ :=
  (λ_ R).inv ≫ leftCup θ Z ▷ R ≫ (α_ _ _ _).hom ≫ Zᘁ ◁ e ≫ (ρ_ _).hom

/-- A cap is its transpose followed by the cap of the other side. -/
theorem whiskerLeft_capTranspose {Z R : C} (e : Z ⊗ R ⟶ 𝟙_ C) :
    Z ◁ capTranspose θ e ≫ θ.hom.app Z ▷ Zᘁ ≫ (β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ = e := by
  let p := TensorCat.twistedPairing θ Z
  have h1 : leftCup θ Z = @ExactPairing.coevaluation C _ _ Zᘁ Z p := by
    exact (Category.assoc _ _ _).symm
  have h2 : θ.hom.app Z ▷ Zᘁ ≫ (β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ =
      @ExactPairing.evaluation C _ _ Zᘁ Z p := rfl
  have hz := @ExactPairing.coevaluation_evaluation C _ _ Zᘁ Z p
  rw [capTranspose, h1, h2]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ η_ Zᘁ Z ▷ R ⊗≫ ((Z ⊗ Zᘁ) ◁ e ≫ ε_ Zᘁ Z ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ η_ Zᘁ Z ≫ (α_ _ _ _).inv ≫ ε_ Zᘁ Z ▷ Z) ▷ R ⊗≫ e := by
      rw [whisker_exchange]; monoidal
    _ = e := by rw [hz]; monoidal

variable {θ} (hθ : TensorCat.IsRibbon θ)
include hθ

/-- The loop of a cap against the cup of the dual, crossed in front. -/
theorem capLoop_front {Z R : C} (e : Z ⊗ R ⟶ 𝟙_ C) :
    (λ_ R).inv ≫ η_ Z Zᘁ ▷ R ≫ (α_ _ _ _).hom ≫ Z ◁ (β_ Zᘁ R).hom ≫ (α_ _ _ _).inv ≫
        e ▷ Zᘁ ≫ (λ_ _).hom = θ.hom.app R ≫ capTranspose θ e := by
  have hk := hθ.leftPartialTrace_braiding_self_dual Z
  dsimp only [Pivotal.leftPartialTrace] at hk
  have hn : θ.hom.app R ≫ capTranspose θ e = capTranspose θ e ≫ θ.hom.app Zᘁ :=
    (θ.hom.naturality (capTranspose θ e)).symm
  rw [hn, ← hk]
  conv_lhs => rw [← whiskerLeft_capTranspose θ e]
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc Z (β_ Zᘁ R).hom, ← braiding_naturality_right,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  rfl

/-- The loop of a cap against the cup of the dual, crossed behind. -/
theorem capLoop_behind {Z R : C} (e : Z ⊗ R ⟶ 𝟙_ C) :
    (λ_ R).inv ≫ η_ Z Zᘁ ▷ R ≫ (α_ _ _ _).hom ≫ Z ◁ (β_ R Zᘁ).inv ≫ (α_ _ _ _).inv ≫
        e ▷ Zᘁ ≫ (λ_ _).hom = θ.inv.app R ≫ capTranspose θ e := by
  have hk := hθ.leftPartialTrace_braiding_inv_self_dual Z
  dsimp only [Pivotal.leftPartialTrace] at hk
  have hn : θ.inv.app R ≫ capTranspose θ e = capTranspose θ e ≫ θ.inv.app Zᘁ :=
    (θ.inv.naturality (capTranspose θ e)).symm
  rw [hn, ← hk]
  conv_lhs => rw [← whiskerLeft_capTranspose θ e]
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc Z (β_ R Zᘁ).inv, ← braiding_inv_naturality_right,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  rfl

/-- **A capped factor turned in front**: capped against `Z` and `Z` bent up on the right, the
first factor passes in front of the others with a positive twist. -/
theorem bend_capBend_front {Z R W : C} (e : Z ⊗ R ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ R ⊗ W) :
    η_ Z Zᘁ ≫ capBend e v ▷ Zᘁ =
      v ≫ (β_ R W).hom ≫ W ◁ (θ.hom.app R ≫ capTranspose θ e) := by
  rw [← capLoop_front hθ e, capBend]
  have hv : v ▷ Zᘁ = (λ_ Zᘁ).hom ≫ (ρ_ Zᘁ).inv ≫ Zᘁ ◁ v ≫ (β_ Zᘁ (R ⊗ W)).hom := by
    rw [braiding_naturality_right, braiding_tensorUnit_right]
    simp
  calc
    _ = 𝟙 _ ⊗≫ η_ Z Zᘁ ⊗≫ Z ◁ (v ▷ Zᘁ) ⊗≫ e ▷ W ▷ Zᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ Z Zᘁ ▷ 𝟙_ C ≫ (Z ⊗ Zᘁ) ◁ v) ⊗≫ Z ◁ (β_ Zᘁ (R ⊗ W)).hom ⊗≫
        e ▷ W ▷ Zᘁ ⊗≫ 𝟙 _ := by
      rw [hv]; monoidal
    _ = v ⊗≫ η_ Z Zᘁ ▷ (R ⊗ W) ⊗≫ Z ◁ (β_ Zᘁ R).hom ▷ W ⊗≫
        ((Z ⊗ R) ◁ (β_ Zᘁ W).hom ≫ e ▷ (W ⊗ Zᘁ)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, braiding_tensor_right_hom]; monoidal
    _ = v ⊗≫ ((λ_ R).inv ≫ η_ Z Zᘁ ▷ R ≫ (α_ _ _ _).hom ≫ Z ◁ (β_ Zᘁ R).hom ≫ (α_ _ _ _).inv ≫
        e ▷ Zᘁ ≫ (λ_ _).hom) ▷ W ⊗≫ (β_ Zᘁ W).hom := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← braiding_naturality_left]; monoidal

/-- **A capped factor turned behind**, with a negative twist. -/
theorem bend_capBend_behind {Z R W : C} (e : Z ⊗ R ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ R ⊗ W) :
    η_ Z Zᘁ ≫ capBend e v ▷ Zᘁ =
      v ≫ (β_ W R).inv ≫ W ◁ (θ.inv.app R ≫ capTranspose θ e) := by
  rw [← capLoop_behind hθ e, capBend]
  have hv : v ▷ Zᘁ = (λ_ Zᘁ).hom ≫ (ρ_ Zᘁ).inv ≫ Zᘁ ◁ v ≫ (β_ (R ⊗ W) Zᘁ).inv := by
    rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
    simp
  calc
    _ = 𝟙 _ ⊗≫ η_ Z Zᘁ ⊗≫ Z ◁ (v ▷ Zᘁ) ⊗≫ e ▷ W ▷ Zᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ Z Zᘁ ▷ 𝟙_ C ≫ (Z ⊗ Zᘁ) ◁ v) ⊗≫ Z ◁ (β_ (R ⊗ W) Zᘁ).inv ⊗≫
        e ▷ W ▷ Zᘁ ⊗≫ 𝟙 _ := by
      rw [hv]; monoidal
    _ = v ⊗≫ η_ Z Zᘁ ▷ (R ⊗ W) ⊗≫ Z ◁ (β_ R Zᘁ).inv ▷ W ⊗≫
        ((Z ⊗ R) ◁ (β_ W Zᘁ).inv ≫ e ▷ (W ⊗ Zᘁ)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, braiding_tensor_left_inv]; monoidal
    _ = v ⊗≫ ((λ_ R).inv ≫ η_ Z Zᘁ ▷ R ≫ (α_ _ _ _).hom ≫ Z ◁ (β_ R Zᘁ).inv ≫ (α_ _ _ _).inv ≫
        e ▷ Zᘁ ≫ (λ_ _).hom) ▷ W ⊗≫ (β_ W Zᘁ).inv := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← braiding_inv_naturality_left]; monoidal

/-! ### A root in two sheets -/

section Sheets

open LatticeConjectures.Modular Functor.LaxMonoidal Functor.OplaxMonoidal

omit hθ

omit [RightRigidCategory C] in
/-- Two caps, the second one over the first, are the two caps nested once the sheets of the
capped object are exchanged. -/
theorem μ_comp_caps_eq_nested {Zb Zt Rb Rt : C} (eb : Zb ⊗ Rb ⟶ 𝟙_ C) (et : Zt ⊗ Rt ⟶ 𝟙_ C) :
    μ (tensor C) (Zb, Zt) (Rb, Rt) ≫ (eb ⊗ₘ et) ≫ (λ_ _).hom =
      (Zb ⊗ Zt) ◁ (β_ Rt Rb).inv ≫ (α_ _ _ _).hom ≫
        Zb ◁ ((α_ _ _ _).inv ≫ et ▷ Rb ≫ (λ_ _).hom) ≫ eb := by
  have h : et ▷ Rb = 𝟙 _ ⊗≫ (Zt ◁ (β_ Rt Rb).hom) ⊗≫ (β_ Zt Rb).hom ▷ Rt ⊗≫ Rb ◁ et ⊗≫
      𝟙 _ := by
    have hn := braiding_naturality_left et Rb
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at hn
    rw [show et ▷ Rb = (et ▷ Rb ≫ (λ_ Rb).hom ≫ (ρ_ Rb).inv) ≫ (ρ_ Rb).hom ≫ (λ_ Rb).inv by simp,
      hn]
    monoidal
  rw [tensor_μ, tensorμ, tensorHom_def', h]
  symm
  calc
    _ = 𝟙 _ ⊗≫ Zb ◁ Zt ◁ ((β_ Rt Rb).inv ≫ (β_ Rt Rb).hom) ⊗≫ Zb ◁ (β_ Zt Rb).hom ▷ Rt ⊗≫
        (Zb ⊗ Rb) ◁ et ⊗≫ eb ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [Iso.inv_hom_id]; monoidal

/-- Two cups, the second inside the first. -/
def nestCups {X X' Y Y' : C} (c₁ : 𝟙_ C ⟶ X ⊗ X') (c₂ : 𝟙_ C ⟶ Y ⊗ Y') :
    𝟙_ C ⟶ (X ⊗ Y) ⊗ (Y' ⊗ X') :=
  c₁ ≫ X ◁ ((λ_ X').inv ≫ c₂ ▷ X' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- The nested cups of two objects. -/
abbrev nestedCup (X Y : C) : 𝟙_ C ⟶ (X ⊗ Y) ⊗ (Yᘁ ⊗ Xᘁ) :=
  nestCups (η_ X Xᘁ) (η_ Y Yᘁ)

include hθ in
/-- **A capped pair of sheets turned**: the top sheet passes in front of the others, the bottom
one behind. -/
theorem bend_capBend_sheets {Zb Zt Rb Rt W : C} (eb : Zb ⊗ Rb ⟶ 𝟙_ C)
    (et : Zt ⊗ Rt ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ (Rb ⊗ Rt) ⊗ W) :
    nestedCup Zb Zt ≫
        capBend (μ (tensor C) (Zb, Zt) (Rb, Rt) ≫ (eb ⊗ₘ et) ≫ (λ_ _).hom) v ▷ (Ztᘁ ⊗ Zbᘁ) =
      v ≫ (half (Rb, Rt) W).hom ≫ W ◁ ((β_ Rt Rb).inv ≫
        ((θ.hom.app Rt ≫ capTranspose θ et) ⊗ₘ (θ.inv.app Rb ≫ capTranspose θ eb))) := by
  rw [μ_comp_caps_eq_nested]
  let v' : 𝟙_ C ⟶ Rt ⊗ (Rb ⊗ W) := v ≫ (β_ Rt Rb).inv ▷ W ≫ (α_ _ _ _).hom
  have h₁ : nestedCup Zb Zt ≫
      capBend ((Zb ⊗ Zt) ◁ (β_ Rt Rb).inv ≫ (α_ _ _ _).hom ≫
        Zb ◁ ((α_ _ _ _).inv ≫ et ▷ Rb ≫ (λ_ _).hom) ≫ eb) v ▷ (Ztᘁ ⊗ Zbᘁ) =
      η_ Zb Zbᘁ ≫ capBend eb ((η_ Zt Ztᘁ ≫ capBend et v' ▷ Ztᘁ) ≫ (α_ _ _ _).hom) ▷ Zbᘁ ≫
        (α_ _ _ _).hom := by
    simp only [nestedCup, nestCups, capBend, v']
    monoidal
  rw [h₁, reassoc_of% bend_capBend_behind hθ eb, bend_capBend_front hθ et]
  generalize (θ.hom.app Rt ≫ capTranspose θ et : Rt ⟶ Ztᘁ) = a
  generalize (θ.inv.app Rb ≫ capTranspose θ eb : Rb ⟶ Zbᘁ) = c
  simp only [v', half, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    tensor_obj, Category.assoc, braiding_tensor_right_hom, braiding_tensor_left_inv]
  calc
    _ = v ⊗≫ ((β_ Rt Rb).inv ≫ (β_ Rt Rb).hom) ▷ W ⊗≫ Rb ◁ (β_ Rt W).hom ⊗≫
        ((Rb ⊗ W) ◁ a ≫ (β_ W Rb).inv ▷ Ztᘁ) ⊗≫
          W ◁ (β_ Ztᘁ Rb).inv ⊗≫ W ◁ Ztᘁ ◁ c ⊗≫ 𝟙 _ := by
      monoidal
    _ = v ⊗≫ Rb ◁ (β_ Rt W).hom ⊗≫ (β_ W Rb).inv ▷ Rt ⊗≫
        W ◁ (Rb ◁ a ≫ (β_ Ztᘁ Rb).inv) ⊗≫ W ◁ Ztᘁ ◁ c ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id]; monoidal
    _ = _ := by
      rw [braiding_inv_naturality_right, tensorHom_def]; monoidal

/-- The turn of a root in front of a word to the last place, sheet by sheet: in front of the word
with the twist in the top sheet, behind it with the inverse twist in the bottom one. -/
def rootRotate (R q : C × C) : R ⊗ q ⟶ q ⊗ R :=
  ((β_ q.1 R.1).inv ≫ q.1 ◁ θ.inv.app R.1, (β_ R.2 q.2).hom ≫ q.2 ◁ θ.hom.app R.2)

/-- The lanes that read a word with the root last: the root passes the middle, the top sheet in
front, and its sheets are exchanged. -/
def rootLanes (q R : C × C) (M : C) :
    (tensor C).obj (q ⊗ R) ⊗ M ⟶ ((tensor C).obj q ⊗ M) ⊗ (R.2 ⊗ R.1) :=
  split q R M ≫ (tensor C).obj q ◁ ((half R M).hom ≫ M ◁ (β_ R.2 R.1).inv) ≫ (α_ _ _ _).inv

omit [RightRigidCategory C] in
/-- A created word read at its first factor, which then passes the rest, is the word with the
two factors crossed, read at its last. -/
theorem create_split_half {R q : C × C} (n : 𝟙_ (C × C) ⟶ R ⊗ q) (M : C) :
    create n M ≫ split R q M ≫ (half R ((tensor C).obj q ⊗ M)).hom =
      create (n ≫ (crossing R q).hom) M ≫ split q R M ≫
        (tensor C).obj q ◁ (half R M).hom ≫ (α_ _ _ _).inv := by
  have h : δ (tensor C) R q ≫ (half R ((tensor C).obj q)).hom =
      (tensor C).map (crossing R q).hom ≫ δ (tensor C) q R := by
    rw [← cancel_mono (μ (tensor C) q R), Category.assoc, Category.assoc, ← μ_map_crossing,
      Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  simp only [create_map, split, half_tensor, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]

include hθ in
/-- **The root of an open word turned to the last place**: the cups turned sheet by sheet, the
lanes with the root last, and the transposes of the caps. -/
theorem bend_capBend_create {Z R q : C × C} {M W : C} (eb : Z.1 ⊗ R.1 ⟶ 𝟙_ C)
    (et : Z.2 ⊗ R.2 ⟶ 𝟙_ C) (n : 𝟙_ (C × C) ⟶ R ⊗ q) (k : 𝟙_ C ⟶ M)
    (L : (tensor C).obj q ⊗ M ⟶ W) :
    nestedCup Z.1 Z.2 ≫ capBend (μ (tensor C) Z R ≫ (eb ⊗ₘ et) ≫ (λ_ _).hom)
        (k ≫ create n M ≫ split R q M ≫ (tensor C).obj R ◁ L) ▷ (Z.2ᘁ ⊗ Z.1ᘁ) =
      k ≫ create (n ≫ rootRotate (θ := θ) R q) M ≫ rootLanes q R M ≫
        (L ⊗ₘ (capTranspose θ et ⊗ₘ capTranspose θ eb)) := by
  rw [bend_capBend_sheets hθ]
  simp only [Category.assoc]
  rw [half_naturality_assoc, reassoc_of% create_split_half n M]
  have hr : rootRotate (θ := θ) R q = (crossing R q).hom ≫
      ((𝟙 q) ⊗ₘ ((θ.inv.app R.1, θ.hom.app R.2) : R ⟶ R)) := by
    refine Prod.ext ?_ ?_ <;> simp [rootRotate, crossing]
  obtain ⟨g, hg⟩ : ∃ g : R ⟶ R, g = (θ.inv.app R.1, θ.hom.app R.2) := ⟨_, rfl⟩
  rw [← hg] at hr
  have hs : (tensor C).map (𝟙 q ⊗ₘ g) ▷ M ≫ split q R M =
      split q R M ≫ (tensor C).obj q ◁ ((tensor C).map g ▷ M) := by
    rw [split_map, (tensor C).map_id, id_tensorHom]
  have hθg : (tensor C).map g ≫ (β_ R.2 R.1).inv =
      (β_ R.2 R.1).inv ≫ (θ.hom.app R.2 ⊗ₘ θ.inv.app R.1) := by
    rw [hg]
    exact (braiding_inv_naturality (θ.inv.app R.1) (θ.hom.app R.2))
  rw [hr, create_map, create_map, (tensor C).map_comp, comp_whiskerRight, rootLanes]
  simp only [Category.assoc]
  rw [reassoc_of% hs, ← MonoidalCategory.whiskerLeft_comp_assoc ((tensor C).obj q) _
    ((half R M).hom ≫ _), half_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp M,
    hθg]
  refine congrArg (k ≫ create n M ≫ (tensor C).map (crossing R q).hom ▷ M ≫ split q R M ≫ ·) ?_
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def]
  dsimp only [tensor_obj]
  rw [associator_inv_naturality_right_assoc, associator_inv_naturality_right_assoc,
    associator_inv_naturality_right_assoc]
  simp only [whisker_exchange_assoc]
  congr 5
  simp only [← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (W ◁ ·) ?_
  rw [MonoidalCategory.whiskerLeft_comp]
  exact (whisker_exchange_assoc _ _ _).symm

end Sheets

end LatticeConjectures.Skein
