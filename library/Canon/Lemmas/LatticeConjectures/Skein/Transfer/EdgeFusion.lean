import Canon.Lemmas.LatticeConjectures.Skein.Transfer.NetVertex
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The cap of a row resolved into junctions

The cap of an object against its dual, the object on the left, carries a morphism to its
transpose, so a resolution of the object into copies resolves the cap into the caps of the copies.
For the row of an edge, the two sheets of its bundle beside its label, the nested caps of the row
are the sum over the copies of the cap of the copy, the projection at one end and, at the other,
the window of the row followed by the transposed inclusion.

## Main definitions

* `LatticeConjectures.Skein.bandCaps`: the nested caps of a row.

## Main results

* `LatticeConjectures.Skein.twistedEvaluation_naturality`,
  `LatticeConjectures.Skein.twistedEvaluation_eq_sum`.
* `LatticeConjectures.Skein.twistedEvaluation_windowIso`: the cap of a row is the nested caps.
* `LatticeConjectures.Skein.bandCaps_eq_sum`, `LatticeConjectures.Skein.bandCaps_eq_sum_junction`:
  the nested caps of a row resolved, into copies or into junctions.
* `LatticeConjectures.Skein.bandCaps_eq_sum_ends`: the caps of an edge, read at its two ends.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory
open ModifiedTrace (twistedEvaluation)

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation of a tensor product of pairings follows a change of the first pairing. -/
theorem coevaluation_tensor_comp {X X' X'' Y Y' : C} [ExactPairing X X'] [ExactPairing X X'']
    [ExactPairing Y Y'] (j : X' ⟶ X'') (h : η_ X X' ≫ X ◁ j = η_ X X'') :
    η_ (X ⊗ Y) (Y' ⊗ X') ≫ (X ⊗ Y) ◁ Y' ◁ j = η_ (X ⊗ Y) (Y' ⊗ X'') := by
  change (η_ X X' ⊗≫ (X ◁ η_ Y Y') ▷ X' ⊗≫ 𝟙 ((X ⊗ Y) ⊗ (Y' ⊗ X'))) ≫ _ =
    η_ X X'' ⊗≫ (X ◁ η_ Y Y') ▷ X'' ⊗≫ 𝟙 ((X ⊗ Y) ⊗ (Y' ⊗ X''))
  rw [← h]
  calc
    _ = η_ X X' ⊗≫ X ◁ (η_ Y Y' ▷ X' ≫ (Y ⊗ Y') ◁ j) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A morphism slides over the cap as its transpose. -/
theorem twistedEvaluation_naturality {X Y : C} (g : X ⟶ Y) :
    g ▷ Yᘁ ≫ twistedEvaluation θ Y = X ◁ gᘁ ≫ twistedEvaluation θ X := by
  have h : g ≫ θ.hom.app Y = θ.hom.app X ≫ g := θ.hom.naturality g
  rw [twistedEvaluation, twistedEvaluation, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
  dsimp only [Functor.id_obj]
  rw [braiding_naturality_left_assoc, whisker_exchange_assoc, braiding_naturality_right_assoc,
    rightAdjointMate_comp_evaluation g]

variable {θ}

/-- The cap of a tensor product is the two caps nested. -/
theorem exists_twistedEvaluation_tensor (hθ : TensorCat.IsTwist θ) (X Y : C) :
    ∃ j : Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ,
      η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ≫ (X ⊗ Y) ◁ j = η_ (X ⊗ Y) (X ⊗ Y)ᘁ ∧
      (X ⊗ Y) ◁ j ≫ twistedEvaluation θ (X ⊗ Y) =
        𝟙 _ ⊗≫ X ◁ (twistedEvaluation θ Y ▷ Xᘁ) ⊗≫ twistedEvaluation θ X := by
  refine ⟨Pivotal.rightMate (X ⊗ Y) (X ⊗ Y)ᘁ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (𝟙 _), ?_, ?_⟩
  · rw [Pivotal.coevaluation_rightMate, id_whiskerRight, Category.comp_id]
  · rw [show Pivotal.rightMate (X ⊗ Y) (X ⊗ Y)ᘁ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) (𝟙 _) = _ from
      TensorCat.matesAgree_twistedPairing_tensor hθ X Y]
    refine (@Pivotal.leftMate_evaluation C _ _ _ _ _ _ (TensorCat.twistedPairing θ (X ⊗ Y))
      (@ExactPairing.tensor C _ _ Yᘁ Xᘁ Y X (TensorCat.twistedPairing θ Y)
        (TensorCat.twistedPairing θ X)) (𝟙 (X ⊗ Y))).trans ?_
    rw [id_whiskerRight, Category.id_comp]
    rfl

/-- The cap of a row: the nested caps of its label and of the two sheets of its bundle. -/
def bandCaps {Zb Zt c Zb' Zt' c' : C} (eb : Zb ⊗ Zb' ⟶ 𝟙_ C) (et : Zt ⊗ Zt' ⟶ 𝟙_ C)
    (e : c ⊗ c' ⟶ 𝟙_ C) : ((Zb ⊗ Zt) ⊗ c) ⊗ (c' ⊗ (Zt' ⊗ Zb')) ⟶ 𝟙_ C :=
  (α_ _ _ _).hom ≫ (Zb ⊗ Zt) ◁ ((α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom) ≫ (α_ _ _ _).hom ≫
    Zb ◁ ((α_ _ _ _).inv ≫ et ▷ Zb' ≫ (λ_ _).hom) ≫ eb

/-- **The cap of a row is the nested caps**, read in the window of the row. -/
theorem twistedEvaluation_windowIso (hθ : TensorCat.IsTwist θ) {A Zb Zt c : C}
    (i : A ≅ (Zb ⊗ Zt) ⊗ c) :
    (i.inv ⊗ₘ (windowIso i).hom) ≫ twistedEvaluation θ A =
      bandCaps (twistedEvaluation θ Zb) (twistedEvaluation θ Zt) (twistedEvaluation θ c) := by
  obtain ⟨j₁, h₁, h₁'⟩ := exists_twistedEvaluation_tensor hθ Zb Zt
  obtain ⟨j₂, h₂, h₂'⟩ := exists_twistedEvaluation_tensor hθ (Zb ⊗ Zt) c
  have hw : (windowIso i).hom ≫ (i.inv)ᘁ = cᘁ ◁ j₁ ≫ j₂ := by
    apply eq_of_coevaluation_comp (X := (Zb ⊗ Zt) ⊗ c)
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    have hl : η_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) ≫ ((Zb ⊗ Zt) ⊗ c) ◁ cᘁ ◁ j₁ =
        η_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Zb ⊗ Zt)ᘁ) := coevaluation_tensor_comp j₁ h₁
    rw [reassoc_of% hl, h₂]
    have hc := coevaluation_comp_rightAdjointMate i.inv
    have hi := coevaluation_windowIso i
    calc
      _ = η_ ((Zb ⊗ Zt) ⊗ c) (cᘁ ⊗ (Ztᘁ ⊗ Zbᘁ)) ≫
          (i.inv ▷ _ ≫ i.hom ▷ _) ≫ ((Zb ⊗ Zt) ⊗ c) ◁ (windowIso i).hom ≫
            ((Zb ⊗ Zt) ⊗ c) ◁ (i.inv)ᘁ := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      _ = η_ A Aᘁ ≫ i.hom ▷ Aᘁ ≫ ((Zb ⊗ Zt) ⊗ c) ◁ (i.inv)ᘁ := by
        rw [Category.assoc, ← whisker_exchange_assoc, hi]
        simp only [Category.assoc]
      _ = η_ A Aᘁ ≫ A ◁ (i.inv)ᘁ ≫ i.hom ▷ _ := by rw [whisker_exchange]
      _ = _ := by
        rw [← Category.assoc, hc, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
          id_whiskerRight, Category.comp_id]
  rw [tensorHom_def', Category.assoc,
    twistedEvaluation_naturality, ← whiskerLeft_comp_assoc, hw,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂']
  simp only [bandCaps]
  calc
    _ = 𝟙 _ ⊗≫ (Zb ⊗ Zt) ◁ ((c ⊗ cᘁ) ◁ j₁ ≫ twistedEvaluation θ c ▷ (Zb ⊗ Zt)ᘁ) ⊗≫
        twistedEvaluation θ (Zb ⊗ Zt) := by monoidal
    _ = 𝟙 _ ⊗≫ (Zb ⊗ Zt) ◁ twistedEvaluation θ c ▷ (Ztᘁ ⊗ Zbᘁ) ⊗≫
        ((Zb ⊗ Zt) ◁ j₁ ≫ twistedEvaluation θ (Zb ⊗ Zt)) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h₁']; monoidal

/-- Caps are the caps of the duals after their transposes. -/
theorem bandCaps_eq_twistedEvaluation (hθ : TensorCat.IsTwist θ) {A Zb Zt c Zb' Zt' : C}
    (i : A ≅ (Zb ⊗ Zt) ⊗ c) (eb : Zb ⊗ Zb' ⟶ 𝟙_ C) (et : Zt ⊗ Zt' ⟶ 𝟙_ C) :
    bandCaps eb et (twistedEvaluation θ c) =
      (i.inv ⊗ₘ (cᘁ ◁ (capTranspose θ et ⊗ₘ capTranspose θ eb) ≫ (windowIso i).hom)) ≫
        twistedEvaluation θ A := by
  rw [← whiskerLeft_comp_tensorHom, Category.assoc, twistedEvaluation_windowIso hθ i]
  have hb := whiskerLeft_capTranspose θ eb
  have ht := whiskerLeft_capTranspose θ et
  change _ ≫ twistedEvaluation θ Zb = eb at hb
  change _ ≫ twistedEvaluation θ Zt = et at ht
  generalize capTranspose θ eb = fb at hb ⊢
  generalize capTranspose θ et = ft at ht ⊢
  subst hb ht
  simp only [bandCaps, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (Zb ⊗ Zt) ◁ twistedEvaluation θ c ▷ (Zt' ⊗ Zb') ⊗≫ Zb ◁ Zt ◁ ft ▷ Zb' ⊗≫
        Zb ◁ (twistedEvaluation θ Zt ▷ Zb' ≫ 𝟙_ C ◁ fb) ⊗≫ twistedEvaluation θ Zb := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Zb ⊗ Zt) ◁ (twistedEvaluation θ c ▷ (Zt' ⊗ Zb') ≫ 𝟙_ C ◁ (ft ▷ Zb' ≫ Ztᘁ ◁ fb)) ⊗≫
        Zb ◁ twistedEvaluation θ Zt ▷ Zbᘁ ⊗≫ twistedEvaluation θ Zb := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

section Sum

variable (θ) [Preadditive C] [MonoidalPreadditive C] {ι : Type w} [Fintype ι] {Z : ι → C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Morphisms on the two sides of a cap. -/
theorem tensorHom_comp_twistedEvaluation {W W' X Y : C} (f : W ⟶ X) (g : X ⟶ Y) (h : W' ⟶ Yᘁ) :
    ((f ≫ g) ⊗ₘ h) ≫ twistedEvaluation θ Y = (f ⊗ₘ (h ≫ gᘁ)) ≫ twistedEvaluation θ X := by
  rw [tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc,
    twistedEvaluation_naturality,
    ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ← tensorHom_def'_assoc]

/-- A resolution of an object resolves its cap. -/
theorem twistedEvaluation_eq_sum {X : C} (p : ∀ k, X ⟶ Z k) (j : ∀ k, Z k ⟶ X)
    (h : ∑ k, p k ≫ j k = 𝟙 X) :
    twistedEvaluation θ X = ∑ k, (p k ⊗ₘ (j k)ᘁ) ≫ twistedEvaluation θ (Z k) := by
  have := congrArg (fun g : X ⟶ X => (g ⊗ₘ 𝟙 Xᘁ) ≫ twistedEvaluation θ X) h
  simp only [sum_tensor, Preadditive.sum_comp, tensorHom_comp_twistedEvaluation, Category.id_comp,
    id_tensorHom_id] at this
  exact this.symm

/-- **The nested caps of a row resolved.** With the row resolved into copies, its nested caps are
the sum over the copies of the cap of the copy after the projection at the one end and the
window and transposed inclusion at the other. -/
theorem bandCaps_eq_sum (hθ : TensorCat.IsTwist θ) {A Zb Zt c Zb' Zt' : C}
    (i : A ≅ (Zb ⊗ Zt) ⊗ c) (eb : Zb ⊗ Zb' ⟶ 𝟙_ C) (et : Zt ⊗ Zt' ⟶ 𝟙_ C)
    (p : ∀ k, A ⟶ Z k) (j : ∀ k, Z k ⟶ A) (h : ∑ k, p k ≫ j k = 𝟙 A) :
    bandCaps eb et (twistedEvaluation θ c) =
      ∑ k, ((i.inv ≫ p k) ⊗ₘ (cᘁ ◁ (capTranspose θ et ⊗ₘ capTranspose θ eb) ≫
        (windowIso i).hom ≫ (j k)ᘁ)) ≫ twistedEvaluation θ (Z k) := by
  rw [bandCaps_eq_twistedEvaluation hθ i, twistedEvaluation_eq_sum θ p j h, Preadditive.comp_sum]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc]

end Sum

section Junctions

open Limits FusionTheory Modular

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] {S : M → C}

/-- **The nested caps of a realised row as a sum over its junctions.** -/
theorem bandCaps_eq_sum_junction (hθ : TensorCat.IsTwist θ) {X : T.Obj} {Zb Zt c Zb' Zt' : C}
    (i : realObj S X ≅ (Zb ⊗ Zt) ⊗ c) (eb : Zb ⊗ Zb' ⟶ 𝟙_ C) (et : Zt ⊗ Zt' ⟶ 𝟙_ C) :
    bandCaps eb et (twistedEvaluation θ c) =
      ∑ k : Σ a, X.carrier a, ((i.inv ≫ realProj S k.2) ⊗ₘ
        (cᘁ ◁ (capTranspose θ et ⊗ₘ capTranspose θ eb) ≫ (windowIso i).hom ≫
          (realIncl S k.2)ᘁ)) ≫ twistedEvaluation θ (S k.1) :=
  bandCaps_eq_sum θ hθ i eb et _ _ (by rw [Fintype.sum_sigma]; exact sum_realProj_realIncl S X)

variable {B : T.Braiding} [Linear ℂ C] [MonoidalLinear ℂ C] {σ : Splittings B θ S}
  {α : Type*} {pt : α → M × Bool} {τ : α → α} (hτ : ∀ x, pt (τ x) = opposite (pt x))

/-- **An edge resolved.** The nested caps of the strings of an edge beside its old label are the
sum over its junctions of the cap of the new label, with the two ends of the edge read in the
junction. -/
theorem bandCaps_eq_sum_ends (ν : σ.Vacuum)
    (e : ∀ p, (realFunctor T S).obj (pointObj T p) ≅ pointColour S p) (hθ : TensorCat.IsTwist θ)
    (w : Bool → List α) (a : M) :
    bandCaps (nestedEval (pointCap θ S) hτ (w false) []) (nestedEval (pointCap θ S) hτ (w true) [])
        (twistedEvaluation θ (S a)) =
      ∑ k : Σ a', ((MonoidalCategory.tensor T.Obj).obj
          (wordPair (fun x => pointObj T (pt x)) w) ⊗ simpleObj T a).carrier a',
        (ν.legEnd e w k.2 ⊗ₘ ν.rootEnd e hτ w k.2) ≫ twistedEvaluation θ (S k.1) := by
  let _ := ν.realMonoidal
  refine (bandCaps_eq_sum_junction hθ
    (bundleRowIso (realFunctor T S) (fun x => e (pt x)) w (realSimpleIso T S a)).symm _ _).trans ?_
  refine Finset.sum_congr rfl fun k _ => congrArg (fun g => (_ ⊗ₘ g) ≫ _) ?_
  rw [← MonoidalCategory.id_tensorHom]
  rfl

end Junctions

end LatticeConjectures.Skein
