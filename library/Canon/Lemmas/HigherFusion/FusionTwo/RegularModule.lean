/-
The regular module 2-category of a fusion 2-category is linear and indecomposable.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Mathlib.CategoryTheory.Simple

/-!
# The regular module 2-category of a fusion 2-category

A fusion 2-category acts on itself by a linear action, and this module 2-category is
indecomposable, the unit being simple.

* `HigherFusion.isLinear_regular`: the regular action of a linear monoidal 2-category is linear.
* `HigherFusion.isZero_or_isZero_of_directSum`: a simple object is no direct sum of two nonzero
  objects.
* `HigherFusion.isIndecomposable_regular_of_simple`: the regular module 2-category is
  indecomposable when the unit is simple.
* `HigherFusion.isIndecomposable_regular`: the regular module 2-category of a fusion 2-category
  is indecomposable.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

namespace HigherFusion

variable {C : Type u} [Bicategory.{w', v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  (k : Type w) [Field k] [∀ a b : C, Linear k (a ⟶ b)]

/-- The regular action of a linear monoidal 2-category is linear. -/
theorem isLinear_regular {MC : MonoidalBicategory C} (h : MC.IsLinear k) :
    (ModuleTwoCategory.regular MC).IsLinear k :=
  ⟨h.map₂_add_smul_right, h.map₂_add_smul_left⟩

/-- A direct sum whose first summand is killed is its second summand. -/
def isoOfIsZeroLeft {p q : C} (S : BinaryDirectSum p q)
    (h : IsZero (S.π₁ ≫ S.ι₁)) : S.π₂ ≫ S.ι₂ ≅ 𝟙 S.pt :=
  { hom := S.bicone.inr ≫ S.biconeIso.hom
    inv := S.biconeIso.inv ≫ S.bicone.snd
    hom_inv_id := by simp
    inv_hom_id := by
      have : S.bicone.snd ≫ S.bicone.inr = 𝟙 _ := BinaryFan.IsLimit.hom_ext S.isBilimit.isLimit
        (h.eq_of_tgt _ _) (by simp)
      simp [reassoc_of% this] }

/-- A direct sum whose second summand is killed is its first summand. -/
def isoOfIsZeroRight {p q : C} (S : BinaryDirectSum p q)
    (h : IsZero (S.π₂ ≫ S.ι₂)) : S.π₁ ≫ S.ι₁ ≅ 𝟙 S.pt :=
  { hom := S.bicone.inl ≫ S.biconeIso.hom
    inv := S.biconeIso.inv ≫ S.bicone.fst
    hom_inv_id := by simp
    inv_hom_id := by
      have : S.bicone.fst ≫ S.bicone.inl = 𝟙 _ := BinaryFan.IsLimit.hom_ext S.isBilimit.isLimit
        (by simp) (h.eq_of_tgt _ _)
      simp [reassoc_of% this] }

variable [LocallyLinear k C]

include k

/-- A simple object that is equivalent to a direct sum kills one of the two summands. -/
theorem isZero_or_isZero_of_directSum {X p q : C} [Simple (𝟙 X)] (S : BinaryDirectSum p q)
    (e : Bicategory.Equivalence S.pt X) : IsZero (𝟙 p) ∨ IsZero (𝟙 q) := by
  -- conjugation by the equivalence carries `𝟙 S.pt` to `𝟙 X`
  let T : (S.pt ⟶ S.pt) → (X ⟶ X) := fun f => e.inv ≫ f ≫ e.hom
  have back : ∀ f, IsZero (T f) → IsZero f := fun f hf =>
    (isZero_comp_right k e.hom (isZero_comp_left k hf e.inv)).of_iso
      ((λ_ f).symm ≪≫ whiskerRightIso e.unit _ ≪≫
        whiskerLeftIso _ ((ρ_ f).symm ≪≫ whiskerLeftIso f e.unit) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _) _))
  have hT : IsZero (T (S.π₁ ≫ S.ι₁)) ∨ IsZero (T (S.π₂ ≫ S.ι₂)) := by
    by_contra hne
    simp only [not_or] at hne
    let ι₁ := S.bicone.inl ≫ S.biconeIso.hom
    let ι₂ := S.bicone.inr ≫ S.biconeIso.hom
    let π₁ := S.biconeIso.inv ≫ S.bicone.fst
    let π₂ := S.biconeIso.inv ≫ S.bicone.snd
    let c : e.inv ≫ 𝟙 S.pt ≫ e.hom ≅ 𝟙 X := whiskerLeftIso _ (λ_ _) ≪≫ e.counit
    let t : ∀ {f g : S.pt ⟶ S.pt}, (f ⟶ g) → (T f ⟶ T g) := fun η => e.inv ◁ (η ▷ e.hom)
    have htc : ∀ {f g h : S.pt ⟶ S.pt} (η : f ⟶ g) (θ : g ⟶ h), t (η ≫ θ) = t η ≫ t θ :=
      fun η θ => by simp [t]
    let i₁ : T (S.π₁ ≫ S.ι₁) ⟶ 𝟙 X := t ι₁ ≫ c.hom
    let r₁ : 𝟙 X ⟶ T (S.π₁ ≫ S.ι₁) := c.inv ≫ t π₁
    let i₂ : T (S.π₂ ≫ S.ι₂) ⟶ 𝟙 X := t ι₂ ≫ c.hom
    let r₂ : 𝟙 X ⟶ T (S.π₂ ≫ S.ι₂) := c.inv ≫ t π₂
    have e₁ : i₁ ≫ r₁ = 𝟙 _ := by
      simp only [i₁, r₁, Category.assoc, Iso.hom_inv_id_assoc, ← htc]
      simp [ι₁, π₁, t, T]
    have e₁₂ : i₁ ≫ r₂ = 0 := by
      simp only [i₁, r₂, Category.assoc, Iso.hom_inv_id_assoc, ← htc]
      have z₁ := LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : S.π₁ ≫ S.ι₁ ⟶ S.π₂ ≫ S.ι₂)
        e.hom
      rw [zero_smul, zero_smul] at z₁
      have z₂ := LocallyLinear.whiskerLeft_smul (k := k) e.inv (0 : k)
        (0 : (S.π₁ ≫ S.ι₁) ≫ e.hom ⟶ (S.π₂ ≫ S.ι₂) ≫ e.hom)
      rw [zero_smul, zero_smul] at z₂
      simp [ι₁, π₂, t, z₁, z₂]
    have : Mono i₁ := SplitMono.mono ⟨r₁, e₁⟩
    have hi : i₁ ≠ 0 := fun h => hne.1 ((IsZero.iff_id_eq_zero _).2 (by rw [← e₁, h, zero_comp]))
    have : IsIso i₁ := isIso_of_mono_of_nonzero hi
    have hr : r₂ = 0 := by rw [← cancel_epi i₁, e₁₂, comp_zero]
    have e₂ : i₂ ≫ r₂ = 𝟙 _ := by
      simp only [i₂, r₂, Category.assoc, Iso.hom_inv_id_assoc, ← htc]
      simp [ι₂, π₂, t, T]
    exact hne.2 ((IsZero.iff_id_eq_zero _).2 (by rw [← e₂, hr, comp_zero]))
  refine hT.imp (fun h => ?_) fun h => ?_
  · exact (isZero_comp_right k S.ι₁
      (isZero_comp_left k (back _ h) S.π₁)).of_iso
      ((λ_ _).symm ≪≫ whiskerLeftIso _ S.ιπ₁.symm ≪≫ whiskerRightIso S.ιπ₁.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm)
  · exact (isZero_comp_right k S.ι₂
      (isZero_comp_left k (back _ h) S.π₂)).of_iso
      ((λ_ _).symm ≪≫ whiskerLeftIso _ S.ιπ₂.symm ≪≫ whiskerRightIso S.ιπ₂.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm)

variable {MC : MonoidalBicategory C}

/-- An object that the unit splits off carries every object to an equivalent one: `x` is a
retract of `x ⊗ p`. -/
theorem isZero_id_of_unit_retract {x p : C} {a : MC.tensorUnit.unit ⟶ p}
    {b : p ⟶ MC.tensorUnit.unit} (hab : a ≫ b ≅ 𝟙 MC.tensorUnit.unit)
    (hz : ∀ f : x ⟶ MC.tensorObj x p, IsZero f) : IsZero (𝟙 x) :=
  (isZero_comp_left k (hz (MC.tensorUnit.rInvApp x ≫ MC.tensorHom (𝟙 x) a))
      (MC.tensorHom (𝟙 x) b ≫ MC.tensorUnit.rApp x)).of_iso
    ((MC.tensorUnit.rCounitIso x).symm ≪≫
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso ((MC.tensorIdIso x _).symm ≪≫
        MC.tensorHomIso (λ_ (𝟙 x)).symm hab.symm ≪≫ (tensorator MC.tensor (𝟙 x) (𝟙 x) a
            b).symm) _ ≪≫
        α_ _ _ _) ≪≫
      (α_ _ _ _).symm)

/-- The regular module 2-category is indecomposable when the unit is simple. -/
theorem isIndecomposable_regular_of_simple [Simple (𝟙 MC.tensorUnit.unit)] :
    (ModuleTwoCategory.regular MC).IsIndecomposable := by
  refine ⟨⟨MC.tensorUnit.unit, Simple.not_isZero _⟩, fun P Q hPQ => ?_⟩
  obtain ⟨p, q, S, hp, hq, ⟨e⟩⟩ := hPQ.exists_directSum MC.tensorUnit.unit
  have zero : ∀ {y z : C} (g : y ⟶ z), IsZero (𝟙 z) → IsZero g := fun g hz =>
    (isZero_comp_right k g hz).of_iso (ρ_ g).symm
  -- the summand left over is equivalent to the unit
  have key : ∀ {y z : C} (ι : y ⟶ S.pt) (π : S.pt ⟶ y), IsZero (𝟙 z) →
      (∀ (ι' : z ⟶ S.pt) (π' : S.pt ⟶ z), IsZero (π' ≫ ι')) := fun _ _ hz ι' π' =>
    isZero_comp_left k (zero π' hz) ι'
  rcases isZero_or_isZero_of_directSum k S e with hzero | hzero
  · refine Or.inl fun x hx => ?_
    refine isZero_id_of_unit_retract k (a := e.inv ≫ S.π₂) (b := S.ι₂ ≫ e.hom) ?_ fun f =>
      hPQ.isZero_of_left f hx (hPQ.act_right x hq)
    exact α_ _ _ _ ≪≫ whiskerLeftIso e.inv ((α_ _ _ _).symm ≪≫
      whiskerRightIso (isoOfIsZeroLeft S (key S.ι₂ S.π₂ hzero S.ι₁ S.π₁)) _ ≪≫ λ_ _) ≪≫ e.counit
  · refine Or.inr fun x hx => ?_
    refine isZero_id_of_unit_retract k (a := e.inv ≫ S.π₁) (b := S.ι₁ ≫ e.hom) ?_ fun f =>
      hPQ.isZero_of_right f hx (hPQ.act_left x hp)
    exact α_ _ _ _ ≪≫ whiskerLeftIso e.inv ((α_ _ _ _).symm ≪≫
      whiskerRightIso (isoOfIsZeroRight S (key S.ι₁ S.π₁ hzero S.ι₂ S.π₂)) _ ≪≫ λ_ _) ≪≫ e.counit

/-- The regular module 2-category of a fusion 2-category is indecomposable. -/
theorem isIndecomposable_regular (h : IsFusionTwoCategory k MC) :
    (ModuleTwoCategory.regular MC).IsIndecomposable :=
  have := h.simple_unit
  isIndecomposable_regular_of_simple k

end HigherFusion
