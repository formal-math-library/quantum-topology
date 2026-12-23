/-
Two central structures with the same functor and unit and different comultiplications.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso
import Canon.Lemmas.CategoryTheory.CentralMonad.ScaledLegs

/-!
# The comultiplication is not determined by the functor and the unit

For the representations of the group of order two over `ℚ` the legs scaled by two away from the
image of the unit give the same endofunctor and unit, and another comultiplication: on the regular
representation the vector `1 - g` tells the two apart.

* `FurtherTheory.CentralHopfMonad.scaled_unit_heq`: the two units agree.
* `FurtherTheory.CentralHopfMonad.scaled_comul_ne`: the two comultiplications differ at the unit
  object.
-/

noncomputable section

namespace FurtherTheory.CentralHopfMonad

open CategoryTheory MonoidalCategory Limits CentralMonad Hopf GroupAlgebraExample

open scoped TensorProduct

attribute [local instance] rigid

/-- Two actions after the comultiplication, on the universal family: the families of the two
actions, one after the other. -/
theorem u_δ_tensorHom {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {Z : Centralizer C} (s : Z.Structure) {V W : C} (r : (Z.cowedge V).pt ⟶ V)
    (r' : (Z.cowedge W).pt ⟶ W) (X : C) :
    braidingOfAction Z.conjCoend (s.δ V W ≫ (r ⊗ₘ r')) X =
      (α_ V W X).hom ≫ V ◁ braidingOfAction Z.conjCoend r' X ≫ (α_ V X W).inv ≫
        braidingOfAction Z.conjCoend r X ▷ W ≫ (α_ X V W).hom := by
  rw [← comulFamily_comp Z.conjCoend r r' X]
  change (Z.conjCoend (V ⊗ W)).u X ≫ X ◁ (s.δ V W ≫ (r ⊗ₘ r')) = _
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
  exact congrArg (· ≫ _) (s.u_δ V W X)

/-- The inverse scaling followed by the action of a half-braiding is half the sum of that action
and of the action of the flip. -/
theorem scale_inv_centerAction (M : Center R) :
    ((scale sample M.1).inv ≫ sample.centerAction M).unmop =
      (2⁻¹ : ℚ) • ((sample.centerAction M).unmop + (retraction sample M.1).unmop) := by
  have h : projection sample M.1 ≫ sample.centerAction M = retraction sample M.1 := by
    rw [projection, Category.assoc, sample.centerAction_eq]
    erw [ι_actionOfBraiding sample.conjCoend M.2]
    exact Category.comp_id _
  have h' : (projection sample M.1).unmop ≫ (sample.centerAction M).unmop =
      (retraction sample M.1).unmop := congrArg Quiver.Hom.unmop h
  change (scale sample M.1).inv.unmop ≫ (sample.centerAction M).unmop = _
  rw [scale_inv_unmop, Linear.smul_comp, Preadditive.add_comp, Category.id_comp, h']

/-- An action seen through the scaling, on the universal family: half the sum of the half-braiding
and the flip. -/
theorem braiding_scale_inv_centerAction (M : Center R) (Y : R) :
    (braidingOfAction sample.conjCoend
        ((scale sample M.1).inv ≫ sample.centerAction M) Y).unmop =
      (2⁻¹ : ℚ) • ((M.2.β Y).hom.unmop + (GroupAlgebraExample.flip M.1 Y).hom.unmop) := by
  have e₁ : ((sample.conjCoend M.1).u Y).unmop ≫ (sample.centerAction M).unmop ▷ Y.unmop =
      (M.2.β Y).hom.unmop := by
    have e := u_actionOfBraiding sample.conjCoend M.2 Y
    rw [← sample.centerAction_eq M] at e
    exact congrArg Quiver.Hom.unmop e
  have e₂ : ((sample.conjCoend M.1).u Y).unmop ≫ (retraction sample M.1).unmop ▷ Y.unmop =
      (GroupAlgebraExample.flip M.1 Y).hom.unmop := by
    have e := u_actionOfBraiding sample.conjCoend (flipCenter M.1).2 Y
    rw [← sample.centerAction_eq (flipCenter M.1)] at e
    exact congrArg Quiver.Hom.unmop e
  change ((sample.conjCoend M.1).u Y).unmop ≫
    ((scale sample M.1).inv ≫ sample.centerAction M).unmop ▷ Y.unmop = _
  rw [scale_inv_centerAction, MonoidalLinear.smul_whiskerRight,
    MonoidalPreadditive.add_whiskerRight, Linear.comp_smul, Preadditive.comp_add, ← e₁, ← e₂]

/-- The units of the two structures agree, as the scaling fixes the image of the unit. -/
theorem scaled_unit_heq (s : sample.Structure)
    (s' : (sample.transport (scale sample)).Structure)
    (hF : sample.functor = (sample.transport (scale sample)).functor) : HEq s.η s'.η := by
  have cast_app : ∀ {F F' : R ⥤ R} (e : F = F') (α : 𝟭 R ⟶ F) (β : 𝟭 R ⟶ F'),
      (∀ V, HEq (α.app V) (β.app V)) → HEq α β := by
    intro F F' e α β h
    subst e
    exact heq_of_eq (NatTrans.ext (funext fun V => eq_of_heq (h V)))
  refine cast_app hF _ _ fun V => heq_of_eq ?_
  rw [s.η_eq, s'.η_eq]
  have hι : (sample.transport (scale sample)).ι V (𝟙_ R) =
      sample.ι V (𝟙_ R) ≫ (scale sample V).hom := rfl
  rw [hι]
  have h := unit_scale sample V
  rw [← sample.inclusion_eq V] at h
  simp only [Category.assoc] at h
  exact h.symm

/-- A vector that one map sends to zero and another to the negated exchange, with the composite of
the first taken twice equal to half the sum of that of the second taken twice and of the
exchange, is zero. -/
theorem eq_zero_of_half_sum {V : Type*} [AddCommGroup V] [Module ℚ V] (x : V)
    (b c : V ⊗[ℚ] ℚ →ₗ[ℚ] ℚ ⊗[ℚ] V) (hb : b (x ⊗ₜ[ℚ] (1 : ℚ)) = 0)
    (hc : c (x ⊗ₜ[ℚ] (1 : ℚ)) = -((1 : ℚ) ⊗ₜ[ℚ] x))
    (h : (TensorProduct.assoc ℚ ℚ ℚ V).symm
        (TensorProduct.map LinearMap.id b ((TensorProduct.assoc ℚ ℚ V ℚ)
          (TensorProduct.map b LinearMap.id ((x ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))))) =
      (2⁻¹ : ℚ) • ((TensorProduct.assoc ℚ ℚ ℚ V).symm
        (TensorProduct.map LinearMap.id c ((TensorProduct.assoc ℚ ℚ V ℚ)
          (TensorProduct.map c LinearMap.id ((x ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ))))) +
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] x)) :
    x = 0 := by
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, hb, hc, TensorProduct.zero_tmul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_zero, map_neg, neg_neg,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul] at h
  rw [smul_add, ← add_smul, show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, one_smul] at h
  have h' := congrArg ((TensorProduct.lid ℚ V).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lid ℚ ℚ).toLinearMap LinearMap.id) h.symm
  simpa using h'

/-- The comultiplications of the two structures differ at the unit object. -/
theorem scaled_comul_ne (s : sample.Structure)
    (s' : (sample.transport (scale sample)).Structure) :
    s'.δ (𝟙_ R) (𝟙_ R) ≠ s.δ (𝟙_ R) (𝟙_ R) := by
  intro hδ
  have ht : (sample.transport (scale sample)).centerAction (signUnit ⊗ signUnit) =
      s'.δ (𝟙_ R) (𝟙_ R) ≫ ((sample.transport (scale sample)).centerAction signUnit ⊗ₘ
        (sample.transport (scale sample)).centerAction signUnit) := by
    rw [s'.δ_eq, Centralizer.centerAction_eq, Centralizer.centerAction_eq]
    exact actionOfBraiding_tensor _ signUnit signUnit _ (fun X => u_comul _ _ _ X)
  rw [Centralizer.centerAction_transport, Centralizer.centerAction_transport, hδ] at ht
  have key := (congrArg (fun f => braidingOfAction sample.conjCoend f regular) ht).trans
    (u_δ_tensorHom s _ _ regular)
  have hL := braiding_scale_inv_centerAction (signUnit ⊗ signUnit) regular
  have hb := braiding_scale_inv_centerAction signUnit regular
  have h := (congrArg Quiver.Hom.unmop key).symm.trans hL
  let b : regular.unmop ⊗ 𝟙_ (FDRep ℚ H) ⟶ 𝟙_ (FDRep ℚ H) ⊗ regular.unmop :=
    (braidingOfAction sample.conjCoend
      ((scale sample (𝟙_ R)).inv ≫ sample.centerAction signUnit) regular).unmop
  let x : regular.unmop.V :=
    FDRep.regCoordEquiv ℚ H 1 - FDRep.regCoordEquiv ℚ H gen
  have hgen : (FDRep.regCoord ℚ H).ρ gen x = -x := by
    rw [show x = FDRep.regCoordEquiv ℚ H 1 - FDRep.regCoordEquiv ℚ H gen from rfl, map_sub,
      FDRep.regCoord_apply, FDRep.regCoord_apply, mul_one, gen_mul_gen, neg_sub]
  have hx : b.1 (x ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
    refine (congrArg (fun f : regular.unmop ⊗ 𝟙_ (FDRep ℚ H) ⟶ 𝟙_ (FDRep ℚ H) ⊗ regular.unmop =>
      f.1 (x ⊗ₜ[ℚ] (1 : ℚ))) hb).trans ?_
    change (2⁻¹ : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (FDRep.regCoord ℚ H).ρ gen ((1 : ℚ) • x) +
      (1 : ℚ) ⊗ₜ[ℚ] x) = 0
    rw [one_smul, hgen, TensorProduct.tmul_neg, neg_add_cancel, smul_zero]
  have h' := congrArg (fun f : regular.unmop ⊗ (𝟙_ (FDRep ℚ H) ⊗ 𝟙_ (FDRep ℚ H)) ⟶
      (𝟙_ (FDRep ℚ H) ⊗ 𝟙_ (FDRep ℚ H)) ⊗ regular.unmop =>
    f.1 (x ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) h
  let bSign : regular.unmop ⊗ 𝟙_ (FDRep ℚ H) ⟶ 𝟙_ (FDRep ℚ H) ⊗ regular.unmop :=
    (signUnit.2.β regular).hom.unmop
  have hs : bSign.1 (x ⊗ₜ[ℚ] (1 : ℚ)) = -((1 : ℚ) ⊗ₜ[ℚ] x) := by
    change (1 : ℚ) ⊗ₜ[ℚ] (FDRep.regCoord ℚ H).ρ gen ((1 : ℚ) • x) = _
    rw [one_smul, hgen, TensorProduct.tmul_neg]
  have h1 : x = 0 := eq_zero_of_half_sum (V := regular.unmop.V) x b.1 bSign.1 hx hs h'
  have h2 := congrArg (fun y : H => y.coeff 1)
    ((FDRep.regCoordEquiv ℚ H).injective (sub_eq_zero.mp h1))
  simp [gen, MonoidAlgebra.one_def] at h2

end FurtherTheory.CentralHopfMonad

end
