import Canon.Hopf.LMinus
import Canon.Lemmas.Hopf.ModuleCoend
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.TensorCat.DualCoendAntipode

/-!
# The antipode of the coend `∫ X ⊗ X∨` of the modules of a quasitriangular Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field, with a universal R-matrix `R`.  The
coend `F = ∫ X ⊗ X∨` of its finite-dimensional modules is the dual space of `A`, the leg at `X`
being the matrix coefficients of `X`.  The antipode of the braided Hopf algebra `F`, which lets the
two strands of `X ⊗ X∨` cross and turns the strand `X` round to `X∨∨`, is the transpose of the map
`x ↦ u⁻¹ ∑ S(R''ᵢ) S(x) R'ᵢ` of `A`, where `u` is the Drinfeld element of `R = ∑ R'ᵢ ⊗ R''ᵢ`.

## Main results

* `Hopf.FDRep.leftDualLoop_braiding_inv_apply`: the loop `X ⟶ X∨∨` through the inverse braiding is
  the action of `u⁻¹`.
* `Hopf.FDRep.antipode_apply_eq`: the antipode of the coend is the transpose of
  `Hopf.dualBraidedAntipode R`.
* `Hopf.FDRep.comp_antipode_eq_self_iff`: the morphisms `𝟙 ⟶ F` that it fixes.
-/

namespace Hopf.FDRep

universe u v

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TensorCat

attribute [local instance] rigidCategory

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

section Loop

variable [Fact (Function.Bijective (antipode k (A := A)))]

/-- The evaluation of `X ⊗ X∨` after the action of a two-tensor `∑ r ⊗ S s` is the action of
`∑ s r`. -/
theorem evaluation_tensorAction_lTensor_antipode (X : FDRep k A) (T : A ⊗[k] A) (x : X.V)
    (φ : Module.Dual k X.V) :
    (ε_ (ᘁX : FDRep k A) X).1
        (tensorAction X (ᘁX : FDRep k A) ((antipode k).lTensor A T) (x ⊗ₜ[k] φ)) =
      φ (X.ρ (LinearMap.mul' k A (TensorProduct.comm k A A T)) x) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul r s =>
    refine (inverseDualAction_antipode X s φ (X.ρ r x)).trans ?_
    rw [← Module.End.mul_apply, ← map_mul]
    rfl
  | add T T' h h' => simp only [map_add, LinearMap.add_apply, h, h']

/-- The loop `X ⟶ X∨∨` through the inverse braiding is the action of the inverse of the Drinfeld
element. -/
theorem leftDualLoop_braiding_inv_apply (hR : IsUniversalRMatrix k R) (X : FDRep k A) (x : X.V)
    (φ : Module.Dual k X.V) :
    letI := braidedCategory hR
    (show Module.Dual k (Module.Dual k X.V) from
      (leftDualLoop X (β_ X (ᘁX : FDRep k A)).inv).1 x) φ =
        φ (X.ρ (Ring.inverse (drinfeldElement k R)) x) := by
  let _ := braidedCategory hR
  have h1 : Ring.inverse R =
      (antipode k).lTensor A ((antipode k ∘ₗ antipode k).rTensor A R) := by
    rw [hR.inverse_eq_antipode_rTensor]
    conv_lhs => rw [← hR.map_antipode]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map,
      LinearMap.lTensor_comp_rTensor]
  refine (congrArg (fun f => f.1 (φ ⊗ₜ[k] x))
    (whiskerLeft_leftDualLoop_comp_evaluation X (β_ X (ᘁX : FDRep k A)).inv)).trans ?_
  change (ε_ (ᘁX : FDRep k A) X).1
    (tensorAction X (ᘁX : FDRep k A) (Ring.inverse R) (x ⊗ₜ[k] φ)) = _
  rw [h1, evaluation_tensorAction_lTensor_antipode, hR.inverse_drinfeldElement]
  rfl

end Loop

variable [Module.Finite k A] {F : FDRep k A} {i : ∀ X : FDRep k A, X ⊗ (ᘁX : FDRep k A) ⟶ F}
  {e : F.V ≃ₗ[k] Module.Dual k A}

/-- The matrix coefficients of the tangle of the antipode. -/
theorem matrixCoeff_comp_dualCoendAntipodeTangle (hR : IsUniversalRMatrix k R) (X : FDRep k A) :
    letI := braidedCategory hR
    matrixCoeff (ᘁX : FDRep k A).ρ ∘ₗ (dualCoendAntipodeTangle X).1 =
      (dualBraidedAntipode R).dualMap ∘ₗ matrixCoeff X.ρ := by
  let _ := braidedCategory hR
  let S' : A ≃ₗ[k] A := (antipodeEquiv (k := k) (A := A)).symm
  have h1 : ∀ b : A, S' b * Ring.inverse (drinfeldElement k R) =
      Ring.inverse (drinfeldElement k R) * antipode k b := fun b => by
    obtain ⟨b, rfl⟩ := hR.antipode_bijective.2 b
    rw [show S' (antipode k b) = b from (antipodeEquiv (k := k) (A := A)).symm_apply_apply b,
      hR.antipode_antipode_eq, ← hR.inverse_drinfeldElement, mul_assoc, ← mul_assoc,
      Ring.inverse_mul_cancel _ hR.isUnit_drinfeldElement, one_mul]
  refine TensorProduct.ext' fun x (φ : Module.Dual k X.V) => LinearMap.ext fun b => ?_
  let f : A ⊗[k] A →ₗ[k] k := LinearMap.applyₗ b ∘ₗ matrixCoeff (ᘁX : FDRep k A).ρ ∘ₗ
    (leftDualLoop X (β_ X (ᘁX : FDRep k A)).inv).1.lTensor (Module.Dual k X.V) ∘ₗ
      (TensorProduct.comm k X.V (Module.Dual k X.V)).toLinearMap ∘ₗ
        LinearMap.applyₗ (x ⊗ₜ[k] φ) ∘ₗ (tensorAction X (ᘁX : FDRep k A)).toLinearMap
  let g : A ⊗[k] A →ₗ[k] k := φ ∘ₗ LinearMap.applyₗ x ∘ₗ X.ρ.toLinearMap ∘ₗ
    LinearMap.mulLeft k (Ring.inverse (drinfeldElement k R)) ∘ₗ LinearMap.mul' k A ∘ₗ
      (antipode k).rTensor A ∘ₗ LinearMap.mulLeft k (b ⊗ₜ[k] (1 : A)) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap
  have key : f = g := TensorProduct.ext' fun r s => by
    have h2 : (ᘁX : FDRep k A).ρ b ((ᘁX : FDRep k A).ρ s φ) = φ ∘ₗ X.ρ (S' (b * s)) :=
      (LinearMap.congr_fun (map_mul (ᘁX : FDRep k A).ρ b s) φ).symm
    refine (leftDualLoop_braiding_inv_apply hR X (X.ρ r x) _).trans
      ((LinearMap.congr_fun h2 _).trans ?_)
    change φ ((X.ρ (S' (b * s)) * X.ρ (Ring.inverse (drinfeldElement k R)) * X.ρ r) x) =
      φ (X.ρ (Ring.inverse (drinfeldElement k R) * LinearMap.mul' k A
        ((antipode k).rTensor A ((b ⊗ₜ[k] 1) * (s ⊗ₜ[k] r)))) x)
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      ← map_mul, ← map_mul, h1, one_mul, mul_assoc]
  exact LinearMap.congr_fun key R

/-- **The antipode of the coend of the modules.**  Under an identification of the coend with the
dual space of `A`, the antipode is the transpose of `Hopf.dualBraidedAntipode`. -/
theorem antipode_apply_eq (hR : IsUniversalRMatrix k R)
    (he : ∀ X z, e ((i X).1 z) = matrixCoeff X.ρ z) {γ : F ⟶ F}
    (hγ : letI := braidedCategory hR; IsDualCoendAntipode (𝟭 (FDRep k A)) F i γ) (a : F.V) :
    e (γ.1 a) = e a ∘ₗ dualBraidedAntipode R := by
  let _ := braidedCategory hR
  obtain ⟨z, rfl⟩ : ∃ z, (i (regularModule k A)).1 z = a := ⟨_, exists_leg_eq he a⟩
  have h1 : γ.1 ((i (regularModule k A)).1 z) = (i (ᘁ(regularModule k A) : FDRep k A)).1
      ((dualCoendAntipodeTangle (regularModule k A)).1 z) :=
    LinearMap.congr_fun (congrArg Subtype.val (hγ.2 (regularModule k A))) z
  rw [h1, he, he]
  exact LinearMap.congr_fun (matrixCoeff_comp_dualCoendAntipodeTangle hR _) z

/-- The antipode of the coend fixes a morphism `𝟙 ⟶ F` exactly when `Hopf.dualBraidedAntipode`
fixes its linear form. -/
theorem comp_antipode_eq_self_iff (hR : IsUniversalRMatrix k R)
    (he : ∀ X z, e ((i X).1 z) = matrixCoeff X.ρ z) {γ : F ⟶ F}
    (hγ : letI := braidedCategory hR; IsDualCoendAntipode (𝟭 (FDRep k A)) F i γ)
    (Λ : 𝟙_ (FDRep k A) ⟶ F) :
    Λ ≫ γ = Λ ↔ e (Λ.1 (1 : k)) ∘ₗ dualBraidedAntipode R = e (Λ.1 (1 : k)) := by
  rw [← antipode_apply_eq hR he hγ, e.injective.eq_iff]
  exact ⟨fun h => LinearMap.congr_fun (congrArg Subtype.val h) (1 : k),
    fun h => hom_ext (LinearMap.ext_ring h)⟩

end Hopf.FDRep
