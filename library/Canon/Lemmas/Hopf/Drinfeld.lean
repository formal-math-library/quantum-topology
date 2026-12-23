/-
The Drinfeld element of a quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Antipode
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The Drinfeld element

For a universal R-matrix `R = ∑ α ⊗ β` of a Hopf algebra `A`, the Drinfeld element is
`u = ∑ S(β) α` (`Hopf.drinfeldElement`). This file proves Drinfeld's identities for it.

* `Hopf.antipode_antipode_mul_drinfeldMap`,
  `Hopf.IsUniversalRMatrix.antipode_antipode_mul_drinfeldElement`:
  `S²(x) u = u x` for every `x`; only `R Δ(x) = Δᵒᵖ(x) R` is used.
* `Hopf.IsUniversalRMatrix.isUnit_drinfeldElement`: `u` is invertible, with inverse
  `∑ β S²(α)` (`Hopf.drinfeldInvMap`); hence `S²(x) = u x u⁻¹`
  (`Hopf.IsUniversalRMatrix.antipode_antipode_eq`) and the antipode is bijective
  (`Hopf.IsUniversalRMatrix.antipode_bijective`).
* `Hopf.IsUniversalRMatrix.counit_drinfeldElement`: `ε(u) = 1`.
* `Hopf.IsUniversalRMatrix.comul_drinfeldElement_mul`: `Δ(u) R₂₁ R = u ⊗ u`.
* `Hopf.IsUniversalRMatrix.drinfeldElement_mul_antipode_central`: `u S(u)` is central.
* `Hopf.IsUniversalRMatrix.isGroupLikeElem_inverse_drinfeldElement_mul_antipode`,
  `Hopf.IsUniversalRMatrix.inverse_drinfeldElement_mul_antipode_conj`: `g = u⁻¹ S(u)` is
  group-like and `S⁴(x) = g⁻¹ x g`.
-/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

variable (k) in
/-- The linear map `α ⊗ β ↦ S(β) α`, whose value at a universal R-matrix is the Drinfeld
element. -/
noncomputable def drinfeldMap : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ (antipode k).lTensor A

/-- The Drinfeld map on pure tensors. -/
@[simp]
theorem drinfeldMap_tmul (a b : A) : drinfeldMap k (a ⊗ₜ[k] b) = antipode k b * a := by
  simp [drinfeldMap]

/-- The Drinfeld element is the Drinfeld map evaluated at `R`. -/
theorem drinfeldElement_eq (R : A ⊗[k] A) : drinfeldElement k R = drinfeldMap k R := rfl

variable (k) in
/-- The linear map `α ⊗ β ↦ (y ↦ S(β) y α)`. -/
noncomputable def antipodeSandwich : A ⊗[k] A →ₗ[k] A →ₗ[k] A :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun s t => LinearMap.mulLeft k (antipode k t) ∘ₗ LinearMap.mulRight k s)
      (by intros; ext; simp [mul_add])
      (by intros; ext; simp)
      (by intros; ext; simp [add_mul])
      (by intros; ext; simp))

/-- The sandwich map on pure tensors. -/
@[simp]
theorem antipodeSandwich_tmul (a b y : A) :
    antipodeSandwich k (a ⊗ₜ[k] b) y = antipode k b * y * a := by
  simp [antipodeSandwich, mul_assoc]

/-- Sandwiching the unit gives the Drinfeld map. -/
theorem antipodeSandwich_one (X : A ⊗[k] A) : antipodeSandwich k X 1 = drinfeldMap k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- `U(X Y) = Σ S(Y₂) U(X) Y₁`. -/
theorem drinfeldMap_mul (X Y : A ⊗[k] A) :
    drinfeldMap k (X * Y) = antipodeSandwich k Y (drinfeldMap k X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]

/-- `U(τ X) = Σ S(X₁) X₂`. -/
theorem drinfeldMap_comm (X : A ⊗[k] A) :
    drinfeldMap k (TensorProduct.comm k A A X) = LinearMap.mul' k A ((antipode k).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- `U(τ Δ(a)) = ε(a)`. -/
theorem drinfeldMap_comm_comul (a : A) :
    drinfeldMap k (TensorProduct.comm k A A (Coalgebra.comul (R := k) a)) =
      algebraMap k A (Coalgebra.counit a) := by
  rw [drinfeldMap_comm, mul_antipode_rTensor_comul_apply]

/-- The antipode fixes scalars. -/
theorem antipode_algebraMap (r : k) : antipode k (algebraMap k A r) = algebraMap k A r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

/-- **Drinfeld**: `S²(x) u = u x` for the Drinfeld element `u` of any `R` with
`R Δ(x) = Δᵒᵖ(x) R`. -/
theorem antipode_antipode_mul_drinfeldMap {R : A ⊗[k] A}
    (hR : ∀ x : A, R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R) (x : A) :
    antipode k (antipode k x) * drinfeldMap k R = drinfeldMap k R * x := by
  -- the trilinear form `X ⊗ c ↦ S(S c) * U(X)`
  let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A :=
    LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
      TensorProduct.map (drinfeldMap k) (antipode k ∘ₗ antipode k)
  have hF : ∀ (X : A ⊗[k] A) (c : A),
      F (X ⊗ₜ[k] c) = antipode k (antipode k c) * drinfeldMap k X := by
    intro X c; simp [F]
  have key : (LinearMap.mulLeft k R ∘ₗ Coalgebra.comul (R := k) (A := A)) =
      (LinearMap.mulRight k R ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
        Coalgebra.comul (R := k) (A := A)) := by
    ext a; simpa using hR a
  -- the side `Δᵒᵖ(x) R`
  have h1 : ∀ Y : A ⊗[k] A,
      F ((LinearMap.mulRight k R ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
        Coalgebra.comul (R := k) (A := A)).rTensor A Y) =
      antipode k (antipode k (TensorProduct.lid k A
        ((Coalgebra.counit (R := k) (A := A)).rTensor A Y))) * drinfeldMap k R := by
    intro Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply, hF,
        LinearEquiv.coe_coe, drinfeldMap_mul, drinfeldMap_comm_comul, TensorProduct.lid_tmul]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, antipodeSandwich_one]
      simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_mul]
  -- the side `R Δ(x)`: the trilinear form `X ⊗ c ↦ S(S c) * (Σ S(X₂) u X₁)`
  let G : (A ⊗[k] A) ⊗[k] A →ₗ[k] A :=
    LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
      TensorProduct.map ((antipodeSandwich k).flip (drinfeldMap k R)) (antipode k ∘ₗ antipode k)
  have hG : ∀ (X : A ⊗[k] A) (c : A),
      G (X ⊗ₜ[k] c) = antipode k (antipode k c) * antipodeSandwich k X (drinfeldMap k R) := by
    intro X c; simp [G]
  have h3 : ∀ Y : A ⊗[k] A,
      F ((LinearMap.mulLeft k R ∘ₗ Coalgebra.comul (R := k) (A := A)).rTensor A Y) =
        G ((Coalgebra.comul (R := k) (A := A)).rTensor A Y) := by
    intro Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply, hF, hG,
        drinfeldMap_mul]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h4 : ∀ (p : A) (Z : A ⊗[k] A),
      G ((TensorProduct.assoc k A A A).symm (p ⊗ₜ[k] Z)) =
        antipode k (LinearMap.mul' k A ((antipode k).lTensor A Z)) * (drinfeldMap k R * p) := by
    intro p Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul q c =>
      simp only [TensorProduct.assoc_symm_tmul, hG, antipodeSandwich_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, antipode_mul_antidistrib, mul_assoc]
    | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂, add_mul]
  have h5 : ∀ Y : A ⊗[k] A,
      G ((TensorProduct.assoc k A A A).symm ((Coalgebra.comul (R := k) (A := A)).lTensor A Y)) =
        drinfeldMap k R *
          TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := A)).lTensor A Y) := by
    intro Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul p y =>
      simp only [LinearMap.lTensor_tmul, h4, mul_antipode_lTensor_comul_apply, antipode_algebraMap,
        TensorProduct.rid_tmul]
      rw [Algebra.algebraMap_eq_smul_one]
      simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
  have e1 := h1 (Coalgebra.comul (R := k) x)
  have e2 := h3 (Coalgebra.comul (R := k) x)
  have e3 := h5 (Coalgebra.comul (R := k) x)
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at e1
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul,
    Coalgebra.coassoc_symm_apply] at e3
  rw [← e1, ← key, e2, e3]

/-- **Drinfeld**: `S²(x) u = u x` for the Drinfeld element `u` of a universal R-matrix. -/
theorem IsUniversalRMatrix.antipode_antipode_mul_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (x : A) :
    antipode k (antipode k x) * drinfeldElement k R = drinfeldElement k R * x :=
  antipode_antipode_mul_drinfeldMap hR.mul_comul x

/-! ### Invertibility -/

variable (k) in
/-- The linear map `α ⊗ β ↦ β S²(α)`, whose value at a universal R-matrix is the inverse of the
Drinfeld element. -/
noncomputable def drinfeldInvMap : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
    (antipode k ∘ₗ antipode k).rTensor A

/-- The inverse Drinfeld map on pure tensors. -/
@[simp]
theorem drinfeldInvMap_tmul (a b : A) :
    drinfeldInvMap k (a ⊗ₜ[k] b) = b * antipode k (antipode k a) := by
  simp [drinfeldInvMap]

/-- `u (∑ β S²(α)) = 1` for a universal R-matrix `R = ∑ α ⊗ β` with Drinfeld element `u`. -/
theorem IsUniversalRMatrix.drinfeldMap_mul_drinfeldInvMap {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : drinfeldMap k R * drinfeldInvMap k R = 1 := by
  have h1 : ∀ X : A ⊗[k] A,
      antipodeSandwich k ((antipode k).rTensor A (TensorProduct.map (antipode k) (antipode k) X))
        (drinfeldMap k R) = drinfeldMap k R * drinfeldInvMap k X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, antipodeSandwich_tmul,
        drinfeldInvMap_tmul, antipode_antipode_mul_drinfeldMap hR.mul_comul, mul_assoc]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  rw [← h1 R, hR.map_antipode, ← drinfeldMap_mul, hR.mul_antipode_rTensor,
    Algebra.TensorProduct.one_def, drinfeldMap_tmul, antipode_one, one_mul]

/-- `(∑ β S²(α)) u = 1` for a universal R-matrix `R = ∑ α ⊗ β` with Drinfeld element `u`. -/
theorem IsUniversalRMatrix.drinfeldInvMap_mul_drinfeldMap {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : drinfeldInvMap k R * drinfeldMap k R = 1 := by
  have h1 := hR.drinfeldMap_mul_drinfeldInvMap
  have h2 : antipode k (antipode k (drinfeldInvMap k R)) * drinfeldMap k R = 1 := by
    rw [antipode_antipode_mul_drinfeldMap hR.mul_comul, h1]
  have h3 : antipode k (antipode k (drinfeldInvMap k R)) = drinfeldInvMap k R := by
    calc antipode k (antipode k (drinfeldInvMap k R))
        = antipode k (antipode k (drinfeldInvMap k R)) *
            (drinfeldMap k R * drinfeldInvMap k R) := by rw [h1, mul_one]
      _ = drinfeldInvMap k R := by rw [← mul_assoc, h2, one_mul]
  rw [← h3]; exact h2

/-- **Drinfeld**: the Drinfeld element of a universal R-matrix is invertible. -/
theorem IsUniversalRMatrix.isUnit_drinfeldElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsUnit (drinfeldElement k R) :=
  isUnit_iff_exists.mpr
    ⟨drinfeldInvMap k R, hR.drinfeldMap_mul_drinfeldInvMap, hR.drinfeldInvMap_mul_drinfeldMap⟩

/-- **Drinfeld**: `S²(x) = u x u⁻¹`, with `u⁻¹ = ∑ β S²(α)`. -/
theorem IsUniversalRMatrix.antipode_antipode_eq {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (x : A) :
    antipode k (antipode k x) = drinfeldElement k R * x * drinfeldInvMap k R := by
  rw [← hR.antipode_antipode_mul_drinfeldElement, mul_assoc, drinfeldElement_eq,
    hR.drinfeldMap_mul_drinfeldInvMap, mul_one]

/-- The antipode of a Hopf algebra with a universal R-matrix is bijective. -/
theorem IsUniversalRMatrix.antipode_bijective {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Function.Bijective (antipode k (A := A)) := by
  have hinv : ∀ x : A, antipode k (antipode k (drinfeldInvMap k R * x * drinfeldMap k R)) = x := by
    intro x
    rw [hR.antipode_antipode_eq, drinfeldElement_eq, ← mul_assoc, ← mul_assoc,
      hR.drinfeldMap_mul_drinfeldInvMap, one_mul, mul_assoc, hR.drinfeldMap_mul_drinfeldInvMap,
      mul_one]
  have hinj : Function.Injective (antipode k (A := A)) := by
    intro x y hxy
    have h := congrArg (fun z => drinfeldInvMap k R * antipode k z * drinfeldMap k R) hxy
    simp only [hR.antipode_antipode_eq, drinfeldElement_eq] at h
    simpa [mul_assoc, hR.drinfeldInvMap_mul_drinfeldMap,
      ← mul_assoc (drinfeldInvMap k R) (drinfeldMap k R), one_mul] using h
  exact ⟨hinj, fun x => ⟨_, hinv x⟩⟩

/-! ### The counit of the Drinfeld element -/

/-- `ε(∑ S(X₂) X₁) = ε((id ⊗ ε)(X))`. -/
theorem counit_drinfeldMap (X : A ⊗[k] A) :
    Coalgebra.counit (R := k) (drinfeldMap k X) =
      Coalgebra.counit (R := k) (counitRight k A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `ε(u) = 1` for the Drinfeld element `u` of a universal R-matrix. -/
theorem IsUniversalRMatrix.counit_drinfeldElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Coalgebra.counit (R := k) (drinfeldElement k R) = 1 := by
  rw [drinfeldElement_eq, counit_drinfeldMap, hR.counitRight_eq_one, Bialgebra.counit_one]

/-! ### The coproduct of the Drinfeld element -/

variable (k A) in
/-- The linear map `(a ⊗ b) ⊗ c ↦ a ⊗ S(b) c`. -/
noncomputable def antipodeMulSnd : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (LinearMap.mul' k A ∘ₗ (antipode k).rTensor A).lTensor A ∘ₗ
    (TensorProduct.assoc k A A A).toLinearMap

/-- `antipodeMulSnd` on a pure tensor. -/
@[simp] theorem antipodeMulSnd_tmul (a b c : A) :
    antipodeMulSnd k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = a ⊗ₜ[k] (antipode k b * c) := rfl

/-- `(id ⊗ μ (S ⊗ id) Δ)(X) = (id ⊗ ε)(X) ⊗ 1`, by the antipode axiom. -/
theorem antipodeMulSnd_assoc_symm_lTensor_comul (X : A ⊗[k] A) :
    antipodeMulSnd k A ((TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A X)) = counitRight k A X ⊗ₜ[k] (1 : A) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_tmul]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, antipodeMulSnd, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      mul_antipode_rTensor_comul_apply, counitRight_tmul]
    rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']

/-- `∑ α α' ⊗ S(β') β = 1 ⊗ 1` for a universal R-matrix `R = ∑ α ⊗ β = ∑ α' ⊗ β'`. -/
theorem IsUniversalRMatrix.antipodeMulSnd_leg13_mul_leg12 {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : antipodeMulSnd k A (leg13 k R * leg12 k R) = 1 := by
  rw [← hR.comul_snd, antipodeMulSnd_assoc_symm_lTensor_comul, hR.counitRight_eq_one,
    Algebra.TensorProduct.one_def]

variable (k) in
/-- The linear map `c ⊗ d ↦ S(d) w ⊗ c`. -/
noncomputable def antipodeMulComm (w : A) : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (TensorProduct.comm k A A).toLinearMap ∘ₗ (LinearMap.mulRight k w ∘ₗ antipode k).lTensor A

/-- `antipodeMulComm` on a pure tensor. -/
@[simp] theorem antipodeMulComm_tmul (w c d : A) :
    antipodeMulComm k w (c ⊗ₜ[k] d) = (antipode k d * w) ⊗ₜ[k] c := by
  simp [antipodeMulComm]

/-- If `S²(x) w = w x` for all `x`, then `(∑ S(Y₂) w ⊗ Y₁) (∑ X₂ ⊗ X₁)` is the image of
`∑ Y₁ X₁ ⊗ S(X₂) Y₂` under `c ⊗ d ↦ S(d) w ⊗ c`. -/
theorem antipodeMulComm_mul_comm {w : A}
    (hw : ∀ x : A, antipode k (antipode k x) * w = w * x) (X Y : A ⊗[k] A) :
    antipodeMulComm k w Y * TensorProduct.comm k A A X =
      antipodeMulComm k w (antipodeMulSnd k A (leg13 k Y * leg12 k X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [leg13_tmul, leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        antipodeMulSnd_tmul, antipodeMulComm_tmul, TensorProduct.comm_tmul,
        antipode_mul_antidistrib, mul_assoc, hw]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]

/-- `(∑ S(β) u ⊗ α) R₂₁ = u ⊗ 1` for a universal R-matrix `R = ∑ α ⊗ β` with Drinfeld element
`u`. -/
theorem IsUniversalRMatrix.antipodeMulComm_mul_comm {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    antipodeMulComm k (drinfeldMap k R) R * TensorProduct.comm k A A R =
      drinfeldMap k R ⊗ₜ[k] (1 : A) := by
  rw [Hopf.antipodeMulComm_mul_comm (antipode_antipode_mul_drinfeldMap hR.mul_comul),
    hR.antipodeMulSnd_leg13_mul_leg12, Algebra.TensorProduct.one_def, antipodeMulComm_tmul,
    antipode_one, one_mul]

variable (k A) in
/-- The linear map `Z ⊗ t ↦ (S(t) ⊗ 1) Z`. -/
noncomputable def antipodeMulLeft : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift ((LinearMap.mul k (A ⊗[k] A) ∘ₗ
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k).flip)

/-- `antipodeMulLeft` on a pure tensor. -/
@[simp] theorem antipodeMulLeft_tmul (Z : A ⊗[k] A) (t : A) :
    antipodeMulLeft k A (Z ⊗ₜ[k] t) = (antipode k t ⊗ₜ[k] (1 : A)) * Z := by
  simp [antipodeMulLeft]

/-- `∑ S(X₂ Y₂) X₁ ⊗ Y₁ = ∑ S(Y₂) U(X) ⊗ Y₁`. -/
theorem antipodeMulLeft_leg13_mul_leg23 (X Y : A ⊗[k] A) :
    antipodeMulLeft k A (leg13 k X * leg23 k Y) = antipodeMulComm k (drinfeldMap k X) Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [antipodeMulComm_tmul]
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [leg13_tmul, leg23_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        antipodeMulLeft_tmul, drinfeldMap_tmul, antipode_mul_antidistrib, mul_assoc]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, add_mul, mul_add, add_tmul, h₁, h₂]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]

/-- `∑ (S(β) ⊗ 1) Δ(α) = ∑ S(β) u ⊗ α` for a universal R-matrix `R = ∑ α ⊗ β`. -/
theorem IsUniversalRMatrix.antipodeMulLeft_rTensor_comul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    antipodeMulLeft k A ((Coalgebra.comul (R := k) (A := A)).rTensor A R) =
      antipodeMulComm k (drinfeldMap k R) R := by
  rw [hR.comul_fst, antipodeMulLeft_leg13_mul_leg23]

variable (k A) in
/-- The linear map `a ⊗ Z ↦ (S ⊗ S)(τ Z) Δ(a)`, where `τ` is the flip. -/
noncomputable def antipodeCommMulComul : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift ((LinearMap.mul k (A ⊗[k] A) ∘ₗ
    TensorProduct.map (antipode k) (antipode k) ∘ₗ
      (TensorProduct.comm k A A).toLinearMap).flip ∘ₗ Coalgebra.comul)

/-- `antipodeCommMulComul` on a pure tensor. -/
@[simp] theorem antipodeCommMulComul_tmul (a : A) (Z : A ⊗[k] A) :
    antipodeCommMulComul k A (a ⊗ₜ[k] Z) =
      TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A Z) *
        Coalgebra.comul (R := k) a := by
  simp [antipodeCommMulComul]

/-- `Δ(∑ S(X₂) X₁) = ∑ (S ⊗ S)(τ Δ(X₂)) Δ(X₁)`, as the antipode reverses the coproduct. -/
theorem comul_drinfeldMap (X : A ⊗[k] A) :
    Coalgebra.comul (R := k) (drinfeldMap k X) =
      antipodeCommMulComul k A ((Coalgebra.comul (R := k) (A := A)).lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    rw [drinfeldMap_tmul, Bialgebra.comul_mul, comul_antipode, LinearMap.lTensor_tmul,
      antipodeCommMulComul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (k) in
/-- The linear map `a ⊗ b ↦ (1 ⊗ S(b)) M τ(Δ(a))`, where `τ` is the flip. -/
noncomputable def antipodeMulRight (M : A ⊗[k] A) : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift ((LinearMap.mul k (A ⊗[k] A) ∘ₗ
    (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k).flip ∘ₗ
      (LinearMap.mulLeft k M ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul))

/-- `antipodeMulRight` on a pure tensor. -/
@[simp] theorem antipodeMulRight_tmul (M : A ⊗[k] A) (a b : A) :
    antipodeMulRight k M (a ⊗ₜ[k] b) = ((1 : A) ⊗ₜ[k] antipode k b) *
      (M * TensorProduct.comm k A A (Coalgebra.comul (R := k) a)) := by
  simp [antipodeMulRight]

/-- `Δ(x) R₂₁ = R₂₁ Δᵒᵖ(x)` if `R Δ(x) = Δᵒᵖ(x) R`. -/
theorem comul_mul_comm_of_mul_comul {R : A ⊗[k] A} {x : A}
    (hR : R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R) :
    Coalgebra.comul (R := k) x * TensorProduct.comm k A A R =
      TensorProduct.comm k A A R * TensorProduct.comm k A A (Coalgebra.comul (R := k) x) := by
  have h := congrArg (TensorProduct.comm k A A) hR
  rw [comm_mul, comm_mul] at h
  rw [h, TensorProduct.comm_comm]

/-- Moving `R₂₁ R` through `∑ (S(Y₂) ⊗ S(X₂)) Δ(Y₁) Δ(X₁)`. -/
theorem antipodeCommMulComul_assoc_leg13_mul_leg12_mul {R : A ⊗[k] A}
    (hR : ∀ x : A, R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R) (X Y : A ⊗[k] A) :
    antipodeCommMulComul k A (TensorProduct.assoc k A A A (leg13 k Y * leg12 k X)) *
        (TensorProduct.comm k A A R * R) =
      antipodeMulRight k (antipodeMulLeft k A ((Coalgebra.comul (R := k) (A := A)).rTensor A Y) *
        TensorProduct.comm k A A R) X * R := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [antipodeMulRight_tmul]
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      have h : Coalgebra.comul (R := k) a * (TensorProduct.comm k A A R * R) =
          TensorProduct.comm k A A R *
            (TensorProduct.comm k A A (Coalgebra.comul (R := k) a) * R) := by
        rw [← mul_assoc, comul_mul_comm_of_mul_comul (hR a), mul_assoc]
      have h' : (antipode k d ⊗ₜ[k] antipode k b : A ⊗[k] A) =
          ((1 : A) ⊗ₜ[k] antipode k b) * (antipode k d ⊗ₜ[k] (1 : A)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      simp only [leg13_tmul, leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        TensorProduct.assoc_tmul, antipodeCommMulComul_tmul, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, Bialgebra.comul_mul, LinearMap.rTensor_tmul,
        antipodeMulLeft_tmul]
      rw [h']
      simp only [mul_assoc]
      rw [h]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]

/-- `∑ (1 ⊗ S(X₂)) (w ⊗ 1) τ(Δ(X₁)) = (w ⊗ 1) τ(∑ (S(X₂) ⊗ 1) Δ(X₁))`. -/
theorem antipodeMulRight_tmul_one (w : A) (X : A ⊗[k] A) :
    antipodeMulRight k (w ⊗ₜ[k] (1 : A)) X = (w ⊗ₜ[k] (1 : A)) *
      TensorProduct.comm k A A
        (antipodeMulLeft k A ((Coalgebra.comul (R := k) (A := A)).rTensor A X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [antipodeMulRight_tmul, LinearMap.rTensor_tmul, antipodeMulLeft_tmul, comm_mul,
      TensorProduct.comm_tmul]
    rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- **Drinfeld**: `Δ(u) R₂₁ R = u ⊗ u` for the Drinfeld element `u` of a universal R-matrix. -/
theorem IsUniversalRMatrix.comul_drinfeldElement_mul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    Coalgebra.comul (R := k) (drinfeldElement k R) * (TensorProduct.comm k A A R * R) =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R := by
  have h2 : (Coalgebra.comul (R := k) (A := A)).lTensor A R =
      TensorProduct.assoc k A A A (leg13 k R * leg12 k R) := by
    rw [← hR.comul_snd, LinearEquiv.apply_symm_apply]
  have h3 : TensorProduct.comm k A A (antipodeMulComm k (drinfeldMap k R) R) * R =
      (1 : A) ⊗ₜ[k] drinfeldMap k R := by
    have := congrArg (TensorProduct.comm k A A) hR.antipodeMulComm_mul_comm
    rwa [comm_mul, TensorProduct.comm_comm, TensorProduct.comm_tmul] at this
  rw [drinfeldElement_eq, comul_drinfeldMap, h2,
    antipodeCommMulComul_assoc_leg13_mul_leg12_mul hR.mul_comul,
    hR.antipodeMulLeft_rTensor_comul, hR.antipodeMulComm_mul_comm, antipodeMulRight_tmul_one,
    hR.antipodeMulLeft_rTensor_comul, mul_assoc, h3, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

/-- A group-like element of square `1` is fixed by the antipode. -/
theorem antipode_eq_self_of_mul_self {z : A} (hz : IsGroupLikeElem k z) (hz2 : z * z = 1) :
    antipode k z = z := by
  calc antipode k z = (z * z) * antipode k z := by rw [hz2, one_mul]
    _ = z := by rw [mul_assoc, hz.mul_antipode_cancel, mul_one]

/-- The Drinfeld element of a universal R-matrix commutes with its antipode. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement_mul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    antipode k (drinfeldElement k R) * drinfeldElement k R =
      drinfeldElement k R * antipode k (drinfeldElement k R) := by
  have h1 := hR.antipode_antipode_mul_drinfeldElement (drinfeldElement k R)
  have h2 : antipode k (antipode k (drinfeldElement k R)) = drinfeldElement k R :=
    hR.isUnit_drinfeldElement.mul_right_cancel h1
  have h3 := hR.antipode_antipode_mul_drinfeldElement (antipode k (drinfeldElement k R))
  rwa [h2] at h3

/-- The Drinfeld element of a unitary universal R-matrix (`R₂₁ R = 1`) is group-like. -/
theorem IsUniversalRMatrix.isGroupLikeElem_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (hQ : TensorProduct.comm k A A R * R = 1) :
    IsGroupLikeElem k (drinfeldElement k R) := by
  refine ⟨hR.counit_drinfeldElement, ?_⟩
  have h := hR.comul_drinfeldElement_mul
  rwa [hQ, mul_one] at h

/-! ### The elements `u S(u)` and `u⁻¹ S(u)` -/

/-- `S ⊗ S` reverses products of two-tensors. -/
theorem map_antipode_mul (X Y : A ⊗[k] A) :
    TensorProduct.map (antipode k) (antipode k) (X * Y) =
      TensorProduct.map (antipode k) (antipode k) Y *
        TensorProduct.map (antipode k) (antipode k) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, mul_add]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_mul]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        antipode_mul_antidistrib]

/-- `R₂₁ R` commutes with the coproduct of every element. -/
theorem IsUniversalRMatrix.comm_mul_mul_comul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (x : A) :
    TensorProduct.comm k A A R * R * Coalgebra.comul (R := k) x =
      Coalgebra.comul (R := k) x * (TensorProduct.comm k A A R * R) := by
  have h := congrArg (TensorProduct.comm k A A) (hR.mul_comul x)
  rw [comm_mul, comm_mul, TensorProduct.comm_comm] at h
  rw [mul_assoc, hR.mul_comul, ← mul_assoc, h, mul_assoc]

/-- **Drinfeld**: `R₂₁ R Δ(u) = u ⊗ u`, so that `Δ(u) = (R₂₁ R)⁻¹ (u ⊗ u) = (u ⊗ u) (R₂₁ R)⁻¹`. -/
theorem IsUniversalRMatrix.comm_mul_mul_comul_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    TensorProduct.comm k A A R * R * Coalgebra.comul (R := k) (drinfeldElement k R) =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R := by
  rw [hR.comm_mul_mul_comul, hR.comul_drinfeldElement_mul]

/-- **Drinfeld**: the inverse of the Drinfeld element `u = ∑ S(β) α` is `∑ β S²(α)`. -/
theorem IsUniversalRMatrix.inverse_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    Ring.inverse (drinfeldElement k R) = drinfeldInvMap k R := by
  calc Ring.inverse (drinfeldElement k R)
      = Ring.inverse (drinfeldElement k R) * (drinfeldMap k R * drinfeldInvMap k R) := by
        rw [hR.drinfeldMap_mul_drinfeldInvMap, mul_one]
    _ = drinfeldInvMap k R := by
        rw [← drinfeldElement_eq, ← mul_assoc, Ring.inverse_mul_cancel _ hR.isUnit_drinfeldElement,
          one_mul]

/-- `S(u) S²(x) = x S(u)` for the Drinfeld element `u`: conjugation by `S(u)` inverts the
square of the antipode. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement_mul_antipode_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (x : A) :
    antipode k (drinfeldElement k R) * antipode k (antipode k x) =
      x * antipode k (drinfeldElement k R) := by
  obtain ⟨y, rfl⟩ := hR.antipode_bijective.2 x
  have h := congrArg (antipode k) (hR.antipode_antipode_mul_drinfeldElement y)
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib] at h
  exact h

/-- **Drinfeld**: `u S(u)` is central, `u` being the Drinfeld element of a universal
R-matrix. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (x : A) :
    drinfeldElement k R * antipode k (drinfeldElement k R) * x =
      x * (drinfeldElement k R * antipode k (drinfeldElement k R)) := by
  obtain ⟨y, rfl⟩ := hR.antipode_bijective.2 x
  obtain ⟨z, rfl⟩ := hR.antipode_bijective.2 y
  rw [mul_assoc, hR.antipode_drinfeldElement_mul_antipode_antipode, ← mul_assoc,
    ← hR.antipode_antipode_mul_drinfeldElement, mul_assoc]

/-- `R₂₁ R Δ(S(u)) = S(u) ⊗ S(u)` for the Drinfeld element `u` of a universal R-matrix. -/
theorem IsUniversalRMatrix.comm_mul_mul_comul_antipode_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    TensorProduct.comm k A A R * R *
        Coalgebra.comul (R := k) (antipode k (drinfeldElement k R)) =
      antipode k (drinfeldElement k R) ⊗ₜ[k] antipode k (drinfeldElement k R) := by
  have h1 := congrArg (TensorProduct.comm k A A) hR.comul_drinfeldElement_mul
  rw [comm_mul, comm_mul, TensorProduct.comm_comm, TensorProduct.comm_tmul] at h1
  have h2 := congrArg (TensorProduct.map (antipode k) (antipode k)) h1
  rw [map_antipode_mul, map_antipode_mul, TensorProduct.map_comm, hR.map_antipode,
    ← Hopf.comul_antipode, TensorProduct.map_tmul] at h2
  exact h2

/-- **Drinfeld**: `g = u⁻¹ S(u)` is group-like, `u` being the Drinfeld element of a universal
R-matrix. -/
theorem IsUniversalRMatrix.isGroupLikeElem_inverse_drinfeldElement_mul_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    IsGroupLikeElem k
      (Ring.inverse (drinfeldElement k R) * antipode k (drinfeldElement k R)) := by
  have hu := hR.isUnit_drinfeldElement
  have h1 : Ring.inverse (drinfeldElement k R) * drinfeldElement k R = 1 :=
    Ring.inverse_mul_cancel _ hu
  have h2 : drinfeldElement k R * Ring.inverse (drinfeldElement k R) = 1 :=
    Ring.mul_inverse_cancel _ hu
  refine ⟨?_, ?_⟩
  · have h := congrArg (Coalgebra.counit (R := k)) h1
    rw [Bialgebra.counit_mul, hR.counit_drinfeldElement, mul_one, Bialgebra.counit_one] at h
    rw [Bialgebra.counit_mul, h, counit_antipode, hR.counit_drinfeldElement, mul_one]
  · have h3 : Coalgebra.comul (R := k) (Ring.inverse (drinfeldElement k R)) =
        (Ring.inverse (drinfeldElement k R) ⊗ₜ[k] Ring.inverse (drinfeldElement k R)) *
          (TensorProduct.comm k A A R * R) := by
      have h4 : (Ring.inverse (drinfeldElement k R) ⊗ₜ[k] Ring.inverse (drinfeldElement k R)) *
          (TensorProduct.comm k A A R * R) * Coalgebra.comul (R := k) (drinfeldElement k R) =
            1 := by
        rw [mul_assoc, hR.comm_mul_mul_comul, hR.comul_drinfeldElement_mul,
          Algebra.TensorProduct.tmul_mul_tmul, h1, Algebra.TensorProduct.one_def]
      have h5 : Coalgebra.comul (R := k) (drinfeldElement k R) *
          Coalgebra.comul (R := k) (Ring.inverse (drinfeldElement k R)) = 1 := by
        rw [← Bialgebra.comul_mul, h2, Bialgebra.comul_one]
      calc Coalgebra.comul (R := k) (Ring.inverse (drinfeldElement k R))
          = (Ring.inverse (drinfeldElement k R) ⊗ₜ[k] Ring.inverse (drinfeldElement k R)) *
              (TensorProduct.comm k A A R * R) * Coalgebra.comul (R := k) (drinfeldElement k R) *
                Coalgebra.comul (R := k) (Ring.inverse (drinfeldElement k R)) := by
            rw [h4, one_mul]
        _ = _ := by rw [mul_assoc, h5, mul_one]
    rw [Bialgebra.comul_mul, h3, mul_assoc, hR.comm_mul_mul_comul_antipode_drinfeldElement,
      Algebra.TensorProduct.tmul_mul_tmul]

/-- **Drinfeld**: `g S⁴(x) = x g` for `g = u⁻¹ S(u)`, that is, `S⁴(x) = g⁻¹ x g`. -/
theorem IsUniversalRMatrix.inverse_drinfeldElement_mul_antipode_conj {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (x : A) :
    Ring.inverse (drinfeldElement k R) * antipode k (drinfeldElement k R) *
        antipode k (antipode k (antipode k (antipode k x))) =
      x * (Ring.inverse (drinfeldElement k R) * antipode k (drinfeldElement k R)) := by
  have hu := hR.isUnit_drinfeldElement
  have h1 : Ring.inverse (drinfeldElement k R) * antipode k (antipode k x) =
      x * Ring.inverse (drinfeldElement k R) := by
    calc Ring.inverse (drinfeldElement k R) * antipode k (antipode k x)
        = Ring.inverse (drinfeldElement k R) *
            (antipode k (antipode k x) * drinfeldElement k R) *
              Ring.inverse (drinfeldElement k R) := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
      _ = x * Ring.inverse (drinfeldElement k R) := by
          rw [hR.antipode_antipode_mul_drinfeldElement, ← mul_assoc,
            Ring.inverse_mul_cancel _ hu, one_mul]
  rw [mul_assoc, hR.antipode_drinfeldElement_mul_antipode_antipode, ← mul_assoc, h1, mul_assoc]

end Hopf
