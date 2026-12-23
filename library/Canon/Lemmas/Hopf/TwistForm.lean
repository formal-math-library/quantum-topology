/-
The clasp form and the full twist forms of a factorizable ribbon Hopf algebra.
-/
import Canon.Hopf.Clasp
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.BraidedAntipode
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.Contraction


/-!
# Clasp form and full twist forms from an integral

Let `A` be a Hopf algebra over `k` with a universal R-matrix `R`, a ribbon element `v`, clasp
element `c = (S ⊗ id)(R₂₁ R)` and a left integral `λ` on `A`.

## Main results

* `Hopf.IsRibbonElement.lid_rTensor_claspElement_inverse`: `(λ(v⁻¹ ·) ⊗ id)(c) = λ(v⁻¹) v`.
* `Hopf.IsRibbonElement.lid_rTensor_claspElement`: `(λ(v ·) ⊗ id)(c) = λ(v) v⁻¹`.  The proof
  applies `Hopf.IsUniversalRMatrix.lTensor_braidedAntipode_comm_mul` to the universal R-matrix
  `(R₂₁)⁻¹`.
* `Hopf.IsUniversalRMatrix.lTensor_adjoint_claspElement`: the clasp element is invariant under
  the adjoint action, in the form `(id ⊗ (y ▷ ·))(c) = ((S y ▷ ·) ⊗ id)(c)`.
* `Hopf.IsFactorizable.bijective_lid_rTensor_claspElement`: for a factorizable `R` on a
  finite-dimensional Hopf algebra over a field, `f ↦ (f ⊗ id)(c)` is bijective.
* `Hopf.IsRibbonElement.exists_claspForm`: in that case there is a unique clasp form `L`; it is
  ad-invariant, and `L(v, ·) = λ(v⁻¹)⁻¹ λ(v⁻¹ ·)`, `L(v⁻¹, ·) = λ(v)⁻¹ λ(v ·)` are full twist
  forms.
* `Hopf.IsRibbonElement.isRightIntegral_rid_lTensor`: in that case `(id ⊗ λ)(R₂₁ R)` is a right
  integral in `A`: the Drinfeld–Reshetikhin map sends integrals on `A` to integrals in `A`.
* `Hopf.IsRibbonElement.apply_lid_rTensor_claspElement`: `(λ ⊗ λ)(c) = λ(v⁻¹) λ(v)`, and more
  generally `(λ(w ·) ⊗ λ)(c) = ε(w) (λ ⊗ λ)(c)`
  (`Hopf.IsRibbonElement.apply_lid_rTensor_mulLeft_claspElement`).
* `Hopf.IsRibbonElement.apply_lid_rTensor_comm_mul_self`: `(λ ⊗ λ)(R₂₁ R) = λ(v⁻¹) λ(v)`, and the
  same for a right integral
  (`Hopf.IsRibbonElement.apply_lid_rTensor_comm_mul_self_of_isRightIntegralOn`); the proof uses
  that the antipode fixes a two-sided integral (`Hopf.IsLeftIntegral.antipode_eq_self`).
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- `(φ ⊗ id)((id ⊗ g)(Z)) = g((φ ⊗ id)(Z))`. -/
theorem lid_rTensor_lTensor (φ : A →ₗ[k] k) (g : A →ₗ[k] A) (Z : A ⊗[k] A) :
    TensorProduct.lid k A (φ.rTensor A (g.lTensor A Z)) =
      g (TensorProduct.lid k A (φ.rTensor A Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(φ ⊗ id)((g ⊗ id)(Z)) = ((φ ∘ g) ⊗ id)(Z)`. -/
theorem lid_rTensor_rTensor (φ : A →ₗ[k] k) (g : A →ₗ[k] A) (Z : A ⊗[k] A) :
    TensorProduct.lid k A (φ.rTensor A (g.rTensor A Z)) =
      TensorProduct.lid k A ((φ ∘ₗ g).rTensor A Z) := by
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- For a central `w` with inverse `w'` and `S(w') = w'`:
`((λ(w S(·))) ⊗ id)((w' ⊗ w') Z) = w' ((λ ∘ S) ⊗ id)(Z)`. -/
theorem lid_rTensor_tmul_self_mul {lam : A →ₗ[k] k} {w w' : A} (hc : ∀ x : A, w * x = x * w)
    (hw : w * w' = 1) (hSw' : antipode k w' = w') (Z : A ⊗[k] A) :
    TensorProduct.lid k A ((lam ∘ₗ LinearMap.mulLeft k w ∘ₗ antipode k).rTensor A
        ((w' ⊗ₜ[k] w') * Z)) =
      w' * TensorProduct.lid k A ((lam ∘ₗ antipode k).rTensor A Z) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul l r =>
    have h1 : w * antipode k (w' * l) = antipode k l := by
      rw [antipode_mul_antidistrib, hSw', ← mul_assoc, hc, mul_assoc, hw, mul_one]
    simp [h1]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- For a left integral `λ` on a Hopf algebra with injective antipode and a central `w` with
inverse `w'`, `S(w) = w` and `S(w') = w'`:
`((λ(w S(·))) ⊗ id)((w' ⊗ w') Δ(w)) = λ(w) w'`. -/
theorem IsLeftIntegralOn.lid_rTensor_tmul_self_mul_comul {lam : A →ₗ[k] k}
    (hlam : IsLeftIntegralOn k lam) (hS : Function.Injective (antipode k (A := A))) {w w' : A}
    (hc : ∀ x : A, w * x = x * w) (hw : w * w' = 1) (hSw : antipode k w = w)
    (hSw' : antipode k w' = w') :
    TensorProduct.lid k A ((lam ∘ₗ LinearMap.mulLeft k w ∘ₗ antipode k).rTensor A
        ((w' ⊗ₜ[k] w') * comul (R := k) w)) = lam w • w' := by
  rw [lid_rTensor_tmul_self_mul hc hw hSw', hlam.comp_antipode hS w, LinearMap.comp_apply, hSw]
  simp

/-- `(S ⊗ id)(τ X) = τ ((id ⊗ S)(X))`. -/
theorem rTensor_antipode_comm (X : A ⊗[k] A) :
    (antipode k).rTensor A (TensorProduct.comm k A A X) =
      TensorProduct.comm k A A ((antipode k).lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The coproduct of a ribbon element and of its inverse -/

/-- For a ribbon element `v`: `(v ⊗ v) Δ(v⁻¹) = R₂₁ R`. -/
theorem IsRibbonElement.tmul_self_mul_comul_inverse {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    (v ⊗ₜ[k] v) * comul (R := k) (Ring.inverse v) = TensorProduct.comm k A A R * R := by
  have h1 : comul (R := k) (Ring.inverse v) * comul (R := k) v = 1 := by
    rw [← Bialgebra.comul_mul, Ring.inverse_mul_cancel v hv.isUnit_ribbon, Bialgebra.comul_one]
  rw [tmul_self_central hv.central, ← hv.comul_mul, ← mul_assoc, h1, one_mul]

/-- The inverse of the monodromy: `(R₂₁ R) (R⁻¹ (R₂₁)⁻¹) = 1`, with `R⁻¹ = (S ⊗ id)(R)`. -/
theorem IsUniversalRMatrix.comm_mul_self_mul_inv {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.comm k A A R * R *
      ((antipode k).rTensor A R * TensorProduct.comm k A A ((antipode k).rTensor A R)) = 1 := by
  rw [mul_assoc, ← mul_assoc R, hR.mul_antipode_rTensor, one_mul, ← comm_mul,
    hR.mul_antipode_rTensor, comm_one]

/-- For a ribbon element `v`: `(v⁻¹ ⊗ v⁻¹) Δ(v) = R⁻¹ (R₂₁)⁻¹`, with `R⁻¹ = (S ⊗ id)(R)`. -/
theorem IsRibbonElement.tmul_inverse_mul_comul {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    (Ring.inverse v ⊗ₜ[k] Ring.inverse v) * comul (R := k) v =
      (antipode k).rTensor A R * TensorProduct.comm k A A ((antipode k).rTensor A R) := by
  have h1 : comul (R := k) v = (v ⊗ₜ[k] v) *
      ((antipode k).rTensor A R * TensorProduct.comm k A A ((antipode k).rTensor A R)) := by
    rw [← hv.comul_mul, mul_assoc, hv.toIsUniversalRMatrix.comm_mul_self_mul_inv, mul_one]
  rw [h1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Ring.inverse_mul_cancel v hv.isUnit_ribbon, ← Algebra.TensorProduct.one_def, one_mul]

/-! ### The integral on the clasp element -/

/-- **The form `λ(v⁻¹ ·)` on the clasp element**: for a ribbon Hopf algebra with ribbon element
`v`, clasp element `c` and a left integral `λ`, `(λ(v⁻¹ ·) ⊗ id)(c) = λ(v⁻¹) v`. -/
theorem IsRibbonElement.lid_rTensor_claspElement_inverse {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam) :
    TensorProduct.lid k A ((lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)).rTensor A
        (claspElement k R)) = lam (Ring.inverse v) • v := by
  have hS := hv.toIsUniversalRMatrix.antipode_bijective.1
  have hu := Ring.inverse_mul_cancel v hv.isUnit_ribbon
  have hSu : antipode k (Ring.inverse v) = Ring.inverse v := by
    rw [antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]
  have h := hlam.lid_rTensor_tmul_self_mul_comul hS
    (ringInverse_central hv.isUnit_ribbon hv.central) hu hSu hv.antipode_eq
  rw [hv.tmul_self_mul_comul_inverse] at h
  rw [claspElement, lid_rTensor_rTensor, LinearMap.comp_assoc]
  exact h

/-- **The form `λ(v ·)` on the clasp element**: for a ribbon Hopf algebra with ribbon element
`v`, clasp element `c` and a left integral `λ`, `(λ(v ·) ⊗ id)(c) = λ(v) v⁻¹`. -/
theorem IsRibbonElement.lid_rTensor_claspElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam) :
    TensorProduct.lid k A ((lam ∘ₗ LinearMap.mulLeft k v).rTensor A (claspElement k R)) =
      lam v • Ring.inverse v := by
  have hR := hv.toIsUniversalRMatrix
  have hS := hR.antipode_bijective.1
  have hu := Ring.mul_inverse_cancel v hv.isUnit_ribbon
  have hSu : antipode k (Ring.inverse v) = Ring.inverse v := by
    rw [antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]
  have hcu := ringInverse_central hv.isUnit_ribbon hv.central
  -- the integral on `W = R⁻¹ (R₂₁)⁻¹`
  have h := hlam.lid_rTensor_tmul_self_mul_comul hS hv.central hu hv.antipode_eq hSu
  rw [hv.tmul_inverse_mul_comul] at h
  -- the braided antipode of the universal R-matrix `(R₂₁)⁻¹` sends `W` to `R₂₁ R`
  have hR' := hR.comm_antipode_rTensor
  have hB := hR'.lTensor_braidedAntipode_comm_mul
  have e1 : (antipode k).rTensor A (TensorProduct.comm k A A ((antipode k).rTensor A R)) =
      TensorProduct.comm k A A R := by
    rw [rTensor_antipode_comm, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      hR.map_antipode]
  rw [e1, TensorProduct.comm_comm, TensorProduct.comm_comm] at hB
  -- move the braided antipode through the clasp element
  have e2 : claspElement k R =
      (braidedAntipode k (TensorProduct.comm k A A ((antipode k).rTensor A R))).lTensor A
        ((antipode k).rTensor A ((antipode k).rTensor A R *
          TensorProduct.comm k A A ((antipode k).rTensor A R))) := by
    rw [claspElement, ← hB, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  rw [e2, lid_rTensor_lTensor, lid_rTensor_rTensor, LinearMap.comp_assoc, h, map_smul,
    hR'.braidedAntipode_of_central fun x => (hcu x).symm, hSu]

/-! ### The clasp element is invariant under the adjoint action -/

variable (k) in
/-- The linear map `p ⊗ q ↦ (p ⊗ 1) * Z * (S q ⊗ 1)`, whose value at the coproduct of `w` is the
adjoint action of `w` on the first factor of `Z`. -/
noncomputable def adFst (Z : A ⊗[k] A) : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  LinearMap.mul' k (A ⊗[k] A) ∘ₗ
    TensorProduct.map
      (LinearMap.mulRight k Z ∘ₗ
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap)
      ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toLinearMap ∘ₗ antipode k)

/-- The value of `Hopf.adFst` on a pure tensor. -/
@[simp]
theorem adFst_tmul (Z : A ⊗[k] A) (p q : A) :
    adFst k Z (p ⊗ₜ[k] q) = (p ⊗ₜ[k] (1 : A)) * Z * (antipode k q ⊗ₜ[k] (1 : A)) := by
  simp [adFst]

/-- `Hopf.adFst` is additive in the two-tensor. -/
theorem adFst_add (Z Z' Q : A ⊗[k] A) : adFst k (Z + Z') Q = adFst k Z Q + adFst k Z' Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [mul_add, add_mul]
  | add a b ha hb => simp only [map_add, ha, hb]; abel

/-- `Hopf.adFst` vanishes at the zero two-tensor. -/
theorem adFst_zero (Q : A ⊗[k] A) : adFst k (0 : A ⊗[k] A) Q = 0 := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]

/-- The adjoint action on the first factor: `((w ▷ ·) ⊗ id)(Z) = ∑ (w₁ ⊗ 1) Z (S w₂ ⊗ 1)`. -/
theorem rTensor_adjoint (w : A) (Z : A ⊗[k] A) :
    (adjoint k w).rTensor A Z = adFst k Z (comul (R := k) w) := by
  have h : ∀ Q : A ⊗[k] A, ∀ z₁ z₂ : A,
      adjointAux k z₁ Q ⊗ₜ[k] z₂ = adFst k (z₁ ⊗ₜ[k] z₂) Q := by
    intro Q z₁ z₂
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  induction Z using TensorProduct.induction_on with
  | zero => rw [map_zero, adFst_zero]
  | tmul z₁ z₂ => rw [LinearMap.rTensor_tmul, adjoint_apply, h]
  | add x y hx hy => rw [map_add, hx, hy, adFst_add]

/-- `(S ⊗ id)(∑ (S p₁ ⊗ 1) X (p₂ ⊗ 1)) = ∑ (S p₂ ⊗ 1) (S ⊗ id)(X) (S² p₁ ⊗ 1)`. -/
theorem rTensor_antipode_conjFst (X P : A ⊗[k] A) :
    (antipode k).rTensor A (conjFst k X P) =
      adFst k ((antipode k).rTensor A X)
        (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A P)) := by
  induction P using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [antipode_mul_antidistrib, mul_assoc]
    | add a b ha hb =>
      simp only [conjFst_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul, adFst_tmul,
        map_add, mul_add, add_mul] at ha hb ⊢
      rw [ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The clasp element is ad-invariant**: for a universal R-matrix with clasp element `c`,
`(id ⊗ (y ▷ ·))(c) = ((S y ▷ ·) ⊗ id)(c)` for every `y`. -/
theorem IsUniversalRMatrix.lTensor_adjoint_claspElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (y : A) :
    (adjoint k y).lTensor A (claspElement k R) =
      (adjoint k (antipode k y)).rTensor A (claspElement k R) := by
  rw [claspElement, rTensor_adjoint, comul_antipode, ← rTensor_antipode_conjFst,
    ← lTensor_adjoint_eq_conjFst _ hR.comm_mul_self_mul_comul,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-! ### The clasp form as the inverse of contraction with the clasp element -/

/-- Contracting the second leg of the flip of a two-tensor is contracting its first leg. -/
theorem contractSnd_comm {M : Type*} [AddCommGroup M] [Module k M] (Q : M ⊗[k] M)
    (f : Module.Dual k M) :
    contractSnd k (TensorProduct.comm k M M Q) f = TensorProduct.lid k M (f.rTensor M Q) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

section Equiv

variable {R : A ⊗[k] A} (e : Module.Dual k A ≃ₗ[k] A)

/-- The contraction with the clasp element intertwines the adjoint action with the coadjoint
action twisted by the antipode: `y ▷ (p ⊗ id)(c) = ((p ∘ (S y ▷ ·)) ⊗ id)(c)`. -/
theorem IsUniversalRMatrix.adjoint_lid_rTensor_claspElement (hR : IsUniversalRMatrix k R) (y : A)
    (p : A →ₗ[k] k) :
    adjoint k y (TensorProduct.lid k A (p.rTensor A (claspElement k R))) =
      TensorProduct.lid k A ((p ∘ₗ adjoint k (antipode k y)).rTensor A (claspElement k R)) := by
  rw [← lid_rTensor_lTensor, hR.lTensor_adjoint_claspElement, lid_rTensor_rTensor]

/-- If `e` is the contraction `p ↦ (p ⊗ id)(c)` with the clasp element, its inverse `L` satisfies
`L (y ▷ a, b) = L (a, S y ▷ b)`. -/
theorem IsUniversalRMatrix.symm_adjoint_apply (hR : IsUniversalRMatrix k R)
    (he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R))) (y a b : A) :
    e.symm (adjoint k y a) b = e.symm a (adjoint k (antipode k y) b) := by
  have h : adjoint k y a = e (e.symm a ∘ₗ adjoint k (antipode k y)) := by
    rw [he, ← hR.adjoint_lid_rTensor_claspElement, ← he, LinearEquiv.apply_symm_apply]
  rw [h, LinearEquiv.symm_apply_apply, LinearMap.comp_apply]

/-- The inverse of the contraction with the clasp element is an ad-invariant bilinear form. -/
theorem IsUniversalRMatrix.isAdInvariant₂_symm (hR : IsUniversalRMatrix k R)
    (he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R))) :
    IsAdInvariant₂ k (e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k) := by
  intro x a b
  have h : ∀ Q : A ⊗[k] A,
      TensorProduct.lift (e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k)
          (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) Q) =
        e.symm a (adjoint k (LinearMap.mul' k A ((antipode k).rTensor A Q)) b) := by
    intro Q
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearEquiv.coe_coe, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
      rw [hR.symm_adjoint_apply e he, adjoint_mul_left]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [h, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.smul_apply, adjoint_one_left, map_smul, smul_eq_mul]
  rfl

/-- The inverse of the contraction with the clasp element, evaluated at a central element, is an
ad-invariant linear form. -/
theorem IsUniversalRMatrix.isAdInvariant_symm_of_central (hR : IsUniversalRMatrix k R)
    (he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R))) {z : A}
    (hz : ∀ x : A, x * z = z * x) : IsAdInvariant k (e.symm z : A →ₗ[k] k) := by
  intro x y
  obtain ⟨x', rfl⟩ := hR.antipode_bijective.2 x
  rw [← hR.symm_adjoint_apply e he, (adjoint_eq_counit_smul_iff_central z).mpr hz x', map_smul,
    LinearMap.smul_apply, counit_antipode, smul_eq_mul]

/-- The inverse of the contraction with the clasp element is a clasp form. -/
theorem isClaspForm_symm [Module.Projective k A]
    (he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R))) :
    IsClaspForm k R (e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k) := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact e.apply_symm_apply x
  · have h : ∀ (p : Module.Dual k A) (Z : A ⊗[k] A),
        p (TensorProduct.rid k A
          (((e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k).flip x).lTensor A Z)) =
          e.symm (TensorProduct.lid k A (p.rTensor A Z)) x := by
      intro p Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [mul_comm]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro p
    rw [map_sub, h, ← he, LinearEquiv.symm_apply_apply, sub_self]

/-- A clasp form is the inverse of the contraction with the clasp element. -/
theorem IsClaspForm.eq_symm {L : A →ₗ[k] A →ₗ[k] k} (hL : IsClaspForm k R L)
    (he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R))) :
    L = (e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k) := by
  ext x : 1
  apply e.injective
  rw [he, (hL x).1]
  exact (e.apply_symm_apply x).symm

end Equiv

/-! ### Contracting the last leg of two-tensors and of three-tensors -/

/-- `(id ⊗ φ)((g ⊗ id)(X)) = g((id ⊗ φ)(X))`. -/
theorem rid_lTensor_rTensor (φ : A →ₗ[k] k) (g : A →ₗ[k] A) (X : A ⊗[k] A) :
    TensorProduct.rid k A (φ.lTensor A (g.rTensor A X)) =
      g (TensorProduct.rid k A (φ.lTensor A X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(id ⊗ φ)((z ⊗ 1) X) = z (id ⊗ φ)(X)`. -/
theorem rid_lTensor_tmul_one_mul (φ : A →ₗ[k] k) (z : A) (X : A ⊗[k] A) :
    TensorProduct.rid k A (φ.lTensor A ((z ⊗ₜ[k] (1 : A)) * X)) =
      z * TensorProduct.rid k A (φ.lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- `(φ ⊗ id)((w ⊗ 1) X) = (φ(w ·) ⊗ id)(X)`. -/
theorem lid_rTensor_tmul_one_mul (φ : A →ₗ[k] k) (w : A) (X : A ⊗[k] A) :
    TensorProduct.lid k A (φ.rTensor A ((w ⊗ₜ[k] (1 : A)) * X)) =
      TensorProduct.lid k A ((φ ∘ₗ LinearMap.mulLeft k w).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- `ε((id ⊗ φ)(X)) = φ((ε ⊗ id)(X))`. -/
theorem counit_rid_lTensor (φ : A →ₗ[k] k) (X : A ⊗[k] A) :
    counit (R := k) (TensorProduct.rid k A (φ.lTensor A X)) = φ (counitLeft k A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contracting both legs of a two-tensor in either order gives the same scalar:
`ψ((φ ⊗ id)(Z)) = φ((id ⊗ ψ)(Z))`. -/
theorem apply_lid_rTensor_eq_apply_rid_lTensor (φ ψ : A →ₗ[k] k) (Z : A ⊗[k] A) :
    ψ (TensorProduct.lid k A (φ.rTensor A Z)) = φ (TensorProduct.rid k A (ψ.lTensor A Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A two-tensor `z ⊗ 1` with `z` central commutes with every two-tensor. -/
theorem tmul_one_central {z : A} (hz : ∀ x : A, x * z = z * x) (X : A ⊗[k] A) :
    X * (z ⊗ₜ[k] (1 : A)) = (z ⊗ₜ[k] (1 : A)) * X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hz]
  | add x y hx hy => simp only [add_mul, mul_add, hx, hy]

/-- Contracting the third leg is a map of bimodules over the first two legs:
`(id ⊗ id ⊗ φ)(P₁₂ W Q₁₂) = P (id ⊗ id ⊗ φ)(W) Q`. -/
theorem rid_lTensor_leg12_mul (φ : A →ₗ[k] k) (P Q : A ⊗[k] A) (W : (A ⊗[k] A) ⊗[k] A) :
    TensorProduct.rid k (A ⊗[k] A) (φ.lTensor (A ⊗[k] A) (leg12 k P * W * leg12 k Q)) =
      P * TensorProduct.rid k (A ⊗[k] A) (φ.lTensor (A ⊗[k] A) W) * Q := by
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul Y c => simp [leg12_apply, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- `(id ⊗ id ⊗ φ)(X₁₃) = (id ⊗ φ)(X) ⊗ 1`. -/
theorem rid_lTensor_leg13 (φ : A →ₗ[k] k) (X : A ⊗[k] A) :
    TensorProduct.rid k (A ⊗[k] A) (φ.lTensor (A ⊗[k] A) (leg13 k X)) =
      TensorProduct.rid k A (φ.lTensor A X) ⊗ₜ[k] (1 : A) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leg13, smul_tmul']
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- For a left integral `φ`: `(id ⊗ id ⊗ φ)((id ⊗ Δ)(X)) = (id ⊗ φ)(X) ⊗ 1`. -/
theorem IsLeftIntegralOn.rid_lTensor_comulSnd {φ : A →ₗ[k] k} (hφ : IsLeftIntegralOn k φ)
    (X : A ⊗[k] A) :
    TensorProduct.rid k (A ⊗[k] A) (φ.lTensor (A ⊗[k] A) (comulSnd k A X)) =
      TensorProduct.rid k A (φ.lTensor A X) ⊗ₜ[k] (1 : A) := by
  have h : ∀ (a : A) (Y : A ⊗[k] A),
      TensorProduct.rid k (A ⊗[k] A) (φ.lTensor (A ⊗[k] A)
        ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] Y))) =
        a ⊗ₜ[k] TensorProduct.rid k A (φ.lTensor A Y) := by
    intro a Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [tmul_smul]
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [comulSnd_apply, LinearMap.lTensor_tmul, h, hφ b]
    simp [tmul_smul, smul_tmul']
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-! ### The integral contracted with the monodromy -/

/-- `(id ⊗ Δ)(R₂₁ R) = (R₂₁)₁₂ (R₂₁ R)₁₃ R₁₂` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.comulSnd_comm_mul_self {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    comulSnd k A (TensorProduct.comm k A A R * R) =
      leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R * R) *
        leg12 k R := by
  have h1 : comulSnd k A (TensorProduct.comm k A A R) =
      leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) := by
    rw [← rotRight_comulFst, comulFst_apply, hR.comul_fst, map_mul, rotRight_leg13,
      rotRight_leg23]
  have h2 : comulSnd k A R = leg13 k R * leg12 k R := by
    rw [comulSnd_apply, hR.comul_snd]
  rw [map_mul, h1, h2, map_mul]
  simp only [mul_assoc]

/-- For a universal R-matrix `R` and a left integral `φ`, the element `z = (id ⊗ φ)(R₂₁ R)`
satisfies `z ⊗ 1 = R₂₁ (z ⊗ 1) R`. -/
theorem IsUniversalRMatrix.tmul_one_eq_of_isLeftIntegralOn {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {φ : A →ₗ[k] k} (hφ : IsLeftIntegralOn k φ) :
    TensorProduct.rid k A (φ.lTensor A (TensorProduct.comm k A A R * R)) ⊗ₜ[k] (1 : A) =
      TensorProduct.comm k A A R *
        (TensorProduct.rid k A (φ.lTensor A (TensorProduct.comm k A A R * R)) ⊗ₜ[k] (1 : A)) *
        R := by
  have h := hφ.rid_lTensor_comulSnd (TensorProduct.comm k A A R * R)
  rw [hR.comulSnd_comm_mul_self, rid_lTensor_leg12_mul, rid_lTensor_leg13] at h
  exact h.symm

/-- For a universal R-matrix with clasp element `c` and an ad-invariant form `φ`, the element
`(id ⊗ φ)(c)` is central. -/
theorem IsUniversalRMatrix.rid_lTensor_claspElement_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {φ : A →ₗ[k] k} (hφ : IsAdInvariant k φ) (x : A) :
    x * TensorProduct.rid k A (φ.lTensor A (claspElement k R)) =
      TensorProduct.rid k A (φ.lTensor A (claspElement k R)) * x := by
  refine (adjoint_eq_counit_smul_iff_central (R := k) _).mp (fun x => ?_) x
  obtain ⟨y, rfl⟩ := hR.antipode_bijective.2 x
  have h := congrArg (fun Z => TensorProduct.rid k A (φ.lTensor A Z))
    (hR.lTensor_adjoint_claspElement y)
  simp only [rid_lTensor_rTensor] at h
  rw [← h, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have e : φ ∘ₗ adjoint k y = counit (R := k) y • φ := by
    ext a
    simp [hφ y a]
  rw [e, counit_antipode]
  simp [LinearMap.lTensor_smul]

/-- `(φ ∘ S ⊗ φ ∘ S)(Z) = (φ ⊗ φ)((S ⊗ S)(Z))`. -/
theorem comp_antipode_lid_rTensor (φ : A →ₗ[k] k) (Z : A ⊗[k] A) :
    (φ ∘ₗ antipode k) (TensorProduct.lid k A ((φ ∘ₗ antipode k).rTensor A Z)) =
      φ (TensorProduct.lid k A (φ.rTensor A (TensorProduct.map (antipode k) (antipode k) Z))) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(φ ⊗ φ)(Z₂₁) = (φ ⊗ φ)(Z)`. -/
theorem apply_lid_rTensor_comm (φ : A →ₗ[k] k) (Z : A ⊗[k] A) :
    φ (TensorProduct.lid k A (φ.rTensor A (TensorProduct.comm k A A Z))) =
      φ (TensorProduct.lid k A (φ.rTensor A Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(S ⊗ S)(Z₂₁) = ((S ⊗ S)(Z))₂₁`. -/
theorem map_antipode_comm (Z : A ⊗[k] A) :
    TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A Z) =
      TensorProduct.comm k A A (TensorProduct.map (antipode k) (antipode k) Z) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Factorizable ribbon Hopf algebras of finite dimension -/

section Field

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- For a factorizable universal R-matrix on a finite-dimensional Hopf algebra over a field, the
contraction `f ↦ (f ⊗ id)(c)` with the clasp element is bijective. -/
theorem IsFactorizable.bijective_lid_rTensor_claspElement {R : A ⊗[k] A}
    (hF : IsFactorizable k R) (hR : IsUniversalRMatrix k R) :
    Function.Bijective (fun f : Module.Dual k A =>
      TensorProduct.lid k A (f.rTensor A (claspElement k R))) := by
  obtain ⟨b, b', hM⟩ := (isFactorizable_iff_exists_basis (Module.finBasis k A) hR).mp hF
  let Se : A ≃ₗ[k] A := LinearEquiv.ofBijective (antipode k) hR.antipode_bijective
  have h1 : TensorProduct.comm k A A (claspElement k R) = ∑ i, b' i ⊗ₜ[k] (b.map Se) i := by
    rw [claspElement, hM]
    simp [map_sum, Se]
  have h2 := bijective_contractSnd_sum_basis b' (b.map Se)
  rw [← h1] at h2
  have h3 : (fun f : Module.Dual k A =>
      TensorProduct.lid k A (f.rTensor A (claspElement k R))) =
      contractSnd k (TensorProduct.comm k A A (claspElement k R)) :=
    funext fun f => (contractSnd_comm _ f).symm
  rw [h3]
  exact h2

/-- **The clasp form and the full twist forms of a factorizable ribbon Hopf algebra.**  Let `A`
be a finite-dimensional Hopf algebra over a field with a factorizable universal R-matrix `R`, a
ribbon element `v` and a non-zero left integral `λ`.  Then `λ(v)` and `λ(v⁻¹)` are not zero, the
contraction with the clasp element is bijective, and its inverse `L` is the unique clasp form; it
is ad-invariant, `L(v, ·)` and `L(v⁻¹, ·)` are full twist forms, the only linear forms with
`(T ⊗ id)(c) = v`, respectively `v⁻¹`, and they are the normalised forms
`λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` and `λ(v)⁻¹ λ(v ·)`. -/
theorem IsRibbonElement.exists_claspForm {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam)
    (hlam0 : lam ≠ 0) :
    lam v ≠ 0 ∧ lam (Ring.inverse v) ≠ 0 ∧
      Function.Bijective (fun f : Module.Dual k A =>
        TensorProduct.lid k A (f.rTensor A (claspElement k R))) ∧
      ∃ L : A →ₗ[k] A →ₗ[k] k,
        (∀ L' : A →ₗ[k] A →ₗ[k] k, IsClaspForm k R L' ↔ L' = L) ∧
        IsAdInvariant₂ k L ∧
        IsFullTwistForms k R v (L v) (L (Ring.inverse v)) ∧
        (∀ T : A →ₗ[k] k,
          TensorProduct.lid k A (T.rTensor A (claspElement k R)) = v ↔ T = L v) ∧
        (∀ T : A →ₗ[k] k,
          TensorProduct.lid k A (T.rTensor A (claspElement k R)) = Ring.inverse v ↔
            T = L (Ring.inverse v)) ∧
        L v = (lam (Ring.inverse v))⁻¹ • (lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)) ∧
        L (Ring.inverse v) = (lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v) := by
  have hR := hv.toIsUniversalRMatrix
  have hbij := hF.bijective_lid_rTensor_claspElement hR
  have hbij' : Function.Bijective
      (contractSnd k (TensorProduct.comm k A A (claspElement k R))) := by
    have h3 : (fun f : Module.Dual k A =>
        TensorProduct.lid k A (f.rTensor A (claspElement k R))) =
        contractSnd k (TensorProduct.comm k A A (claspElement k R)) :=
      funext fun f => (contractSnd_comm _ f).symm
    rw [← h3]
    exact hbij
  let e : Module.Dual k A ≃ₗ[k] A :=
    LinearEquiv.ofBijective (contractSnd k (TensorProduct.comm k A A (claspElement k R))) hbij'
  have he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R)) :=
    fun f => contractSnd_comm _ f
  have hvu := Ring.mul_inverse_cancel v hv.isUnit_ribbon
  have huv := Ring.inverse_mul_cancel v hv.isUnit_ribbon
  have hcu := ringInverse_central hv.isUnit_ribbon hv.central
  -- the two values of the integral do not vanish
  have hpos := hv.lid_rTensor_claspElement_inverse hlam
  have hneg := hv.lid_rTensor_claspElement hlam
  rw [← he] at hpos hneg
  have hv0 : lam v ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hneg
    have h1 : lam ∘ₗ LinearMap.mulLeft k v = 0 := e.injective (hneg.trans (map_zero e).symm)
    apply hlam0
    ext x
    have h2 := LinearMap.congr_fun h1 (Ring.inverse v * x)
    simpa [← mul_assoc, hvu] using h2
  have hu0 : lam (Ring.inverse v) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hpos
    have h1 : lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v) = 0 :=
      e.injective (hpos.trans (map_zero e).symm)
    apply hlam0
    ext x
    have h2 := LinearMap.congr_fun h1 (v * x)
    simpa [← mul_assoc, huv] using h2
  have hLv : e.symm v =
      (lam (Ring.inverse v))⁻¹ • (lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hpos, smul_smul, inv_mul_cancel₀ hu0, one_smul]
  have hLu : e.symm (Ring.inverse v) = (lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hneg, smul_smul, inv_mul_cancel₀ hv0, one_smul]
  refine ⟨hv0, hu0, hbij, (e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k), ?_, ?_, ?_, ?_, ?_, hLv, hLu⟩
  · intro L'
    constructor
    · intro hL'
      exact hL'.eq_symm e he
    · rintro rfl
      exact isClaspForm_symm e he
  · exact hR.isAdInvariant₂_symm e he
  · refine ⟨hv, ?_, ?_, ?_, ?_⟩
    · exact hR.isAdInvariant_symm_of_central e he fun x => (hv.central x).symm
    · exact hR.isAdInvariant_symm_of_central e he fun x => (hcu x).symm
    · rw [← he]
      exact e.apply_symm_apply v
    · rw [← he]
      exact e.apply_symm_apply _
  · intro T
    rw [← he]
    exact ⟨fun h => (e.symm_apply_eq.mpr h.symm).symm,
      fun h => by rw [h]; exact e.apply_symm_apply v⟩
  · intro T
    rw [← he]
    exact ⟨fun h => (e.symm_apply_eq.mpr h.symm).symm,
      fun h => by rw [h]; exact e.apply_symm_apply _⟩

/-- A left integral on a factorizable ribbon Hopf algebra of finite dimension over a field is
ad-invariant. -/
theorem IsRibbonElement.isAdInvariant_of_isLeftIntegralOn {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hF : IsFactorizable k R) {φ : A →ₗ[k] k}
    (hφ : IsLeftIntegralOn k φ) : IsAdInvariant k φ := by
  by_cases hφ0 : φ = 0
  · intro x y
    simp [hφ0]
  obtain ⟨-, hu0, -, L, -, -, hLtw, -, -, hLv, -⟩ := hv.exists_claspForm hF hφ hφ0
  have h1 : IsAdInvariant k (φ ∘ₗ LinearMap.mulLeft k (Ring.inverse v)) := by
    have h := IsAdInvariant.smul hLtw.isAdInvariant_pos (φ (Ring.inverse v))
    rwa [hLv, smul_smul, mul_inv_cancel₀ hu0, one_smul] at h
  have h2 := h1.comp_mulLeft hv.central
  have e : (φ ∘ₗ LinearMap.mulLeft k (Ring.inverse v)) ∘ₗ LinearMap.mulLeft k v = φ := by
    ext x
    simp [← mul_assoc, Ring.inverse_mul_cancel v hv.isUnit_ribbon]
  rwa [e] at h2

/-- **The Drinfeld–Reshetikhin map sends integrals to integrals.**  For a factorizable ribbon
Hopf algebra of finite dimension over a field, with universal R-matrix `R` and a left integral
`φ` on it, the element `(id ⊗ φ)(R₂₁ R)` is a right integral in the algebra. -/
theorem IsRibbonElement.isRightIntegral_rid_lTensor {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hF : IsFactorizable k R) {φ : A →ₗ[k] k}
    (hφ : IsLeftIntegralOn k φ) :
    IsRightIntegral k
      (TensorProduct.rid k A (φ.lTensor A (TensorProduct.comm k A A R * R))) := by
  have hR := hv.toIsUniversalRMatrix
  have hc2 := hR.rid_lTensor_claspElement_central (hv.isAdInvariant_of_isLeftIntegralOn hF hφ)
  rw [claspElement, rid_lTensor_rTensor] at hc2
  have hc : ∀ x : A, x * TensorProduct.rid k A (φ.lTensor A (TensorProduct.comm k A A R * R)) =
      TensorProduct.rid k A (φ.lTensor A (TensorProduct.comm k A A R * R)) * x := by
    intro x
    apply hR.antipode_bijective.1
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib]
    exact (hc2 (antipode k x)).symm
  have h1 := hR.tmul_one_eq_of_isLeftIntegralOn hφ
  rw [tmul_one_central hc, mul_assoc] at h1
  intro x
  obtain ⟨p, hp⟩ := hF.bijective.2 x
  have hp' : TensorProduct.rid k A (p.lTensor A (TensorProduct.comm k A A R * R)) = x := hp
  have hε : counit (R := k) x = p 1 := by
    rw [← hp', counit_rid_lTensor, map_mul (counitLeft k A), counitLeft_comm,
      hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one]
  have h2 := congrArg (fun Z => TensorProduct.rid k A (p.lTensor A Z)) h1
  simp only [rid_lTensor_tmul_one_mul, hp'] at h2
  rw [hε, ← h2]
  simp

/-- For a factorizable ribbon Hopf algebra of finite dimension over a field, with clasp element
`c` and a left integral `φ`: `(φ(w ·) ⊗ φ)(c) = ε(w) (φ ⊗ φ)(c)` for every `w`. -/
theorem IsRibbonElement.apply_lid_rTensor_mulLeft_claspElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hF : IsFactorizable k R) {φ : A →ₗ[k] k}
    (hφ : IsLeftIntegralOn k φ) (w : A) :
    φ (TensorProduct.lid k A ((φ ∘ₗ LinearMap.mulLeft k w).rTensor A (claspElement k R))) =
      counit (R := k) w * φ (TensorProduct.lid k A (φ.rTensor A (claspElement k R))) := by
  have hR := hv.toIsUniversalRMatrix
  have h := (hv.isRightIntegral_rid_lTensor hF hφ).antipode hR.antipode_bijective.2 w
  rw [← rid_lTensor_rTensor, ← claspElement] at h
  rw [apply_lid_rTensor_eq_apply_rid_lTensor, apply_lid_rTensor_eq_apply_rid_lTensor,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, h, map_smul, smul_eq_mul]

/-- **The integral on the two legs of the clasp element.**  For a factorizable ribbon Hopf
algebra of finite dimension over a field, with ribbon element `v`, clasp element `c` and a left
integral `φ`: `(φ ⊗ φ)(c) = φ(v⁻¹) φ(v)`. -/
theorem IsRibbonElement.apply_lid_rTensor_claspElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hF : IsFactorizable k R) {φ : A →ₗ[k] k}
    (hφ : IsLeftIntegralOn k φ) :
    φ (TensorProduct.lid k A (φ.rTensor A (claspElement k R))) = φ (Ring.inverse v) * φ v := by
  have hε : counit (R := k) (Ring.inverse v) = 1 := by
    have h := congrArg (counit (R := k)) (Ring.inverse_mul_cancel v hv.isUnit_ribbon)
    rwa [Bialgebra.counit_mul, hv.counit_eq, mul_one, Bialgebra.counit_one] at h
  have h := hv.apply_lid_rTensor_mulLeft_claspElement hF hφ (Ring.inverse v)
  rw [hε, one_mul, hv.lid_rTensor_claspElement_inverse hφ, map_smul, smul_eq_mul] at h
  exact h.symm

/-- A two-sided integral in a finite-dimensional Hopf algebra over a field is fixed by the
antipode. -/
theorem IsLeftIntegral.antipode_eq_self {Λ : A} (hl : IsLeftIntegral k Λ)
    (hr : IsRightIntegral k Λ) : HopfAlgebra.antipode k Λ = Λ := by
  by_cases h0 : Λ = 0
  · simp [h0]
  obtain ⟨φ, hφ0, hφ⟩ := exists_isRightIntegralOn_ne_zero k A
  have h1 := sum_rightIntegralOn_rightIntegral_mul hφ hr (ℛ k Λ).index (ℛ k Λ).left
    (ℛ k Λ).right (ℛ k Λ).eq Λ
  have h2 : ∑ j ∈ (ℛ k Λ).index, φ ((ℛ k Λ).left j * Λ) • (ℛ k Λ).right j = φ Λ • Λ := by
    have h := congrArg (TensorProduct.lid k A) (sum_counit_tmul_eq (ℛ k Λ))
    simp only [map_sum, TensorProduct.lid_tmul, one_smul] at h
    simp only [hl _, map_smul, smul_eq_mul, mul_comm _ (φ Λ), mul_smul, ← Finset.smul_sum, h]
  rw [h2] at h1
  exact (smul_right_injective A (hφ.apply_isRightIntegral_ne_zero hφ0 hr h0) h1).symm

/-- **The integral on the two legs of the double braiding.**  For a factorizable ribbon Hopf
algebra of finite dimension over a field, with universal R-matrix `R`, ribbon element `v` and a
left integral `φ`: `(φ ⊗ φ)(R₂₁ R) = φ(v⁻¹) φ(v)`.  The element `(id ⊗ φ)(R₂₁ R)` is a two-sided
integral, so the antipode fixes it, and `(φ ⊗ φ)(R₂₁ R)` is `(φ ⊗ φ)` of the clasp element. -/
theorem IsRibbonElement.apply_lid_rTensor_comm_mul_self {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hF : IsFactorizable k R) {φ : A →ₗ[k] k}
    (hφ : IsLeftIntegralOn k φ) :
    φ (TensorProduct.lid k A (φ.rTensor A (TensorProduct.comm k A A R * R))) =
      φ (Ring.inverse v) * φ v := by
  by_cases hφ0 : φ = 0
  · simp [hφ0]
  have hu : IsUnimodular k A := (isUnimodular_iff_isLeftIntegralOn_mul_comm hφ hφ0).mpr
    (hv.isAdInvariant_of_isLeftIntegralOn hF hφ).apply_mul_comm
  have hr := hv.isRightIntegral_rid_lTensor hF hφ
  have hS := ((hu _).mpr hr).antipode_eq_self hr
  rw [← hv.apply_lid_rTensor_claspElement hF hφ, apply_lid_rTensor_eq_apply_rid_lTensor,
    apply_lid_rTensor_eq_apply_rid_lTensor, claspElement, rid_lTensor_rTensor, hS]

/-- For a factorizable ribbon Hopf algebra of finite dimension over a field, with universal
R-matrix `R`, ribbon element `v` and a right integral `φ`: `(φ ⊗ φ)(R₂₁ R) = φ(v⁻¹) φ(v)`.
This is the scalar of the Hopf link in the Hennings algorithm. -/
theorem IsRibbonElement.apply_lid_rTensor_comm_mul_self_of_isRightIntegralOn {R : A ⊗[k] A}
    {v : A} (hv : IsRibbonElement k R v) (hF : IsFactorizable k R) {φ : A →ₗ[k] k}
    (hφ : IsRightIntegralOn k φ) :
    φ (TensorProduct.lid k A (φ.rTensor A (TensorProduct.comm k A A R * R))) =
      φ (Ring.inverse v) * φ v := by
  have hR := hv.toIsUniversalRMatrix
  have h := hv.apply_lid_rTensor_comm_mul_self hF (isLeftIntegralOn_comp_antipode_iff.mpr hφ)
  have e : TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A R * R) =
      TensorProduct.comm k A A (TensorProduct.comm k A A R * R) := by
    rw [map_antipode_mul, hR.map_antipode, comm_mul, TensorProduct.comm_comm, map_antipode_comm,
      hR.map_antipode]
  rw [comp_antipode_lid_rTensor, e, apply_lid_rTensor_comm] at h
  rw [h]
  simp [antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]

end Field

end Hopf
