/-
Translations by points and the adjoint action as convolution products.
-/
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Translations by points

The translations of functions by the points of an affine group scheme are convolution products
of the identity with constant maps.  Hence they compose as the points do, and the adjoint
action is an action of the group of points.  The conjugation is the contraction of an algebra map
`H → H ⊗ H`, whose contraction with a point derivation is the bracket.

## Main results

* `HopfAlgebra.PointDerivation.adjoint_adjoint`: `Ad g ∘ Ad h = Ad (g h)`.
* `HopfAlgebra.PointDerivation.exists_adjointCoaction`: the adjoint action is algebraic, with
  differential the bracket.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The constant map with the value of a point. -/
def constPoint (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.ofId k H).comp g

/-- Constant maps multiply as the points do. -/
theorem constPoint_mul (g h : H →ₐ[k] k) :
    toConv (constPoint (toConv g * toConv h).ofConv) =
      toConv (constPoint g) * toConv (constPoint h) := by
  simp only [constPoint, AlgHom.comp_convMul_distrib]

/-- Left translation is a convolution product. -/
theorem leftShift_eq (g : H →ₐ[k] k) :
    leftShift g = (toConv (constPoint g) * toConv (AlgHom.id k H)).ofConv := by
  refine AlgHom.ext fun f ↦ ?_
  rw [AlgHom.convMul_apply]
  simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [constPoint, Algebra.smul_def]

/-- Right translation is a convolution product. -/
theorem rightShift_eq (g : H →ₐ[k] k) :
    rightShift g = (toConv (AlgHom.id k H) * toConv (constPoint g)).ofConv := by
  refine AlgHom.ext fun f ↦ ?_
  rw [AlgHom.convMul_apply]
  simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [constPoint, Algebra.smul_def, mul_comm]

/-- An algebra map fixes constant maps. -/
theorem comp_constPoint (φ : H →ₐ[k] H) (g : H →ₐ[k] k) :
    φ.comp (constPoint g) = constPoint g :=
  AlgHom.ext fun f ↦ φ.commutes (g f)

/-- Two left translations compose to the translation by the product in the other order. -/
theorem leftShift_comp_leftShift (g h : H →ₐ[k] k) :
    (leftShift g).comp (leftShift h) = leftShift (toConv h * toConv g).ofConv := by
  conv_lhs => rw [leftShift_eq h, AlgHom.comp_convMul_distrib, comp_constPoint, AlgHom.comp_id,
    leftShift_eq g, toConv_ofConv, ← mul_assoc, ← constPoint_mul]
  rw [leftShift_eq]

/-- Two right translations compose to the translation by the product. -/
theorem rightShift_comp_rightShift (g h : H →ₐ[k] k) :
    (rightShift g).comp (rightShift h) = rightShift (toConv g * toConv h).ofConv := by
  conv_lhs => rw [rightShift_eq h, AlgHom.comp_convMul_distrib, comp_constPoint, AlgHom.comp_id,
    rightShift_eq g, toConv_ofConv, mul_assoc, ← constPoint_mul]
  rw [rightShift_eq]

/-- Left translations commute with right translations. -/
theorem rightShift_comp_leftShift (g h : H →ₐ[k] k) :
    (rightShift g).comp (leftShift h) = (leftShift h).comp (rightShift g) := by
  rw [leftShift_eq h, AlgHom.comp_convMul_distrib, comp_constPoint, AlgHom.comp_id,
    ← leftShift_eq h, rightShift_eq g, AlgHom.comp_convMul_distrib, comp_constPoint,
    AlgHom.comp_id, toConv_ofConv, leftShift_eq h, toConv_ofConv, mul_assoc]

/-- Translation by the unit is the identity. -/
theorem leftShift_one :
    leftShift (1 : WithConv (H →ₐ[k] k)).ofConv = AlgHom.id k H := by
  rw [leftShift_eq, show toConv (constPoint (1 : WithConv (H →ₐ[k] k)).ofConv) =
    (1 : WithConv (H →ₐ[k] H)) from WithConv.ofConv_injective (AlgHom.ext fun f ↦ rfl), one_mul]

/-- Translation by the unit is the identity. -/
theorem rightShift_one :
    rightShift (1 : WithConv (H →ₐ[k] k)).ofConv = AlgHom.id k H := by
  rw [rightShift_eq, show toConv (constPoint (1 : WithConv (H →ₐ[k] k)).ofConv) =
    (1 : WithConv (H →ₐ[k] H)) from WithConv.ofConv_injective (AlgHom.ext fun f ↦ rfl), mul_one]

/-- The inverse point is the inverse in the group of points. -/
theorem toConv_pointInv (g : H →ₐ[k] k) : toConv (pointInv g) = (toConv g)⁻¹ :=
  rfl

/-- The inverse of a product. -/
theorem pointInv_mul (g h : H →ₐ[k] k) :
    pointInv (toConv g * toConv h).ofConv =
      (toConv (pointInv h) * toConv (pointInv g)).ofConv := by
  rw [toConv_pointInv, toConv_pointInv, ← mul_inv_rev]
  rfl

/-- The inverse of the unit. -/
theorem pointInv_one :
    pointInv (1 : WithConv (H →ₐ[k] k)).ofConv = (1 : WithConv (H →ₐ[k] k)).ofConv :=
  show ((1 : WithConv (H →ₐ[k] k))⁻¹).ofConv = _ by rw [inv_one]

/-- Two conjugations compose to the conjugation by the product in the other order. -/
theorem conjugation_comp_conjugation (g h : H →ₐ[k] k) :
    (pointConjugation g).comp (pointConjugation h) =
      pointConjugation (toConv h * toConv g).ofConv := by
  simp only [pointConjugation]
  rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc (rightShift (pointInv g)),
    rightShift_comp_leftShift, AlgHom.comp_assoc, rightShift_comp_rightShift,
    ← AlgHom.comp_assoc, leftShift_comp_leftShift, pointInv_mul]

/-- A point moved back by the left translation. -/
theorem conjugation_pointInv_leftShift (g : H →ₐ[k] k) (f : H) :
    pointConjugation (pointInv g) (leftShift g f) = rightShift g f := by
  have hinv : pointInv (pointInv g) = g :=
    show (((toConv g)⁻¹)⁻¹).ofConv = g by rw [inv_inv]
  rw [pointConjugation, hinv, ← AlgHom.comp_apply, AlgHom.comp_assoc, rightShift_comp_leftShift,
    ← AlgHom.comp_assoc, leftShift_comp_leftShift, toConv_pointInv, mul_inv_cancel,
    leftShift_one, AlgHom.id_comp]

namespace PointDerivation

/-- The adjoint action is an action of the group of points. -/
theorem adjoint_adjoint (g h : H →ₐ[k] k) (ξ : PointDerivation k H) :
    adjoint g (adjoint h ξ) = adjoint (toConv g * toConv h).ofConv ξ :=
  ext fun f ↦ by
    rw [adjoint_apply, adjoint_apply, adjoint_apply, ← AlgHom.comp_apply,
      conjugation_comp_conjugation]

/-- The unit acts trivially. -/
theorem adjoint_one (ξ : PointDerivation k H) :
    adjoint (1 : WithConv (H →ₐ[k] k)).ofConv ξ = ξ :=
  ext fun f ↦ by
    rw [adjoint_apply, pointConjugation, pointInv_one, leftShift_one, rightShift_one,
      AlgHom.comp_id, AlgHom.id_apply]

/-- A point derivation changes sign under the antipode. -/
theorem toForm_antipode (ξ : PointDerivation k H) (f : H) :
    toForm k H ξ (antipode k f) = -toForm k H ξ f := by
  have e : ∀ t : H ⊗[k] H,
      toForm k H ξ (LinearMap.mul' k H ((antipode k (A := H)).lTensor H t)) =
        toForm k H ξ (antipode k (TensorProduct.lid k H ((counit (R := k)).rTensor H t))) +
          toForm k H ξ (TensorProduct.rid k H ((counit (R := k)).lTensor H t)) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul a b => simp [toForm_mul]; ring
  have h := e (comul f)
  rw [mul_antipode_lTensor_comul_apply, lTensor_counit_comul, rTensor_counit_comul,
    Algebra.algebraMap_eq_smul_one, map_smul, toForm_one, smul_zero] at h
  simpa [add_eq_zero_iff_eq_neg] using h.symm

end PointDerivation

variable (k H) in
/-- The algebra map `H → H ⊗ H` whose contraction with a point is the conjugation by it. -/
def conjugationCoaction : H →ₐ[k] H ⊗[k] H :=
  (toConv (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)) *
    (toConv (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)) *
      toConv ((Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)).comp
        (antipodeAlgHom k H)))).ofConv

/-- The contraction of the conjugation coaction with a point. -/
theorem rid_lTensor_conjugationCoaction (g : H →ₐ[k] k) (f : H) :
    TensorProduct.rid k H (g.toLinearMap.lTensor H (conjugationCoaction k H f)) =
      pointConjugation g f := by
  let E : H ⊗[k] H →ₐ[k] H :=
    (Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) g)
  have hE : ∀ t, E t = TensorProduct.rid k H (g.toLinearMap.lTensor H t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [E]
  have hL : E.comp Algebra.TensorProduct.includeLeft = AlgHom.id k H :=
    AlgHom.ext fun a ↦ by simp [E]
  have hR : E.comp Algebra.TensorProduct.includeRight = constPoint g :=
    AlgHom.ext fun a ↦ by simp [E, constPoint, Algebra.algebraMap_eq_smul_one]
  have key : E.comp (conjugationCoaction k H) = pointConjugation g := by
    rw [conjugationCoaction, AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib, hR, hL,
      ← AlgHom.comp_assoc, hR, show (constPoint g).comp (antipodeAlgHom k H) =
        constPoint (pointInv g) from rfl, toConv_ofConv, pointConjugation, rightShift_eq,
      AlgHom.comp_convMul_distrib, AlgHom.comp_id, comp_constPoint, leftShift_eq,
      toConv_ofConv, mul_assoc]
  rw [← hE, ← key]
  rfl

/-- The contraction of the conjugation coaction with two point derivations is their bracket. -/
theorem pointDerivation_tmul_conjugationCoaction (ξ η : PointDerivation k H) (f : H) :
    PointDerivation.toForm k H ξ (TensorProduct.lid k H
        ((PointDerivation.toForm k H η).rTensor H (conjugationCoaction k H f))) =
      PointDerivation.toForm k H ⁅ξ, η⁆ f := by
  let ξ' := PointDerivation.toForm k H ξ
  let η' := PointDerivation.toForm k H η
  let Λ : H ⊗[k] H →ₗ[k] k := ξ' ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ η'.rTensor H
  let T : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    LinearMap.mul' k (H ⊗[k] H) ∘ₗ
      TensorProduct.map (TensorProduct.mk k H H 1) ((antipode k (A := H)).lTensor H)
  have hT : ∀ a : H, conjugationCoaction k H a = T ((comul (R := k)).lTensor H (comul a)) := by
    intro a
    rw [conjugationCoaction, ofConv_toConv, AlgHom.convMul_apply]
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c =>
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.convMul_apply, LinearMap.lTensor_tmul]
      induction comul (R := k) c using TensorProduct.induction_on with
      | zero => simp [T]
      | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
      | tmul d e => simp [T]
  have hΛ : ∀ a : H, ∀ t : H ⊗[k] H, Λ (T (a ⊗ₜ t)) =
      ξ' a * η' (TensorProduct.rid k H ((counit (R := k)).lTensor H t)) -
        counit (R := k) a * LinearMap.mul' k k (TensorProduct.map η' ξ' t) := by
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]; ring
    | tmul b c =>
      simp [T, Λ, ξ', η', PointDerivation.toForm_mul, PointDerivation.toForm_antipode]
      ring
  have hU : ∀ u : H ⊗[k] H, Λ (T ((comul (R := k)).lTensor H u)) =
      LinearMap.mul' k k (TensorProduct.map ξ' η' u) -
        (toConv η' * toConv ξ').ofConv (TensorProduct.lid k H ((counit (R := k)).rTensor H u)) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; ring
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, hΛ, lTensor_counit_comul]
      simp [LinearMap.convMul_apply]
  change Λ (conjugationCoaction k H f) = _
  rw [hT, hU, rTensor_counit_comul, PointDerivation.toForm_lie]
  simp [ξ', η', LinearMap.convMul_apply]

section Coaction

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The evaluation of functions on the Lie algebra is surjective. -/
theorem PointDerivation.exists_toForm_eq [Algebra.FiniteType k H]
    (l : Module.Dual k (PointDerivation k H)) : ∃ f, ∀ η, toForm k H η f = l η := by
  have hs : Function.Surjective (toForm k H).flip :=
    LinearMap.flip_surjective_iff₁.mpr fun ξ η h ↦ ext (LinearMap.congr_fun h)
  obtain ⟨f, hf⟩ := hs l
  exact ⟨f, fun η ↦ LinearMap.congr_fun hf η⟩

/-- The adjoint action is algebraic, and its differential is the bracket. -/
theorem PointDerivation.exists_adjointCoaction [Algebra.FiniteType k H] :
    ∃ Φ : PointDerivation k H →ₗ[k] PointDerivation k H ⊗[k] H,
      (∀ g : H →ₐ[k] k, ∀ η, TensorProduct.rid k _
        (g.toLinearMap.lTensor _ (Φ η)) = adjoint g η) ∧
      ∀ ξ η : PointDerivation k H, TensorProduct.rid k _
        ((toForm k H ξ).lTensor _ (Φ η)) = ⁅ξ, η⁆ := by
  let b := Module.finBasis k (PointDerivation k H)
  choose f hf using fun i ↦ exists_toForm_eq (b.coord i)
  let c : Fin _ → PointDerivation k H →ₗ[k] H := fun i ↦
    (TensorProduct.lid k H).toLinearMap ∘ₗ
      (LinearMap.applyₗ (conjugationCoaction k H (f i))) ∘ₗ
        (LinearMap.rTensorHom H) ∘ₗ toForm k H
  let Φ : PointDerivation k H →ₗ[k] PointDerivation k H ⊗[k] H :=
    ∑ i, (TensorProduct.mk k _ H (b i)) ∘ₗ c i
  have hΦ : ∀ (φ : H →ₗ[k] k) η,
      TensorProduct.rid k _ (φ.lTensor _ (Φ η)) = ∑ i, φ (c i η) • b i := fun φ η ↦ by
    simp [Φ, map_sum]
  have hsum : ∀ η : PointDerivation k H, ∑ i, toForm k H η (f i) • b i = η := fun η ↦ by
    simp [hf, b.sum_repr η]
  refine ⟨Φ, fun g η ↦ ?_, fun ξ η ↦ ?_⟩
  · rw [hΦ]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (hsum (adjoint g η))
    rw [adjoint_apply, ← rid_lTensor_conjugationCoaction]
    congr 1
    simp only [c, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearEquiv.coe_coe,
      LinearMap.coe_rTensorHom]
    induction conjugationCoaction k H (f i) using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u v => simp [mul_comm]
  · rw [hΦ]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (hsum ⁅ξ, η⁆)
    rw [← pointDerivation_tmul_conjugationCoaction]
    rfl

end Coaction

end HopfAlgebra
