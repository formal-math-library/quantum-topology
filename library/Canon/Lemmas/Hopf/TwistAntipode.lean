import Canon.Lemmas.Hopf.TensorLegs
import Canon.Lemmas.Hopf.TwistLegs
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The antipode of a Hopf algebra twisted by a cocycle

For a Hopf algebra `A` with antipode `S` and an invertible `φ = ∑ φ₁ ⊗ φ₂` in `A ⊗ A`
satisfying the cocycle condition, the element `u = ∑ φ₁ S(φ₂)` (`Hopf.TwistLegs.twistU`) is
invertible, with inverse `∑ S(φ̄₁) φ̄₂` where `φ⁻¹ = ∑ φ̄₁ ⊗ φ̄₂` (`Hopf.TwistLegs.twistV`), and
`a ↦ u S(a) u⁻¹` (`Hopf.TwistLegs.twistAntipode`) satisfies the two laws of an antipode for the
twisted coproduct `a ↦ φ Δ(a) φ⁻¹`.
-/

open TensorProduct

namespace Hopf.TwistLegs

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [HopfAlgebra k A]

section Antipode

variable (φ : (A ⊗[k] A)ˣ)

/-- The element `∑ φ₁ S(φ₂)` of `A`, for `φ = ∑ φ₁ ⊗ φ₂`. -/
def twistU : A :=
  LinearMap.mul' k A ((HopfAlgebra.antipode k (A := A)).lTensor A (φ : A ⊗[k] A))

/-- The element `∑ S(φ̄₁) φ̄₂` of `A`, for `φ⁻¹ = ∑ φ̄₁ ⊗ φ̄₂`. -/
def twistV : A :=
  LinearMap.mul' k A ((HopfAlgebra.antipode k (A := A)).rTensor A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A))

/-- For the antipode `S`, the map `a ⊗ b ↦ a * S b` is the multiplication applied after `S` on the
second leg. -/
theorem mulInsertTwo_id_one (x : A ⊗[k] A) :
    mulInsertTwo LinearMap.id 1 (HopfAlgebra.antipode k (A := A)) x =
      LinearMap.mul' k A ((HopfAlgebra.antipode k (A := A)).lTensor A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For the antipode `S`, the map `a ⊗ b ↦ S a * b` is the multiplication applied after `S` on the
first leg. -/
theorem mulInsertTwo_one_id (x : A ⊗[k] A) :
    mulInsertTwo (HopfAlgebra.antipode k (A := A)) 1 LinearMap.id x =
      LinearMap.mul' k A ((HopfAlgebra.antipode k (A := A)).rTensor A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The left antipode law in leg notation: the map `a ⊗ b ↦ S a * b` sends the coproduct of `a` to
`ε a • 1`. -/
theorem antipode_law_left (a : A) :
    mulInsertTwo (HopfAlgebra.antipode k (A := A)) 1 LinearMap.id (Bialgebra.comulAlgHom k A a) =
      Bialgebra.counitAlgHom k A a • (1 : A) := by
  rw [mulInsertTwo_one_id, Bialgebra.comulAlgHom_apply,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The right antipode law in leg notation: the map `a ⊗ b ↦ a * S b` sends the coproduct of `a` to
`ε a • 1`. -/
theorem antipode_law_right (a : A) :
    mulInsertTwo LinearMap.id 1 (HopfAlgebra.antipode k (A := A)) (Bialgebra.comulAlgHom k A a) =
      Bialgebra.counitAlgHom k A a • (1 : A) := by
  rw [mulInsertTwo_id_one, Bialgebra.comulAlgHom_apply,
    HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
  rfl

variable {φ}

/-- For a cocycle `φ`, the two elements `(ε ⊗ id)(φ)` and `(id ⊗ ε)(φ)` agree. -/
theorem e2_eq_e1 (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    e2 k A (φ : A ⊗[k] A) = e1 k A (φ : A ⊗[k] A) := by
  rw [e2_eq_algebraMap hφ, e1_eq_algebraMap hφ, e2_eq_algebraMap hφ]
  simp

/-- `∑ φ₁ S(φ₂)` times `∑ S(φ̄₁) φ̄₂` is `1`, for a cocycle `φ`. -/
theorem twistU_mul_twistV (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    twistU φ * twistV φ = 1 := by
  have hS := HopfAlgebra.antipode_mul_antidistrib (R := k) (A := A)
  have h1 : twistU φ * twistV φ =
      mulInsertThree LinearMap.id (twistU φ) (HopfAlgebra.antipode k (A := A)) (twistV φ) LinearMap.id
        (1 : (A ⊗[k] A) ⊗[k] A) := by
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, mulInsertThree_tmul]
    simp
  have hc : i23 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i12 k A (φ : A ⊗[k] A) =
      d2 k A (φ : A ⊗[k] A) * d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
    have h23 : i23 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i23 k A (φ : A ⊗[k] A) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hd1 : d1 k A (φ : A ⊗[k] A) * d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc i23 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i12 k A (φ : A ⊗[k] A)
        = i23 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * (i12 k A (φ : A ⊗[k] A) *
            d1 k A (φ : A ⊗[k] A)) * d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
          rw [mul_assoc, mul_assoc, hd1, mul_one]
      _ = d2 k A (φ : A ⊗[k] A) * d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
          rw [hφ, ← mul_assoc, h23, one_mul]
  rw [h1, twistU, twistV, ← mulInsertTwo_id_one, ← mulInsertTwo_one_id,
    mulInsertThree_mid_mulInsertTwo_left _ _ hS, mulInsertThree_mid_mulInsertTwo_right _ _ hS,
    mul_one]
  refine (congrArg _ hc).trans ?_
  refine (mulInsertThree_mid_comulLast_mul (HopfAlgebra.antipode k (A := A)) 1 1
    (Bialgebra.comulAlgHom k A) (Bialgebra.counitAlgHom k A) hS antipode_law_left
    (φ : A ⊗[k] A) _).trans ?_
  have h2 := mulInsertThree_mid_mul_map_comul (HopfAlgebra.antipode k (A := A)) 1 1
    (Bialgebra.comulAlgHom k A) (Bialgebra.counitAlgHom k A) hS antipode_law_right
    ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) 1
  rw [one_mul] at h2
  refine (congrArg (_ * ·) h2).trans ?_
  have h3 : mulInsertThree LinearMap.id (1 : A) (HopfAlgebra.antipode k (A := A)) 1 LinearMap.id
      (1 : (A ⊗[k] A) ⊗[k] A) = 1 := by
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, mulInsertThree_tmul]
    simp
  rw [h3, one_mul]
  change e2 k A (φ : A ⊗[k] A) * e1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) = 1
  rw [e2_eq_e1 hφ, ← map_mul, Units.mul_inv, map_one]

/-- `∑ S(φ̄₁) φ̄₂` times `∑ φ₁ S(φ₂)` is `1`, for a cocycle `φ`. -/
theorem twistV_mul_twistU (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    twistV φ * twistU φ = 1 := by
  have hS := HopfAlgebra.antipode_mul_antidistrib (R := k) (A := A)
  have h1 : twistV φ * twistU φ =
      mulInsertThree (HopfAlgebra.antipode k (A := A)) (twistV φ) LinearMap.id (twistU φ)
        (HopfAlgebra.antipode k (A := A)) (1 : (A ⊗[k] A) ⊗[k] A) := by
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, mulInsertThree_tmul]
    simp
  have hc : i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i23 k A (φ : A ⊗[k] A) =
      d1 k A (φ : A ⊗[k] A) * d2 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
    have h12 : i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i12 k A (φ : A ⊗[k] A) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hd2 : d2 k A (φ : A ⊗[k] A) * d2 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i23 k A (φ : A ⊗[k] A)
        = i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * (i23 k A (φ : A ⊗[k] A) *
            d2 k A (φ : A ⊗[k] A)) * d2 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
          rw [mul_assoc, mul_assoc, hd2, mul_one]
      _ = d1 k A (φ : A ⊗[k] A) * d2 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
          rw [← hφ, ← mul_assoc, h12, one_mul]
  rw [h1, twistU, twistV, ← mulInsertTwo_id_one, ← mulInsertTwo_one_id,
    mulInsertThree_outer_mulInsertTwo_left _ _ hS, mulInsertThree_outer_mulInsertTwo_right _ _ hS,
    mul_one]
  refine (congrArg _ hc).trans ?_
  refine (mulInsertThree_outer_map_comul_mul (HopfAlgebra.antipode k (A := A))
    (HopfAlgebra.antipode k (A := A)) 1 1 (Bialgebra.comulAlgHom k A) (Bialgebra.counitAlgHom k A)
    hS hS antipode_law_left (φ : A ⊗[k] A) _).trans ?_
  have h2 := mulInsertThree_outer_mul_comulLast (HopfAlgebra.antipode k (A := A))
    (HopfAlgebra.antipode k (A := A)) 1 1 (Bialgebra.comulAlgHom k A) (Bialgebra.counitAlgHom k A)
    hS hS antipode_law_right ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) 1
  rw [one_mul] at h2
  refine (congrArg (· * _) h2).trans ?_
  have h3 : mulInsertThree (HopfAlgebra.antipode k (A := A)) (1 : A) LinearMap.id 1
      (HopfAlgebra.antipode k (A := A)) (1 : (A ⊗[k] A) ⊗[k] A) = 1 := by
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, mulInsertThree_tmul]
    simp
  rw [h3, mul_one, ← hS]
  change HopfAlgebra.antipode k (e1 k A (φ : A ⊗[k] A) *
    e2 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)) = 1
  rw [← e2_eq_e1 hφ, ← map_mul, Units.mul_inv, map_one, HopfAlgebra.antipode_one]

variable (φ)

/-- The map `a ↦ u S(a) v`, with `u = ∑ φ₁ S(φ₂)` and `v = ∑ S(φ̄₁) φ̄₂`: the antipode of the
twisted coproduct when `φ` is a cocycle, in which case `v = u⁻¹`. -/
def twistAntipode : A →ₗ[k] A :=
  LinearMap.mulLeft k (twistU φ) ∘ₗ LinearMap.mulRight k (twistV φ) ∘ₗ HopfAlgebra.antipode k (A := A)

/-- The twisted antipode sends `a` to `twistU φ * (S a * twistV φ)`, with `S` the antipode. -/
theorem twistAntipode_apply (a : A) :
    twistAntipode φ a = twistU φ * (HopfAlgebra.antipode k a * twistV φ) := rfl

variable {φ}

/-- The first law of an antipode for the twisted coproduct and `a ↦ u S(a) u⁻¹`. -/
theorem mul_twistAntipode_rTensor_twistComul
    (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) (a : A) :
    LinearMap.mul' k A ((twistAntipode φ).rTensor A (twistComul φ a)) =
      algebraMap k A (Coalgebra.counit a) := by
  have hS := HopfAlgebra.antipode_mul_antidistrib (R := k) (A := A)
  have key : ∀ x : A ⊗[k] A, LinearMap.mul' k A ((twistAntipode φ).rTensor A x) =
      twistU φ * mulInsertTwo (HopfAlgebra.antipode k (A := A)) (twistV φ) LinearMap.id x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [twistAntipode_apply, mul_assoc]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  have h := twist_antipode_left (HopfAlgebra.antipode k (A := A)) 1 (Bialgebra.comulAlgHom k A)
    (Bialgebra.counitAlgHom k A) φ⁻¹ hS antipode_law_left a
  rw [mulInsertTwo_one_id, conjHom_apply, inv_inv] at h
  rw [key, twistComul_apply]
  refine (congrArg (twistU φ * ·) h).trans ?_
  rw [mul_smul_comm]
  change _ • (twistU φ * twistV φ) = _
  rw [twistU_mul_twistV hφ, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The second law of an antipode for the twisted coproduct and `a ↦ u S(a) u⁻¹`. -/
theorem mul_twistAntipode_lTensor_twistComul
    (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) (a : A) :
    LinearMap.mul' k A ((twistAntipode φ).lTensor A (twistComul φ a)) =
      algebraMap k A (Coalgebra.counit a) := by
  have hS := HopfAlgebra.antipode_mul_antidistrib (R := k) (A := A)
  have key : ∀ x : A ⊗[k] A, LinearMap.mul' k A ((twistAntipode φ).lTensor A x) =
      mulInsertTwo LinearMap.id (twistU φ) (HopfAlgebra.antipode k (A := A)) x * twistV φ := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [twistAntipode_apply, mul_assoc]
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  have h := twist_antipode_right (HopfAlgebra.antipode k (A := A)) 1 (Bialgebra.comulAlgHom k A)
    (Bialgebra.counitAlgHom k A) φ⁻¹ hS antipode_law_right a
  rw [inv_inv, mulInsertTwo_id_one, conjHom_apply, inv_inv] at h
  rw [key, twistComul_apply]
  refine (congrArg (· * twistV φ) h).trans ?_
  rw [smul_mul_assoc]
  change _ • (twistU φ * twistV φ) = _
  rw [twistU_mul_twistV hφ, Algebra.algebraMap_eq_smul_one]
  rfl

end Antipode

end Hopf.TwistLegs
