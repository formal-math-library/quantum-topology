/-
The q-difference operator attached to one of the three A-curves of a genus two surface.
-/
import Canon.Lemmas.GenusTwoDAHA.EigenFamily

/-!
# The q-difference knot operator

On a field with elements `x`, `y`, `z` and two commuting shifts, the first multiplying `y` and the
second `z` by `s`, the four-term operator of Arthamonov and Shakirov is a knot operator for
`x + x⁻¹`, `y + y⁻¹` and `z + z⁻¹`. Writing `Y = y^a`, `Z = z^b` for the signs `a`, `b` of a term
absorbs the signs of its coefficient, since `a / (y - y⁻¹) = 1 / (Y - Y⁻¹)`.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {F : Type*} [Field F] [Algebra K F]

/-- The coefficient of the term with signed variables `Y` and `Z`. -/
def knotCoeff (U x Y Z : F) : F :=
  (1 - U * x * Y * Z) * (1 - U * x⁻¹ * Y * Z) / (U * Y * Z * (Y - Y⁻¹) * (Z - Z⁻¹))

/-- The operator with the four signed terms in the shifts `σ` of `y` and `τ` of `z`. -/
def fourTermOperator (U x y z : F) (σ τ : F ≃ₐ[K] F) : F →ₗ[K] F :=
  LinearMap.mulLeft K (knotCoeff U x y z) ∘ₗ (τ.trans σ).toLinearMap +
    LinearMap.mulLeft K (knotCoeff U x y z⁻¹) ∘ₗ (τ.symm.trans σ).toLinearMap +
    LinearMap.mulLeft K (knotCoeff U x y⁻¹ z) ∘ₗ (τ.trans σ.symm).toLinearMap +
    LinearMap.mulLeft K (knotCoeff U x y⁻¹ z⁻¹) ∘ₗ (τ.symm.trans σ.symm).toLinearMap

/-- The operator as a sum of four products. -/
theorem fourTermOperator_apply (U x y z : F) (σ τ : F ≃ₐ[K] F) (f : F) :
    fourTermOperator U x y z σ τ f =
      knotCoeff U x y z * σ (τ f) + knotCoeff U x y z⁻¹ * σ (τ.symm f) +
        knotCoeff U x y⁻¹ z * σ.symm (τ f) + knotCoeff U x y⁻¹ z⁻¹ * σ.symm (τ.symm f) := by
  simp [fourTermOperator]

/-- The cubic identity for one shifted term. -/
theorem shifted_cubic {S Y : F} (hS : S ≠ 0) (hY : Y ≠ 0) (c g : F) :
    c * ((S * Y + (S * Y)⁻¹) * ((S * Y + (S * Y)⁻¹) * g)) -
        (S + S⁻¹) * ((Y + Y⁻¹) * (c * ((S * Y + (S * Y)⁻¹) * g))) +
      (Y + Y⁻¹) * ((Y + Y⁻¹) * (c * g)) + (S - S⁻¹) ^ 2 * (c * g) = 0 := by
  field_simp
  ring

/-- The value of the operator on the product of a function of `y` and a function of `z` with
given shifts. -/
theorem fourTermOperator_mul_apply {U x y z : F} {σ τ : F ≃ₐ[K] F} {f g fp fm gp gm : F}
    (hf : σ f = fp) (hf' : σ.symm f = fm) (hτf : τ f = f) (hτf' : τ.symm f = f)
    (hg : σ gp = gp) (hg' : σ gm = gm) (hgs : σ.symm gp = gp) (hgs' : σ.symm gm = gm)
    (hτg : τ g = gp) (hτg' : τ.symm g = gm) :
    fourTermOperator U x y z σ τ (f * g) =
      knotCoeff U x y z * (fp * gp) + knotCoeff U x y z⁻¹ * (fp * gm) +
        knotCoeff U x y⁻¹ z * (fm * gp) + knotCoeff U x y⁻¹ z⁻¹ * (fm * gm) := by
  simp [fourTermOperator_apply, hf, hf', hτf, hτf', hg, hg', hgs, hgs', hτg, hτg']

/-- The four-term operator is a knot operator. -/
theorem isKnotOperator_fourTermOperator {s u : K} (hs : s ≠ 0) (hu : u ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (hy2 : y ^ 2 ≠ 1) (hz2 : z ^ 2 ≠ 1) {σ τ : F ≃ₐ[K] F}
    (σx : σ x = x) (σy : σ y = algebraMap K F s * y) (σz : σ z = z)
    (τx : τ x = x) (τy : τ y = y) (τz : τ z = algebraMap K F s * z) :
    IsKnotOperator s u (x + x⁻¹) (y + y⁻¹) (z + z⁻¹)
      (fourTermOperator (algebraMap K F u) x y z σ τ) := by
  set U := algebraMap K F u with hU
  set S := algebraMap K F s with hS
  have hS0 : S ≠ 0 := by simpa [hS] using hs
  have hU0 : U ≠ 0 := by simpa [hU] using hu
  have σx' : σ.symm x = x := σ.symm_apply_eq.mpr σx.symm
  have σz' : σ.symm z = z := σ.symm_apply_eq.mpr σz.symm
  have τx' : τ.symm x = x := τ.symm_apply_eq.mpr τx.symm
  have τy' : τ.symm y = y := τ.symm_apply_eq.mpr τy.symm
  have σy' : σ.symm y = S⁻¹ * y := σ.symm_apply_eq.mpr (by
    rw [map_mul, map_inv₀, hS, AlgEquiv.commutes, σy, inv_mul_cancel_left₀ hS0])
  have τz' : τ.symm z = S⁻¹ * z := τ.symm_apply_eq.mpr (by
    rw [map_mul, map_inv₀, hS, AlgEquiv.commutes, τz, inv_mul_cancel_left₀ hS0])
  have hσS : σ S = S := σ.commutes s
  have hτS : τ S = S := τ.commutes s
  have hσS' : σ.symm S = S := σ.symm.commutes s
  have hτS' : τ.symm S = S := τ.symm.commutes s
  have σp : σ (y + y⁻¹) = S * y + (S * y)⁻¹ := by simp [σy]
  have σp' : σ.symm (y + y⁻¹) = S * y⁻¹ + (S * y⁻¹)⁻¹ := by
    rw [map_add, map_inv₀, σy']; simp only [mul_inv, inv_inv]; ring
  have τq : τ (z + z⁻¹) = S * z + (S * z)⁻¹ := by simp [τz]
  have τq' : τ.symm (z + z⁻¹) = S * z⁻¹ + (S * z⁻¹)⁻¹ := by
    rw [map_add, map_inv₀, τz']; simp only [mul_inv, inv_inv]; ring
  have hy1 : y ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hy2
  have hz1 : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz2
  have hy3 : 1 - y ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy2)
  have hz3 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz2)
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fourTermOperator_apply, map_mul, map_add, map_inv₀, σx, σx', τx, τx']
    ring
  · simp only [fourTermOperator_apply, Algebra.smul_def, map_mul, map_add, map_sub, map_pow, map_inv₀,
      σy, σy', τy, τy', ← hS]
    have h₁ := shifted_cubic hS0 hy (knotCoeff U x y z) (σ (τ f))
    have h₂ := shifted_cubic hS0 hy (knotCoeff U x y z⁻¹) (σ (τ.symm f))
    have h₃ := shifted_cubic hS0 (inv_ne_zero hy) (knotCoeff U x y⁻¹ z) (σ.symm (τ f))
    have h₄ := shifted_cubic hS0 (inv_ne_zero hy) (knotCoeff U x y⁻¹ z⁻¹) (σ.symm (τ.symm f))
    simp only [mul_inv, inv_inv] at h₁ h₂ h₃ h₄ ⊢
    linear_combination h₁ + h₂ + h₃ + h₄
  · simp only [fourTermOperator_apply, Algebra.smul_def, map_mul, map_add, map_sub, map_pow, map_inv₀,
      σz, σz', τz, τz', hσS, hσS', ← hS]
    have h₁ := shifted_cubic hS0 hz (knotCoeff U x y z) (σ (τ f))
    have h₂ := shifted_cubic hS0 (inv_ne_zero hz) (knotCoeff U x y z⁻¹) (σ (τ.symm f))
    have h₃ := shifted_cubic hS0 hz (knotCoeff U x y⁻¹ z) (σ.symm (τ f))
    have h₄ := shifted_cubic hS0 (inv_ne_zero hz) (knotCoeff U x y⁻¹ z⁻¹) (σ.symm (τ.symm f))
    simp only [mul_inv, inv_inv] at h₁ h₂ h₃ h₄ ⊢
    linear_combination h₁ + h₂ + h₃ + h₄
  · simp only [fourTermOperator_apply, map_one, mul_one, Algebra.smul_def, eigenValue, zpow_zero,
      one_mul, map_add, map_inv₀, ← hU]
    simp only [knotCoeff]
    field_simp
    ring
  · simp only [fourTermOperator_apply, τy, τy', map_add, map_inv₀, Algebra.smul_def, eigenValue,
      zpow_one, map_mul, σy, σy', ← hU, ← hS]
    simp only [knotCoeff]
    field_simp
    ring
  · simp only [fourTermOperator_apply, τz, τz', map_add, map_inv₀, Algebra.smul_def, eigenValue,
      zpow_one, map_mul, σz, σz', hσS, hσS', ← hU, ← hS]
    simp only [knotCoeff]
    field_simp
    ring
  · have := fourTermOperator_mul_apply (U := U) (x := x) (y := y) (z := z) (σ := σ) (τ := τ) σp σp'
      (by simp [τy]) (by simp [τy']) (gp := S * z + (S * z)⁻¹) (gm := S * z⁻¹ + (S * z⁻¹)⁻¹)
      (by simp [σz, hσS]) (by simp [σz, hσS]) (by simp [σz', hσS']) (by simp [σz', hσS'])
      τq τq'
    rw [mul_comm (z + z⁻¹) (y + y⁻¹), this]
    simp only [Algebra.smul_def, eigenValue, zpow_ofNat, map_add, map_sub, map_mul, map_pow,
      map_inv₀, ← hU, ← hS, knotCoeff]
    field_simp
    ring

end GenusTwoDAHA
