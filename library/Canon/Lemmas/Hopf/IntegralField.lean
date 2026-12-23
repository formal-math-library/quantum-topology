/-
Integrals of a finite-dimensional Hopf algebra over a field: existence, uniqueness up to a
scalar, the antipode, the pairing, the distinguished character and unimodularity.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.Radford

/-!
# Integrals of finite-dimensional Hopf algebras over a field

The Larson–Sweedler theorem of `Canon.Lemmas.Hopf.LarsonSweedler`, stated for the integrals of
`Canon.Hopf.Integral`. Let `H` be a finite-dimensional Hopf algebra over a field `k`.

* There is a nonzero left integral in `H`, and every left integral is a multiple of it; the same
  holds for right integrals in `H` and for left and right integrals on `H`.
* The antipode exchanges left and right integrals, in `H` and on `H`, in both directions.
* A nonzero integral on `H` does not vanish on a nonzero integral in `H`.
* A nonzero left integral `Λ` has a distinguished character `α` with `Λ * x = α x • Λ`, and `H`
  is unimodular exactly when `α` is the counit, exactly when some nonzero left integral is a
  right integral, exactly when every left integral is a right integral.
* Radford's formula: a left integral `σ` on `H` satisfies
  `σ ((∑ α x₂ • x₁) * y) = σ (y * S (S x))`. So `H` is unimodular exactly when a nonzero left
  integral `σ` on `H` satisfies `σ (x * y) = σ (y * S (S x))`, exactly when a nonzero right
  integral `φ` on `H` satisfies `φ (x * y) = φ (S (S y) * x)`.
-/

open Coalgebra HopfAlgebra

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### Existence and uniqueness -/

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a nonzero left integral in it. -/
theorem exists_isLeftIntegral_ne_zero : ∃ Λ : H, Λ ≠ 0 ∧ IsLeftIntegral k Λ :=
  exists_leftIntegral_ne_zero

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a nonzero right integral in it. -/
theorem exists_isRightIntegral_ne_zero : ∃ Λ : H, Λ ≠ 0 ∧ IsRightIntegral k Λ :=
  exists_rightIntegral_ne_zero

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a nonzero left integral on it. -/
theorem exists_isLeftIntegralOn_ne_zero : ∃ φ : H →ₗ[k] k, φ ≠ 0 ∧ IsLeftIntegralOn k φ :=
  exists_leftIntegralOn_ne_zero

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a nonzero right integral on it. -/
theorem exists_isRightIntegralOn_ne_zero : ∃ φ : H →ₗ[k] k, φ ≠ 0 ∧ IsRightIntegralOn k φ :=
  exists_rightIntegralOn_ne_zero

/-- In a finite-dimensional Hopf algebra over a field, every left integral is a scalar multiple
of a given nonzero one. -/
theorem IsLeftIntegral.exists_eq_smul {Λ Λ' : H} (hΛ : IsLeftIntegral k Λ) (h0 : Λ ≠ 0)
    (hΛ' : IsLeftIntegral k Λ') : ∃ c : k, Λ' = c • Λ :=
  leftIntegral_eq_smul h0 hΛ hΛ'

/-- In a finite-dimensional Hopf algebra over a field, every right integral is a scalar multiple
of a given nonzero one. -/
theorem IsRightIntegral.exists_eq_smul {Λ Λ' : H} (hΛ : IsRightIntegral k Λ) (h0 : Λ ≠ 0)
    (hΛ' : IsRightIntegral k Λ') : ∃ c : k, Λ' = c • Λ :=
  rightIntegral_eq_smul h0 hΛ hΛ'

/-- On a finite-dimensional Hopf algebra over a field, every left integral is a scalar multiple
of a given nonzero one. -/
theorem IsLeftIntegralOn.exists_eq_smul {φ ψ : H →ₗ[k] k} (hφ : IsLeftIntegralOn k φ)
    (h0 : φ ≠ 0) (hψ : IsLeftIntegralOn k ψ) : ∃ c : k, ψ = c • φ :=
  leftIntegralOn_eq_smul h0 hφ hψ

/-- On a finite-dimensional Hopf algebra over a field, every right integral is a scalar multiple
of a given nonzero one. -/
theorem IsRightIntegralOn.exists_eq_smul {φ ψ : H →ₗ[k] k} (hφ : IsRightIntegralOn k φ)
    (h0 : φ ≠ 0) (hψ : IsRightIntegralOn k ψ) : ∃ c : k, ψ = c • φ :=
  rightIntegralOn_eq_smul h0 hφ hψ

/-! ### The antipode -/

/-- In a finite-dimensional Hopf algebra over a field, `S Λ` is a right integral exactly when
`Λ` is a left integral. -/
theorem isRightIntegral_antipode_iff {Λ : H} :
    IsRightIntegral k (antipode k Λ) ↔ IsLeftIntegral k Λ := by
  refine ⟨fun h x => ?_, fun h => h.antipode (antipode_bijective k H).2⟩
  apply antipode_injective k H
  rw [antipode_mul_antidistrib, h, map_smul, counit_antipode]

/-- In a finite-dimensional Hopf algebra over a field, `S Λ` is a left integral exactly when
`Λ` is a right integral. -/
theorem isLeftIntegral_antipode_iff {Λ : H} :
    IsLeftIntegral k (antipode k Λ) ↔ IsRightIntegral k Λ := by
  refine ⟨fun h x => ?_, fun h => h.antipode (antipode_bijective k H).2⟩
  apply antipode_injective k H
  rw [antipode_mul_antidistrib, h, map_smul, counit_antipode]

/-- On a finite-dimensional Hopf algebra over a field, `φ ∘ S` is a right integral exactly when
`φ` is a left integral. -/
theorem isRightIntegralOn_comp_antipode_iff {φ : H →ₗ[k] k} :
    IsRightIntegralOn k (φ ∘ₗ antipode k) ↔ IsLeftIntegralOn k φ := by
  refine ⟨fun h => ?_, fun h => h.comp_antipode (antipode_injective k H)⟩
  obtain ⟨ψ, hψ0, hψ⟩ := exists_isLeftIntegralOn_ne_zero k H
  have h0 : ψ ∘ₗ antipode k ≠ 0 := fun h' => hψ0 (comp_antipode_injective (by simpa using h'))
  obtain ⟨c, hc⟩ := (hψ.comp_antipode (antipode_injective k H)).exists_eq_smul h0 h
  have h1 : φ = c • ψ := comp_antipode_injective (by simpa [LinearMap.smul_comp] using hc)
  rw [h1]
  exact hψ.smul c

/-- On a finite-dimensional Hopf algebra over a field, `φ ∘ S` is a left integral exactly when
`φ` is a right integral. -/
theorem isLeftIntegralOn_comp_antipode_iff {φ : H →ₗ[k] k} :
    IsLeftIntegralOn k (φ ∘ₗ antipode k) ↔ IsRightIntegralOn k φ := by
  refine ⟨fun h => ?_, fun h => h.comp_antipode (antipode_injective k H)⟩
  obtain ⟨ψ, hψ0, hψ⟩ := exists_isRightIntegralOn_ne_zero k H
  have h0 : ψ ∘ₗ antipode k ≠ 0 := fun h' => hψ0 (comp_antipode_injective (by simpa using h'))
  obtain ⟨c, hc⟩ := (hψ.comp_antipode (antipode_injective k H)).exists_eq_smul h0 h
  have h1 : φ = c • ψ := comp_antipode_injective (by simpa [LinearMap.smul_comp] using hc)
  rw [h1]
  exact hψ.smul c

/-! ### The pairing of integrals on `H` with integrals in `H` -/

/-- A nonzero right integral on a finite-dimensional Hopf algebra over a field does not vanish
on a nonzero right integral in it. -/
theorem IsRightIntegralOn.apply_isRightIntegral_ne_zero {φ : H →ₗ[k] k} {Λ : H}
    (hφ : IsRightIntegralOn k φ) (hφ0 : φ ≠ 0) (hΛ : IsRightIntegral k Λ) (hΛ0 : Λ ≠ 0) :
    φ Λ ≠ 0 :=
  rightIntegralOn_apply_rightIntegral_ne_zero hφ0 hφ hΛ0 hΛ

/-- A nonzero right integral on a finite-dimensional Hopf algebra over a field does not vanish
on a nonzero left integral in it. -/
theorem IsRightIntegralOn.apply_isLeftIntegral_ne_zero {φ : H →ₗ[k] k} {Λ : H}
    (hφ : IsRightIntegralOn k φ) (hφ0 : φ ≠ 0) (hΛ : IsLeftIntegral k Λ) (hΛ0 : Λ ≠ 0) :
    φ Λ ≠ 0 :=
  rightIntegralOn_apply_leftIntegral_ne_zero hφ0 hφ hΛ0 hΛ

/-- A nonzero left integral on a finite-dimensional Hopf algebra over a field does not vanish
on a nonzero left integral in it. -/
theorem IsLeftIntegralOn.apply_isLeftIntegral_ne_zero {φ : H →ₗ[k] k} {Λ : H}
    (hφ : IsLeftIntegralOn k φ) (hφ0 : φ ≠ 0) (hΛ : IsLeftIntegral k Λ) (hΛ0 : Λ ≠ 0) :
    φ Λ ≠ 0 :=
  leftIntegralOn_apply_leftIntegral_ne_zero hφ0 hφ hΛ0 hΛ

/-- A nonzero left integral on a finite-dimensional Hopf algebra over a field does not vanish
on a nonzero right integral in it. -/
theorem IsLeftIntegralOn.apply_isRightIntegral_ne_zero {φ : H →ₗ[k] k} {Λ : H}
    (hφ : IsLeftIntegralOn k φ) (hφ0 : φ ≠ 0) (hΛ : IsRightIntegral k Λ) (hΛ0 : Λ ≠ 0) :
    φ Λ ≠ 0 :=
  leftIntegralOn_apply_rightIntegral_ne_zero hφ0 hφ hΛ0 hΛ

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra over a field there is
a left integral `Λ` in it with `φ Λ = 1`. -/
theorem IsRightIntegralOn.exists_isLeftIntegral_apply_eq_one {φ : H →ₗ[k] k}
    (hφ : IsRightIntegralOn k φ) (hφ0 : φ ≠ 0) : ∃ Λ : H, IsLeftIntegral k Λ ∧ φ Λ = 1 :=
  exists_leftIntegral_apply_eq_one hφ0 hφ

/-- For a nonzero right integral `φ` on a finite-dimensional Hopf algebra over a field there is
a right integral `e` in it with `φ e = 1`. -/
theorem IsRightIntegralOn.exists_isRightIntegral_apply_eq_one {φ : H →ₗ[k] k}
    (hφ : IsRightIntegralOn k φ) (hφ0 : φ ≠ 0) : ∃ e : H, IsRightIntegral k e ∧ φ e = 1 := by
  obtain ⟨e, he0, he⟩ := exists_isRightIntegral_ne_zero k H
  have hc := hφ.apply_isRightIntegral_ne_zero hφ0 he he0
  exact ⟨(φ e)⁻¹ • e, he.smul _, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc]⟩

/-- For a nonzero right integral `e` in a finite-dimensional Hopf algebra over a field there is
a left integral `φ` on it with `φ e = 1`. -/
theorem IsRightIntegral.exists_isLeftIntegralOn_apply_eq_one {e : H} (he : IsRightIntegral k e)
    (he0 : e ≠ 0) : ∃ φ : H →ₗ[k] k, IsLeftIntegralOn k φ ∧ φ e = 1 := by
  obtain ⟨φ, hφ0, hφ⟩ := exists_isLeftIntegralOn_ne_zero k H
  have hc := hφ.apply_isRightIntegral_ne_zero hφ0 he he0
  exact ⟨(φ e)⁻¹ • φ, hφ.smul _, by
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc]⟩

variable (k H) in
/-- A finite-dimensional Hopf algebra over a field has a right integral `μR` and a left
integral `μL` on it, and a right integral `eR` and a left integral `eL` in it, normalised by
`μR eR = 1`, `μR eL = 1` and `μL eR = 1`. -/
theorem exists_normalized_integrals :
    ∃ (μR μL : H →ₗ[k] k) (eR eL : H), IsRightIntegralOn k μR ∧ IsLeftIntegralOn k μL ∧
      IsRightIntegral k eR ∧ IsLeftIntegral k eL ∧ μR eR = 1 ∧ μR eL = 1 ∧ μL eR = 1 := by
  obtain ⟨μR, h0, hμR⟩ := exists_isRightIntegralOn_ne_zero k H
  obtain ⟨eR, heR, h1⟩ := hμR.exists_isRightIntegral_apply_eq_one h0
  obtain ⟨eL, heL, h2⟩ := hμR.exists_isLeftIntegral_apply_eq_one h0
  have heR0 : eR ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨μL, hμL, h3⟩ := heR.exists_isLeftIntegralOn_apply_eq_one heR0
  exact ⟨μR, μL, eR, eL, hμR, hμL, heR, heL, h1, h2, h3⟩

/-! ### The distinguished character and unimodularity -/

/-- A nonzero left integral `Λ` in a finite-dimensional Hopf algebra `H` over a field has a
distinguished character: an algebra homomorphism `α : H → k` with `Λ * x = α x • Λ` for all
`x`. -/
theorem IsLeftIntegral.exists_algHom_mul {Λ : H} (hΛ : IsLeftIntegral k Λ) (h0 : Λ ≠ 0) :
    ∃ α : H →ₐ[k] k, ∀ x : H, Λ * x = α x • Λ :=
  exists_algHom_leftIntegral_mul h0 hΛ

/-- A finite-dimensional Hopf algebra over a field is unimodular as soon as one nonzero left
integral is a right integral, and only then. -/
theorem isUnimodular_iff_exists :
    IsUnimodular k H ↔ ∃ Λ : H, Λ ≠ 0 ∧ IsLeftIntegral k Λ ∧ IsRightIntegral k Λ := by
  constructor
  · intro h
    obtain ⟨Λ, h0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
    exact ⟨Λ, h0, hΛ, (h Λ).mp hΛ⟩
  · rintro ⟨Λ₀, h0, hl, hr⟩ Λ
    exact ⟨fun h => rightIntegral_of_leftIntegral h0 hl hr h,
      fun h => leftIntegral_of_rightIntegral h0 hl hr h⟩

/-- A finite-dimensional Hopf algebra over a field is unimodular as soon as every left integral
is a right integral. -/
theorem isUnimodular_iff_forall_isRightIntegral :
    IsUnimodular k H ↔ ∀ Λ : H, IsLeftIntegral k Λ → IsRightIntegral k Λ := by
  refine ⟨fun h Λ => (h Λ).mp, fun h => isUnimodular_iff_exists.mpr ?_⟩
  obtain ⟨Λ, h0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
  exact ⟨Λ, h0, hΛ, h Λ hΛ⟩

/-- A finite-dimensional Hopf algebra over a field is unimodular exactly when its distinguished
character, read off from any nonzero left integral `Λ` by `Λ * x = α x • Λ`, is the counit. -/
theorem isUnimodular_iff_algHom_eq_counit {Λ : H} (hΛ : IsLeftIntegral k Λ) (h0 : Λ ≠ 0)
    {α : H →ₐ[k] k} (hα : ∀ x : H, Λ * x = α x • Λ) :
    IsUnimodular k H ↔ ∀ x : H, α x = counit (R := k) x := by
  constructor
  · intro h x
    have h1 := (h Λ).mp hΛ x
    rw [hα] at h1
    exact smul_left_injective k h0 h1
  · intro h
    exact isUnimodular_iff_exists.mpr ⟨Λ, h0, hΛ, fun x => by rw [hα, h]⟩

/-! ### Radford's formula -/

/-- **Radford's formula**. Let `σ` be a left integral on a finite-dimensional Hopf algebra `H`
over a field, and let `α` be the distinguished character, `Λ * x = α x • Λ` for a nonzero left
integral `Λ` in `H`. Then `σ ((∑ α x₂ • x₁) * y) = σ (y * S (S x))` for all `x` and `y`. -/
theorem IsLeftIntegralOn.mul_comm_of_algHom {σ : H →ₗ[k] k} (hσ : IsLeftIntegralOn k σ) {Λ : H}
    (hΛ : IsLeftIntegral k Λ) (h0 : Λ ≠ 0) {α : H →ₐ[k] k} (hα : ∀ x : H, Λ * x = α x • Λ)
    (x y : H) :
    σ (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x)) * y) =
      σ (y * antipode k (antipode k x)) :=
  leftIntegralOn_mul_comm hσ h0 hΛ hα x y

/-- On a unimodular finite-dimensional Hopf algebra over a field, a left integral `σ` on it
satisfies `σ (x * y) = σ (y * S (S x))`. -/
theorem IsLeftIntegralOn.mul_comm {σ : H →ₗ[k] k} (hσ : IsLeftIntegralOn k σ)
    (hu : IsUnimodular k H) (x y : H) : σ (x * y) = σ (y * antipode k (antipode k x)) := by
  obtain ⟨Λ, h0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
  exact leftIntegralOn_mul_comm_of_rightIntegral hσ h0 hΛ ((hu Λ).mp hΛ) x y

/-- On a unimodular finite-dimensional Hopf algebra over a field, a right integral `φ` on it
satisfies `φ (x * y) = φ (S (S y) * x)`. -/
theorem IsRightIntegralOn.mul_comm {φ : H →ₗ[k] k} (hφ : IsRightIntegralOn k φ)
    (hu : IsUnimodular k H) (x y : H) : φ (x * y) = φ (antipode k (antipode k y) * x) := by
  obtain ⟨Λ, h0, hΛ⟩ := exists_isLeftIntegral_ne_zero k H
  exact rightIntegralOn_mul_comm_of_rightIntegral hφ h0 hΛ ((hu Λ).mp hΛ) x y

/-- A finite-dimensional Hopf algebra over a field is unimodular exactly when a nonzero left
integral `σ` on it satisfies `σ (x * y) = σ (y * S (S x))` for all `x` and `y`. -/
theorem isUnimodular_iff_isLeftIntegralOn_mul_comm {σ : H →ₗ[k] k} (hσ : IsLeftIntegralOn k σ)
    (hσ0 : σ ≠ 0) :
    IsUnimodular k H ↔ ∀ x y : H, σ (x * y) = σ (y * antipode k (antipode k x)) :=
  ⟨fun hu => hσ.mul_comm hu, fun h => isUnimodular_iff_forall_isRightIntegral.mpr fun _ hΛ =>
    rightIntegral_of_leftIntegralOn_mul_comm hσ0 hσ h hΛ⟩

/-- A finite-dimensional Hopf algebra over a field is unimodular exactly when a nonzero right
integral `φ` on it satisfies `φ (x * y) = φ (S (S y) * x)` for all `x` and `y`. -/
theorem isUnimodular_iff_isRightIntegralOn_mul_comm {φ : H →ₗ[k] k}
    (hφ : IsRightIntegralOn k φ) (hφ0 : φ ≠ 0) :
    IsUnimodular k H ↔ ∀ x y : H, φ (x * y) = φ (antipode k (antipode k y) * x) :=
  ⟨fun hu => hφ.mul_comm hu, fun h => isUnimodular_iff_forall_isRightIntegral.mpr fun _ hΛ =>
    rightIntegral_of_rightIntegralOn_mul_comm hφ0 hφ h hΛ⟩

end Hopf
