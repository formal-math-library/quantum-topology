/-
Taylor expansions of Laurent polynomials at a point of the punctured line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.CechDeRham
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FormalPoincare
import Mathlib.Algebra.Module.Pi
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Taylor expansion on the punctured line

For a unit `t` of a `ℚ`-algebra `B` and a `B`-module `N`, a Laurent polynomial `∑ l n Tⁿ` with
coefficients in `N` has the expansion `∑ l n (t + e)ⁿ`. It takes the derivative to the derivative,
constants to constants, and expansion at `t + δ`, for a nilpotent `δ`, is expansion at `t` followed
by the change of centre. So it is a map from the de Rham complex of the punctured line to the
resolutions of `Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FormalPoincare` over all points of
the de Rham prestack of the punctured line.

## Main definitions

* `LanglandsStatement.FormalLine.taylor`

## Main results

* `LanglandsStatement.FormalLine.deriv_taylor`, `LanglandsStatement.FormalLine.recentre_taylor`,
  `LanglandsStatement.FormalLine.taylor_apply_zero`.
-/

noncomputable section

namespace LanglandsStatement.FormalLine

open PowerSeries IsNilpotent

variable {B : Type*} [CommRing B]

/-- The series `t + e` at a unit `t`. -/
def displaced (t : Bˣ) : B⟦X⟧ˣ :=
  ((PowerSeries.isUnit_iff_constantCoeff (φ := C (t : B) + X)).2 (by simp)).unit

/-- The value of `displaced`. -/
@[simp]
theorem coe_displaced (t : Bˣ) : (displaced t : B⟦X⟧) = C (t : B) + X := rfl

/-- The derivative of an integral power of `t + e`. -/
theorem derivative_displaced_zpow (t : Bˣ) (n : ℤ) :
    d⁄dX B ((displaced t ^ n : B⟦X⟧ˣ) : B⟦X⟧) = n • ((displaced t ^ (n - 1) : B⟦X⟧ˣ) : B⟦X⟧) := by
  have h1 : d⁄dX B (displaced t : B⟦X⟧) = 1 := by simp
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, Derivation.leibniz, h1, ih, smul_eq_mul, smul_eq_mul, mul_one,
      mul_smul_comm, ← Units.val_mul, mul_comm (displaced t), ← zpow_add_one, sub_add_cancel,
      add_sub_cancel_right, add_smul, one_smul, add_comm]
  | pred n ih =>
    have h : ((displaced t ^ (-(n : ℤ)) : B⟦X⟧ˣ) : B⟦X⟧) =
        ((displaced t ^ (-(n : ℤ) - 1) : B⟦X⟧ˣ) : B⟦X⟧) * (displaced t : B⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have h' := congrArg (d⁄dX B) h
    rw [ih, Derivation.leibniz, h1, smul_eq_mul, smul_eq_mul, mul_one] at h'
    have e : ((-(n : ℤ) - 1) • ((displaced t ^ (-(n : ℤ) - 1 - 1) : B⟦X⟧ˣ) : B⟦X⟧)) *
        (displaced t : B⟦X⟧) =
        (-(n : ℤ) - 1) • ((displaced t ^ (-(n : ℤ) - 1) : B⟦X⟧ˣ) : B⟦X⟧) := by
      rw [smul_mul_assoc, ← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    refine (displaced t).isUnit.mul_right_cancel (?_ : _ * (displaced t : B⟦X⟧) = _)
    rw [e, sub_smul, one_smul, h', mul_comm (displaced t : B⟦X⟧)]
    abel

variable (N : Type*) [AddCommGroup N] [Module B N]

/-- The expansion of Laurent polynomials at `t`. -/
def taylor (t : Bˣ) : (ℤ →₀ N) →ₗ[B] (ℕ → N) :=
  Finsupp.lsum B fun n ↦ LinearMap.pi fun i ↦
    coeff i ((displaced t ^ n : B⟦X⟧ˣ) : B⟦X⟧) • LinearMap.id

variable {N}

/-- The expansion of a monomial. -/
theorem taylor_single (t : Bˣ) (n : ℤ) (m : N) (i : ℕ) :
    taylor N t (Finsupp.single n m) i = coeff i ((displaced t ^ n : B⟦X⟧ˣ) : B⟦X⟧) • m := by
  simp [taylor]

/-- The leading coefficient of the expansion is the value at `t`. -/
theorem taylor_apply_zero (t : Bˣ) (n : ℤ) (m : N) :
    taylor N t (Finsupp.single n m) 0 = ((t ^ n : Bˣ) : B) • m := by
  have h : Units.map (constantCoeff (R := B) : B⟦X⟧ →* B) (displaced t) = t :=
    Units.ext (by simp)
  rw [taylor_single, coeff_zero_eq_constantCoeff_apply]
  conv_rhs => rw [← h, ← map_zpow]
  rfl

/-- Constants expand to constants. -/
theorem taylor_single_zero (t : Bˣ) (m : N) :
    taylor N t (Finsupp.single 0 m) = const B N m := by
  funext i
  rw [taylor_single]
  by_cases h : i = 0 <;> simp [const, coeff_one, h]

/-- Expansion commutes with the derivative. -/
theorem deriv_taylor (t : Bˣ) (l : ℤ →₀ N) :
    deriv B N (taylor N t l) = taylor N t (ProjectiveLineDeRham.deriv B N l) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single n m =>
    funext i
    have e : ProjectiveLineDeRham.deriv B N (Finsupp.single n m) =
        Finsupp.single (n - 1) (n • m) := by simp [ProjectiveLineDeRham.deriv]
    rw [e, deriv_apply, taylor_single, taylor_single, ← smul_assoc, nsmul_eq_mul, mul_comm,
      Nat.cast_add, Nat.cast_one, ← coeff_derivative, derivative_displaced_zpow, map_zsmul,
      zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul, ← smul_comm]

variable (B) in
/-- The derivative of power series as a linear endomorphism. -/
abbrev derivativeEnd : Module.End B B⟦X⟧ :=
  (derivative B).toLinearMap

variable [Algebra ℚ B]

/-- The change of centre on coefficients is the exponential of the derivation. -/
theorem coeff_exp_derivative {δ : B} (hδ : IsNilpotent δ) (F : B⟦X⟧) (i : ℕ) :
    coeff i (exp (δ • derivativeEnd B) F) = recentre B B δ (fun j ↦ coeff j F) i := by
  let cs : B⟦X⟧ →ₗ[B] (ℕ → B) := LinearMap.pi fun j ↦ coeff j
  obtain ⟨n, hn⟩ := hδ
  have h : deriv B B ∘ₗ cs = cs ∘ₗ derivativeEnd B := LinearMap.ext fun G ↦ funext fun j ↦ by
    simp [cs, coeff_derivative, mul_comm]
  have hc := Module.End.commute_exp_left_of_commute (g := cs)
    (fM := δ • derivativeEnd B) (fN := δ • deriv B B) ⟨n, by rw [smul_pow, hn, zero_smul]⟩
    ⟨n, by rw [smul_pow, hn, zero_smul]⟩ (by rw [LinearMap.smul_comp, LinearMap.comp_smul, h])
  exact (congrFun (LinearMap.congr_fun hc F) i).symm

/-- The change of centre takes `(t + e)ⁿ` to `(t' + e)ⁿ` for `t' = t + δ`. -/
theorem exp_derivative_displaced_zpow {δ : B} (hδ : IsNilpotent δ) {t t' : Bˣ}
    (h : (t' : B) = t + δ) (n : ℤ) :
    exp (δ • derivativeEnd B) ((displaced t ^ n : B⟦X⟧ˣ) : B⟦X⟧) =
      ((displaced t' ^ n : B⟦X⟧ˣ) : B⟦X⟧) := by
  obtain ⟨r, hr⟩ := hδ
  have hE : IsNilpotent (δ • derivativeEnd B) := ⟨r, by rw [smul_pow, hr, zero_smul]⟩
  have h2 : (δ • derivativeEnd B) ((δ • derivativeEnd B) (C (t : B) + X)) = 0 := by simp
  have hbig : (δ • derivativeEnd B) ^ (r + 2) = 0 := by rw [smul_pow, pow_eq_zero_of_le (r.le_add_right 2) hr,
    zero_smul]
  have htail : ∀ i : ℕ, ((δ • derivativeEnd B) ^ (i + 1 + 1)) (C (t : B) + X) = 0 := fun i ↦ by
    rw [_root_.pow_succ, _root_.pow_succ, Module.End.mul_apply, Module.End.mul_apply, h2, map_zero]
  have hX : exp (δ • derivativeEnd B) (C (t : B) + X) = C (t' : B) + X := by
    rw [exp_eq_sum hbig, LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [LinearMap.smul_apply, htail, smul_zero, Finset.sum_const_zero, zero_add]
    simp [h, smul_eq_C_mul]
    ring
  have h1 : exp (δ • derivativeEnd B) 1 = 1 := by
    rw [exp_eq_sum hbig, LinearMap.sum_apply, Finset.sum_range_succ']
    simp [_root_.pow_succ]
  let E : B⟦X⟧ →* B⟦X⟧ :=
    { toFun := fun F ↦ (exp (δ • derivativeEnd B) : Module.End B B⟦X⟧) F
      map_one' := h1
      map_mul' := fun F G ↦ Module.End.exp_mul_of_derivation B B⟦X⟧ (δ • derivativeEnd B)
        (fun x y ↦ by simp [mul_comm]) hE F G }
  have hu : Units.map E (displaced t) = displaced t' := Units.ext hX
  rw [← hu, ← map_zpow]
  rfl

variable [Module ℚ N]

/-- Expansions at nearby points differ by the change of centre. -/
theorem recentre_taylor {δ : B} (hδ : IsNilpotent δ) {t t' : Bˣ} (h : (t' : B) = t + δ)
    (l : ℤ →₀ N) : recentre B N δ (taylor N t l) = taylor N t' l := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single n m =>
    funext i
    obtain ⟨r, hr⟩ := hδ
    rw [taylor_single, ← exp_derivative_displaced_zpow ⟨r, hr⟩ h n, coeff_exp_derivative ⟨r, hr⟩,
      recentre_apply hr, recentre_apply hr, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [taylor_single, smul_assoc, smul_assoc]

end LanglandsStatement.FormalLine
