/-
The logarithm is the Čech class of dt/t on the de Rham prestack of the punctured line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.PuncturedLineTaylor
import Canon.Lemmas.RingTheory.Nilpotent.Log

/-!
# The class of dt/t

At a unit `t` the form `dT/T` expands to `(t + e)⁻¹`, with primitive `logPrimitive t` vanishing at
`e = 0`. Two nearby lifts `t`, `t' = t + δ` of a point of the de Rham prestack of the punctured line
have primitives that differ by the constant `log (t'/t)`. Hence the cocycle `(t, t') ↦ log (t'/t) m`,
to first order the crystal of the universal connection, is the de Rham class `m dt/t`; so the
universal connection is the isomorphism on first cohomology in the tangent comparison.

## Main definitions

* `LanglandsStatement.FormalLine.logPrimitive`

## Main results

* `LanglandsStatement.FormalLine.recentre_logPrimitive_smul`
-/

noncomputable section

namespace LanglandsStatement.FormalLine

open PowerSeries IsNilpotent Finset

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- The primitive of `1/(t + e)` without constant term. -/
def logPrimitive (t : Bˣ) : B⟦X⟧ :=
  PowerSeries.mk fun i ↦ if i = 0 then 0 else
    (i : ℚ)⁻¹ • coeff (i - 1) ((displaced t ^ (-1 : ℤ) : B⟦X⟧ˣ) : B⟦X⟧)

/-- The primitive has the right derivative. -/
theorem derivative_logPrimitive (t : Bˣ) :
    d⁄dX B (logPrimitive t) = ((displaced t ^ (-1 : ℤ) : B⟦X⟧ˣ) : B⟦X⟧) := by
  ext i
  rw [coeff_derivative, logPrimitive, coeff_mk, if_neg i.succ_ne_zero, Nat.add_sub_cancel,
    Algebra.smul_def, mul_right_comm,
    show ((i : B) + 1) = algebraMap ℚ B (i + 1 : ℕ) by simp, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.succ_ne_zero), map_one, one_mul]

/-- The primitive vanishes at the centre. -/
theorem constantCoeff_logPrimitive (t : Bˣ) : constantCoeff (logPrimitive t) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, logPrimitive]

/-- The value at a nilpotent displacement is a ring map. -/
def evalNilpotent {δ : B} (hδ : IsNilpotent δ) : B⟦X⟧ →+* B where
  toFun F := coeff 0 ((IsNilpotent.exp (δ • derivativeEnd B) : Module.End B B⟦X⟧) F)
  map_one' := by
    obtain ⟨r, hr⟩ := hδ
    rw [exp_eq_sum (show (δ • derivativeEnd B) ^ (r + 1) = 0 by
      rw [smul_pow, pow_eq_zero_of_le r.le_succ hr, zero_smul]), LinearMap.sum_apply,
      sum_range_succ']
    simp [_root_.pow_succ]
  map_mul' F G := by
    have hE : IsNilpotent (δ • derivativeEnd B) := by
      obtain ⟨r, hr⟩ := hδ
      exact ⟨r, by rw [smul_pow, hr, zero_smul]⟩
    rw [Module.End.exp_mul_of_derivation B B⟦X⟧ (δ • derivativeEnd B)
      (fun x y ↦ by simp [mul_comm]) hE F G, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul]
  map_zero' := by simp
  map_add' F G := by simp

/-- The value as a finite sum. -/
theorem evalNilpotent_apply {δ : B} {n : ℕ} (hn : δ ^ n = 0) (F : B⟦X⟧) :
    evalNilpotent ⟨n, hn⟩ F = ∑ j ∈ range n, δ ^ j * coeff j F := by
  show coeff 0 ((IsNilpotent.exp (δ • derivativeEnd B) : Module.End B B⟦X⟧) F) = _
  rw [coeff_exp_derivative ⟨n, hn⟩, recentre_apply hn]
  simp

/-- The value of `t + e` is `t + δ`. -/
theorem evalNilpotent_displaced {δ : B} (hδ : IsNilpotent δ) {t t' : Bˣ}
    (h : (t' : B) = t + δ) : evalNilpotent hδ (displaced t : B⟦X⟧) = t' := by
  show coeff 0 ((IsNilpotent.exp (δ • derivativeEnd B) : Module.End B B⟦X⟧)
    (displaced t : B⟦X⟧)) = _
  have e := exp_derivative_displaced_zpow hδ h 1
  rw [zpow_one, zpow_one] at e
  rw [e]
  simp

/-- The value of the primitive at a nearby point is the logarithm of the ratio. -/
theorem evalNilpotent_logPrimitive {δ : B} (hδ : IsNilpotent δ) {t t' : Bˣ}
    (h : (t' : B) = t + δ) :
    evalNilpotent hδ (logPrimitive t) = logUnipotent ((t' * t⁻¹ : Bˣ) : B) := by
  obtain ⟨n, hn⟩ := hδ
  have hn1 : δ ^ (n + 1) = 0 := pow_eq_zero_of_le n.le_succ hn
  let L := logPrimitive t
  let D : B⟦X⟧ := ((displaced t ^ (-1 : ℤ) : B⟦X⟧ˣ) : B⟦X⟧)
  let f : B⟦X⟧ := ∑ i ∈ range (n + 1), C (algebraMap ℚ B (i.factorial : ℚ)⁻¹) * L ^ i
  let g : B⟦X⟧ := f * (C (t : B) * D)
  have hL0 : constantCoeff L = 0 := constantCoeff_logPrimitive t
  have hD : d⁄dX B L = D := derivative_logPrimitive t
  have hf : d⁄dX B f =
      D * (f - C (algebraMap ℚ B (n.factorial : ℚ)⁻¹) * L ^ n) := by
    simp only [f, sum_range_succ, add_sub_cancel_right, map_add, map_sum, Derivation.leibniz,
      derivative_C, smul_eq_mul, mul_sum, derivative_pow, hD]
    rw [← sum_range_succ, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ ↦ ?_
    have e : algebraMap ℚ B (((i + 1).factorial : ℚ))⁻¹ * ((i + 1 : ℕ) : B) =
        algebraMap ℚ B (i.factorial : ℚ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ B), ← map_mul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [← map_natCast (C (R := B)) (i + 1), ← e, map_mul]
    ring
  have hD' : d⁄dX B D = -D * D := by
    show d⁄dX B ((displaced t ^ (-1 : ℤ) : B⟦X⟧ˣ) : B⟦X⟧) = _
    rw [derivative_displaced_zpow, neg_one_zsmul, neg_mul, ← Units.val_mul, ← zpow_add]
    norm_num
  have hg : d⁄dX B g =
      -(C (t : B) * D * D * C (algebraMap ℚ B (n.factorial : ℚ)⁻¹)) * L ^ n := by
    simp only [g, Derivation.leibniz, derivative_C, smul_eq_mul, hf, hD']
    ring
  have hcoeff : ∀ j < n, coeff (j + 1) g = 0 := by
    intro j hj
    have hX : (X : B⟦X⟧) ^ n ∣ d⁄dX B g := by
      rw [hg]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (X_dvd_iff.2 hL0) n) _
    have h0 := X_pow_dvd_iff.1 hX j hj
    rw [coeff_derivative, show ((j : B) + 1) = algebraMap ℚ B (j + 1 : ℕ) by simp] at h0
    exact ((Nat.cast_ne_zero.2 j.succ_ne_zero : ((j + 1 : ℕ) : ℚ) ≠ 0).isUnit.map
      (algebraMap ℚ B)).mul_left_eq_zero.1 h0
  have hg0 : coeff 0 g = 1 := by
    have hDc : constantCoeff D = ((t⁻¹ : Bˣ) : B) := by
      show constantCoeff ((displaced t ^ (-1 : ℤ) : B⟦X⟧ˣ) : B⟦X⟧) = _
      rw [zpow_neg_one]
      refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
      have h1 := congrArg (constantCoeff (R := B)) (displaced t).mul_inv
      rwa [map_mul, map_one, coe_displaced, map_add, constantCoeff_C, constantCoeff_X,
        add_zero] at h1
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [g, f, map_mul, map_sum, map_pow, constantCoeff_C, hL0, hDc]
    rw [sum_range_succ']
    simp
  have hEg : evalNilpotent ⟨n + 1, hn1⟩ g = 1 := by
    rw [evalNilpotent_apply hn1, sum_range_succ']
    simp only [pow_zero, one_mul, hg0]
    rw [sum_eq_zero fun j hj ↦ by rw [hcoeff j (mem_range.1 hj), mul_zero], zero_add]
  have hC : ∀ b : B, evalNilpotent ⟨n + 1, hn1⟩ (C b) = b := fun b ↦ by
    rw [evalNilpotent_apply hn1, sum_range_succ']
    simp [coeff_C]
  have hLn : evalNilpotent ⟨n + 1, hn1⟩ L ^ (n + 1) = 0 := by
    obtain ⟨L', hL'⟩ := X_dvd_iff.2 hL0
    have hX' : evalNilpotent ⟨n + 1, hn1⟩ X = δ := by
      rw [evalNilpotent_apply (pow_eq_zero_of_le (n + 1).le_succ hn1),
        sum_eq_single 1 (fun j _ hj ↦ by simp [coeff_X, hj]) (by simp)]
      simp
    rw [hL', map_mul, hX', mul_pow, hn1, zero_mul]
  have hEf : evalNilpotent ⟨n + 1, hn1⟩ f = IsNilpotent.exp (evalNilpotent ⟨n + 1, hn1⟩ L) := by
    rw [exp_eq_sum hLn, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, hC, Algebra.smul_def]
  have hED : evalNilpotent ⟨n + 1, hn1⟩ D = ((t'⁻¹ : Bˣ) : B) := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    rw [← evalNilpotent_displaced ⟨n + 1, hn1⟩ h, ← map_mul]
    show evalNilpotent _ ((displaced t : B⟦X⟧) * ((displaced t ^ (-1 : ℤ) : B⟦X⟧ˣ) : B⟦X⟧)) = 1
    rw [zpow_neg_one, Units.mul_inv, map_one]
  simp only [g, map_mul, hC, hEf, hED] at hEg
  have hexp : IsNilpotent.exp (evalNilpotent ⟨n + 1, hn1⟩ L) = ((t' * t⁻¹ : Bˣ) : B) := by
    rw [← Units.val_mul] at hEg
    have h2 : IsNilpotent.exp (evalNilpotent ⟨n + 1, hn1⟩ L) = ((t * t'⁻¹ : Bˣ)⁻¹ : Bˣ) := by
      rw [← mul_one (IsNilpotent.exp (evalNilpotent ⟨n + 1, hn1⟩ L)),
        ← Units.mul_inv (t * t'⁻¹), ← mul_assoc, hEg, one_mul]
    rw [h2, _root_.mul_inv_rev, inv_inv]
  rw [← hexp, logUnipotent_exp ⟨n + 1, hLn⟩]

variable {N : Type*} [AddCommGroup N] [Module B N] [Module ℚ N]

/-- Primitives of `m dT/T` at nearby lifts differ by the constant `log (t'/t) m`. -/
theorem recentre_logPrimitive_smul {δ : B} (hδ : IsNilpotent δ) {t t' : Bˣ}
    (h : (t' : B) = t + δ) (m : N) :
    recentre B N δ (fun i ↦ coeff i (logPrimitive t) • m) =
      (fun i ↦ coeff i (logPrimitive t') • m) +
        const B N (logUnipotent ((t' * t⁻¹ : Bˣ) : B) • m) := by
  have hd : ∀ s : Bˣ, deriv B N (fun i ↦ coeff i (logPrimitive s) • m) =
      taylor N s (Finsupp.single (-1) m) := fun s ↦ funext fun i ↦ by
    rw [deriv_apply, taylor_single, ← derivative_logPrimitive, coeff_derivative, mul_smul,
      show ((i : B) + 1) = ((i + 1 : ℕ) : B) by simp, Nat.cast_smul_eq_nsmul, smul_comm]
  have hker : recentre B N δ (fun i ↦ coeff i (logPrimitive t) • m) -
      (fun i ↦ coeff i (logPrimitive t') • m) ∈ LinearMap.ker (deriv B N) := by
    rw [LinearMap.mem_ker, map_sub, deriv_recentre hδ, hd, hd, recentre_taylor hδ h, sub_self]
  rw [ker_deriv] at hker
  obtain ⟨c, hc⟩ := hker
  obtain ⟨n, hn⟩ := hδ
  have h0 := congrFun hc 0
  have e : recentre B N δ (fun i ↦ coeff i (logPrimitive t) • m) 0 =
      logUnipotent ((t' * t⁻¹ : Bˣ) : B) • m := by
    rw [recentre_apply hn, ← evalNilpotent_logPrimitive ⟨n, hn⟩ h, evalNilpotent_apply hn,
      Finset.sum_smul]
    simp [mul_smul]
  simp only [Pi.sub_apply, e, coeff_zero_eq_constantCoeff_apply, constantCoeff_logPrimitive,
    zero_smul, sub_zero] at h0
  rw [← h0, show (const B N) ((const B N c) 0) = const B N c by simp [const], hc, add_sub_cancel]

end LanglandsStatement.FormalLine
