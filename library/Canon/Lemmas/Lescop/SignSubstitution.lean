/-
Substitution of a sign for one variable of Laurent polynomials.
-/
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# A sign for one variable

A Laurent polynomial with integer coefficients that vanishes when the variable `x` is replaced by
`1` and by `-1` is a multiple of `x - x⁻¹`.

* `Lescop.signSubstitution`, `Lescop.sub_inv_dvd_of_signSubstitution`.
-/

noncomputable section

namespace Lescop

open AddMonoidAlgebra

variable {ι : Type*} [DecidableEq ι]

/-- The substitution of the sign `c` for the variable `a`. -/
def signSubstitution (a : ι) (c : ℤˣ) :
    AddMonoidAlgebra ℤ (ι → ℤ) →+* AddMonoidAlgebra ℤ (ι → ℤ) :=
  (AddMonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (ι → ℤ)) (ι → ℤ)
    { toFun := fun v => single (Function.update v.toAdd a 0) ((c ^ v.toAdd a : ℤˣ) : ℤ)
      map_one' := by simp [one_def]
      map_mul' := fun v w => by
        simp only [toAdd_mul, single_mul_single, Pi.add_apply, zpow_add, Units.val_mul]
        congr 1
        funext i
        rcases eq_or_ne i a with rfl | h <;> simp [*] }).toRingHom

/-- The substitution on a monomial. -/
theorem signSubstitution_single (a : ι) (c : ℤˣ) (v : ι → ℤ) (z : ℤ) :
    signSubstitution a c (single v z) =
      single (Function.update v a 0) (z * ((c ^ v a : ℤˣ) : ℤ)) := by
  simp [signSubstitution]

/-- A monomial without the variable is fixed. -/
theorem signSubstitution_single_of_eq_zero (a : ι) (c : ℤˣ) {v : ι → ℤ} (hv : v a = 0) (z : ℤ) :
    signSubstitution a c (single v z) = single v z := by
  rw [signSubstitution_single, hv, zpow_zero, Units.val_one, mul_one,
    (Function.update_eq_self_iff (f := v)).2 hv.symm]

/-- The variable becomes the sign. -/
theorem signSubstitution_variable (a : ι) (c : ℤˣ) :
    signSubstitution a c (single (Pi.single a 1) 1) = single 0 (c : ℤ) := by
  rw [signSubstitution_single]
  have h : Function.update (Pi.single a 1 : ι → ℤ) a 0 = 0 := by
    funext i
    rcases eq_or_ne i a with rfl | h <;> simp [*]
  simp [h]

variable {a : ι} {u : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ}

/-- The substitution kills the difference of the variable and its inverse. -/
theorem signSubstitution_sub_inv
    (hu : (u : AddMonoidAlgebra ℤ (ι → ℤ)) = single (Pi.single a 1) 1) (c : ℤˣ) :
    signSubstitution a c ((u : AddMonoidAlgebra ℤ (ι → ℤ)) -
      ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ))) = 0 := by
  refine (u.map (signSubstitution a c).toMonoidHom).mul_left_eq_zero.1 ?_
  change _ * signSubstitution a c (u : AddMonoidAlgebra ℤ (ι → ℤ)) = 0
  rw [← map_mul, sub_mul, Units.inv_mul, map_sub, map_one, map_mul, hu, signSubstitution_variable,
    single_mul_single]
  rcases Int.units_eq_one_or c with rfl | rfl <;> simp [one_def]

/-- A power of the variable. -/
theorem val_zpow_variable (hu : (u : AddMonoidAlgebra ℤ (ι → ℤ)) = single (Pi.single a 1) 1)
    (k : ℤ) : ((u ^ k : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ)) =
      single (k • (Pi.single a 1 : ι → ℤ)) 1 := by
  have hinv : ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ)) =
      single (-Pi.single a 1) 1 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hu, single_mul_single]; simp [one_def])
  induction k using Int.induction_on with
  | zero => simp [one_def]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, hu, single_mul_single, add_smul, one_smul, mul_one]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, single_mul_single, sub_smul, one_smul, mul_one,
      sub_eq_add_neg]

omit [DecidableEq ι] in
/-- An even power of a unit is `1` modulo the difference of the unit and its inverse. -/
theorem sub_inv_dvd_zpow_two_mul_sub_one (u : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) (m : ℤ) :
    (u : AddMonoidAlgebra ℤ (ι → ℤ)) - ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : _) ∣
      ((u ^ (2 * m) : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ)) - 1 := by
  have h : (u : AddMonoidAlgebra ℤ (ι → ℤ)) - ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : _) ∣
      (u : AddMonoidAlgebra ℤ (ι → ℤ)) * u - 1 :=
    ⟨u, by rw [sub_mul, Units.inv_mul]⟩
  have hnat : ∀ k : ℕ,
      (u : AddMonoidAlgebra ℤ (ι → ℤ)) - ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : _) ∣
        (((u * u) ^ k : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ)) - 1 :=
    fun k => by
      rw [Units.val_pow_eq_pow_val, Units.val_mul]
      exact h.trans (sub_one_dvd_pow_sub_one _ k)
  rw [zpow_mul, show u ^ (2 : ℤ) = u * u from by rw [zpow_two]]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]
    exact hnat k
  · rw [zpow_neg, zpow_natCast]
    obtain ⟨r, hr⟩ := hnat k
    refine ⟨-((((u * u) ^ k)⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : _) * r, ?_⟩
    have hone := Units.mul_inv ((u * u) ^ k)
    linear_combination
      -((((u * u) ^ k)⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ)) * hr + hone

/-- Modulo `x - x⁻¹` a Laurent polynomial is linear in `x`. -/
theorem exists_linear_in_variable
    (hu : (u : AddMonoidAlgebra ℤ (ι → ℤ)) = single (Pi.single a 1) 1)
    (Q : AddMonoidAlgebra ℤ (ι → ℤ)) :
    ∃ E O : AddMonoidAlgebra ℤ (ι → ℤ),
      (∀ c, signSubstitution a c E = E ∧ signSubstitution a c O = O) ∧
        (u : AddMonoidAlgebra ℤ (ι → ℤ)) - ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : _) ∣
          Q - (E + O * u) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨E, O, hf, hd⟩ := hp
    obtain ⟨E', O', hf', hd'⟩ := hq
    refine ⟨E + E', O + O', fun c => ?_, ?_⟩
    · rw [map_add, map_add, (hf c).1, (hf' c).1, (hf c).2, (hf' c).2]
      exact ⟨rfl, rfl⟩
    · have := dvd_add hd hd'
      convert this using 1
      ring
  | single v z =>
    set v₀ := Function.update v a 0
    have hfree : ∀ c, signSubstitution a c (single v₀ z) = single v₀ z := fun c =>
      signSubstitution_single_of_eq_zero a c (Function.update_self ..) z
    have hsplit : single v z = single v₀ z *
        ((u ^ v a : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : AddMonoidAlgebra ℤ (ι → ℤ)) := by
      rw [val_zpow_variable hu, single_mul_single, mul_one]
      congr 1
      funext i
      rcases eq_or_ne i a with rfl | h <;> simp [v₀, *]
    rcases Int.even_or_odd' (v a) with ⟨m, hm | hm⟩
    · refine ⟨single v₀ z, 0, fun c => ⟨hfree c, map_zero _⟩, ?_⟩
      rw [hsplit, hm, zero_mul, add_zero, ← mul_sub_one]
      exact (sub_inv_dvd_zpow_two_mul_sub_one u m).mul_left _
    · refine ⟨0, single v₀ z, fun c => ⟨map_zero _, hfree c⟩, ?_⟩
      rw [hsplit, hm, zero_add, zpow_add_one, Units.val_mul, ← mul_assoc, ← sub_mul,
        ← mul_sub_one]
      exact ((sub_inv_dvd_zpow_two_mul_sub_one u m).mul_left _).mul_right _

/-- **Vanishing at both signs gives divisibility by `x - x⁻¹`.** -/
theorem sub_inv_dvd_of_signSubstitution
    (hu : (u : AddMonoidAlgebra ℤ (ι → ℤ)) = single (Pi.single a 1) 1)
    {Q : AddMonoidAlgebra ℤ (ι → ℤ)} (hQ : ∀ c, signSubstitution a c Q = 0) :
    (u : AddMonoidAlgebra ℤ (ι → ℤ)) - ((u⁻¹ : (AddMonoidAlgebra ℤ (ι → ℤ))ˣ) : _) ∣ Q := by
  obtain ⟨E, O, hf, R, hR⟩ := exists_linear_in_variable hu Q
  have hval : ∀ c : ℤˣ, E + O * single 0 (c : ℤ) = 0 := fun c => by
    have h := congrArg (signSubstitution a c) hR
    rw [map_sub, map_add, map_mul, map_mul, signSubstitution_sub_inv hu, zero_mul, hQ,
      (hf c).1, (hf c).2, hu, signSubstitution_variable, zero_sub, neg_eq_zero] at h
    exact h
  have h1 := hval 1
  have h2 := hval (-1)
  rw [Units.val_one, ← one_def, mul_one] at h1
  rw [Units.val_neg, Units.val_one, single_neg, ← one_def, mul_neg, mul_one] at h2
  have hO : O = 0 := by
    have : O + O = 0 := by linear_combination h1 - h2
    ext v
    have := congrArg (fun P => P.coeff v) this
    simp at this ⊢
    omega
  rw [hO, zero_mul, add_zero, show E = 0 by rw [hO, add_zero] at h1; exact h1, sub_zero] at hR
  exact ⟨R, hR⟩

end Lescop

end
