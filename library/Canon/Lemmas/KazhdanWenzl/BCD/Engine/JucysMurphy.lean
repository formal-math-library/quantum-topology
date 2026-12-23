/-
The relations of the Jucys–Murphy elements of a tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.JucysMurphy
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Jucys–Murphy elements of a tower

Let `y = jm n` and `y' = jm (n + 1)`, `g`, `e` the last crossing and cup over a cap of the
level `n + 2`, and `η = q - q⁻¹`. The element `1 + η y` is invertible; with
`w = -(y + r⁻¹ (d - 1)) (1 + η y)⁻¹` one has `y' e = w e`, `e y' = e w`, and the exchange
relations `g y = y' g - (1 + η y') + (1 + η w) e`, `y g = g y' - (1 + η y') + e (1 + η w)`.

## Main definitions

* `TubaWenzl.Tower.jmUnit`: the invertible element `1 + η • jm n`.
* `TubaWenzl.Tower.conjJm`: the element `w`.

## Main results

* `TubaWenzl.Tower.commute_jm_succ`: two successive Jucys–Murphy elements commute.
* `TubaWenzl.Tower.jm_succ_mul_e`, `TubaWenzl.Tower.g_mul_jm`: the relations above.
-/

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k]

namespace Param

variable (P : Param k)

/-- The number `r⁻¹ (d - 1)`. -/
def cst : k := (P.r : k)⁻¹ * (P.d - 1)

/-- The constant times `r` is `d - 1`. -/
theorem r_mul_cst : (P.r : k) * P.cst = P.d - 1 := by
  rw [cst, mul_inv_cancel_left₀ P.r.ne_zero]

/-- The skein relation gives `1 - η cst = r⁻²`. -/
theorem one_sub_eta_mul_cst : 1 - P.eta * P.cst = (P.r : k)⁻¹ ^ 2 := by
  have h := P.skein
  have hr := mul_inv_cancel₀ P.r.ne_zero
  rw [cst, eta]
  linear_combination (P.r : k)⁻¹ * h - hr

/-- The conjugate value, written with the constant. -/
theorem conj_eq (a : k) : P.conj a = -(a + P.cst) / (1 + P.eta * a) := rfl

end Param

variable {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra k (A n)]
  (T : Tower P A)

namespace Tower

/-- The inverse of a crossing. -/
theorem g_inv_eq (n : ℕ) :
    ((T.g n)⁻¹ : (A (n + 2))ˣ) = (T.g n : A (n + 2)) - P.eta • (1 - T.e n) := by
  rw [← T.skein n]; abel

/-- A cup over a cap absorbs an inverse crossing by the factor `r`. -/
theorem e_mul_g_inv (n : ℕ) :
    T.e n * (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) = (P.r : k) • T.e n := by
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, T.e_mul_g, smul_smul,
    mul_inv_cancel₀ P.r.ne_zero, one_smul]

/-- The crossing with the cup over a cap taken out. -/
theorem g_mul_one_sub_e (n : ℕ) :
    (T.g n : A (n + 2)) * (1 - T.e n) = (T.g n : A (n + 2)) - (P.r : k)⁻¹ • T.e n := by
  rw [mul_sub, mul_one, T.g_mul_e]

/-- The crossing one level up. -/
theorem incl_g_inv (n : ℕ) : T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) =
    ((Units.map (T.incl (n + 2) : A (n + 2) →* A (n + 3)) (T.g n))⁻¹ : (A (n + 3))ˣ) := rfl

/-! ### Neighbours -/

/-- `g' e e' = g⁻¹ e'`. -/
theorem g_succ_mul_e_mul_e_succ (n : ℕ) :
    (T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.e n) * T.e (n + 1) =
      T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * T.e (n + 1) := by
  have h : (T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.e n) =
      T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) *
        (T.e (n + 1) * T.incl (n + 2) (T.e n)) := by
    rw [← T.g_g_e n, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [h, mul_assoc, T.e_e_e]

/-- `e' e g' = e' g⁻¹`. -/
theorem e_succ_mul_e_mul_g_succ (n : ℕ) :
    T.e (n + 1) * T.incl (n + 2) (T.e n) * (T.g (n + 1) : A (n + 3)) =
      T.e (n + 1) * T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) := by
  have h : T.incl (n + 2) (T.e n) * (T.g (n + 1) : A (n + 3)) =
      T.incl (n + 2) (T.e n) * T.e (n + 1) *
        T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) := by
    rw [← T.e_g_g n, mul_assoc _ (T.incl (n + 2) (T.g n : A (n + 2))), ← map_mul, Units.mul_inv,
      map_one, mul_one]
  rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, T.e_e_e]

/-- `g e' = g'⁻¹ e e'`. -/
theorem g_mul_e_succ (n : ℕ) :
    T.incl (n + 2) (T.g n : A (n + 2)) * T.e (n + 1) =
      (((T.g (n + 1))⁻¹ : (A (n + 3))ˣ) : A (n + 3)) *
        (T.incl (n + 2) (T.e n) * T.e (n + 1)) := by
  rw [← T.g_g_e' n, mul_assoc (T.g (n + 1) : A (n + 3)), Units.inv_mul_cancel_left]

/-- `e' g = e' e g'⁻¹`. -/
theorem e_succ_mul_g (n : ℕ) :
    T.e (n + 1) * T.incl (n + 2) (T.g n : A (n + 2)) =
      T.e (n + 1) * T.incl (n + 2) (T.e n) *
        (((T.g (n + 1))⁻¹ : (A (n + 3))ˣ) : A (n + 3)) := by
  rw [← T.e_g_g' n, Units.mul_inv_cancel_right]

/-- `g' g g'⁻¹ = g⁻¹ g' g`. -/
theorem g_succ_conj (n : ℕ) :
    (T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.g n : A (n + 2)) *
        (((T.g (n + 1))⁻¹ : (A (n + 3))ˣ) : A (n + 3)) =
      T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * (T.g (n + 1) : A (n + 3)) *
        T.incl (n + 2) (T.g n : A (n + 2)) := by
  rw [Units.mul_inv_eq_iff_eq_mul, T.incl_g_inv, mul_assoc, mul_assoc,
    Units.eq_inv_mul_iff_mul_eq, Units.coe_map, MonoidHom.coe_coe, ← mul_assoc, ← mul_assoc]
  exact T.braid n

/-- `g'⁻¹ g g' = g g' g⁻¹`. -/
theorem g_succ_inv_conj (n : ℕ) :
    (((T.g (n + 1))⁻¹ : (A (n + 3))ˣ) : A (n + 3)) * T.incl (n + 2) (T.g n : A (n + 2)) *
        (T.g (n + 1) : A (n + 3)) =
      T.incl (n + 2) (T.g n : A (n + 2)) * (T.g (n + 1) : A (n + 3)) *
        T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) := by
  rw [T.incl_g_inv, Units.eq_mul_inv_iff_mul_eq, Units.coe_map, MonoidHom.coe_coe, mul_assoc,
    mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc]
  exact T.braid n

/-! ### Commutation -/

/-- **Two successive Jucys–Murphy elements commute.** -/
theorem commute_jm_succ : ∀ n, Commute (T.jm (n + 1)) (T.incl (n + 1) (T.jm n))
  | 0 => by simp [jm]
  | n + 1 => by
    have hy := (T.commute_g (n + 1) (T.jm n)).symm
    have he := (T.commute_e (n + 1) (T.jm n)).symm
    have hc : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.incl (n + 1) (T.jm n))) := by
      conv => arg 1; rw [jm]
      exact (((hy.mul_right ((commute_jm_succ n).symm.map (T.incl (n + 2)))).mul_right hy).add_right
        (hy.mul_right ((Commute.one_right _).sub_right he))).symm
    conv => arg 2; rw [jm]
    rw [map_add, map_mul, map_mul, map_mul, map_sub, map_one]
    exact (((T.commute_jm_g n).mul_right hc).mul_right (T.commute_jm_g n)).add_right
      ((T.commute_jm_g n).mul_right ((Commute.one_right _).sub_right (T.commute_jm_e n)))

/-! ### The invertible element and the conjugate -/

/-- The product of the crossings `L = 1 + η • jm n`. -/
def jmUnit : ∀ n, (A (n + 1))ˣ
  | 0 => 1
  | n + 1 => T.g n * Units.map (T.incl (n + 1) : A (n + 1) →* A (n + 2)) (jmUnit n) * T.g n

/-- The product of the crossings is `1 + η • jm n`. -/
theorem coe_jmUnit : ∀ n, (T.jmUnit n : A (n + 1)) = 1 + P.eta • T.jm n
  | 0 => by simp [jmUnit, jm]
  | n + 1 => by
    rw [jmUnit, Units.val_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, coe_jmUnit n,
      map_add, map_one, map_smul, mul_add, mul_one, add_mul, T.g_mul_g, jm, T.g_mul_one_sub_e,
      mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, smul_smul]
    abel

/-- The value of `1 + η • jm n` one strand higher. -/
theorem coe_jmUnit_succ (n : ℕ) : (T.jmUnit (n + 1) : A (n + 2)) =
    (T.g n : A (n + 2)) * T.incl (n + 1) (T.jmUnit n : A (n + 1)) * T.g n := rfl

/-- The inverse one strand higher. -/
theorem coe_jmUnit_succ_inv (n : ℕ) : (((T.jmUnit (n + 1))⁻¹ : (A (n + 2))ˣ) : A (n + 2)) =
    (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) *
      T.incl (n + 1) (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) *
        (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) := by
  rw [jmUnit, mul_inv_rev, mul_inv_rev, mul_assoc]
  simp only [Units.val_mul, ← map_inv, Units.coe_map, MonoidHom.coe_coe]

/-- The element that the next Jucys–Murphy element equals on the cup over a cap. -/
def conjJm (n : ℕ) : A (n + 1) :=
  -(T.jm n + P.cst • 1) * (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1))

/-- `w + c = -r⁻² y L⁻¹`. -/
theorem conjJm_add_cst (n : ℕ) : T.conjJm n + P.cst • 1 =
    -((P.r : k)⁻¹ ^ 2) • (T.jm n * (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1))) := by
  obtain ⟨z, hz, h1⟩ : ∃ z, z = (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) ∧
      (1 + P.eta • T.jm n) * z = 1 := ⟨_, rfl, by rw [← coe_jmUnit, Units.mul_inv]⟩
  simp only [add_mul, one_mul, smul_mul_assoc] at h1
  rw [conjJm, ← hz, ← P.one_sub_eta_mul_cst]
  simp only [neg_mul, add_mul, one_mul, smul_mul_assoc]
  linear_combination (norm := module) -P.cst • h1

/-- `w` in terms of one strand lower. -/
theorem conjJm_succ (n : ℕ) : T.conjJm (n + 1) =
    (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * T.incl (n + 1) (T.conjJm n + P.cst • 1) *
        (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) -
      ((P.r : k)⁻¹ ^ 2) • (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) +
      (P.r : k)⁻¹ • T.e n - P.cst • 1 := by
  set gi := (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) with hgi
  set z := (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1))
  have hge : (T.g n : A (n + 2)) * (1 - T.e n) * gi = 1 - T.e n := by
    rw [T.g_mul_one_sub_e, sub_mul, hgi, Units.mul_inv, smul_mul_assoc, T.e_mul_g_inv, smul_smul,
      inv_mul_cancel₀ P.r.ne_zero, one_smul]
  have hgdef : (T.g n : A (n + 2)) = gi + P.eta • (1 - T.e n) := by
    rw [hgi, T.g_inv_eq]; abel
  have key : T.jm (n + 1) * (((T.jmUnit (n + 1))⁻¹ : (A (n + 2))ˣ) : A (n + 2)) =
      gi * T.incl (n + 1) (T.jm n * z) * gi + gi - (P.r : k) • T.e n := by
    rw [T.coe_jmUnit_succ_inv, ← hgi]
    conv_lhs => rw [jm, add_mul]
    have e1 : (T.g n : A (n + 2)) * T.incl (n + 1) (T.jm n) * T.g n * (gi * T.incl (n + 1) z * gi) =
        (T.g n : A (n + 2)) * T.incl (n + 1) (T.jm n * z) * gi := by
      rw [map_mul]
      simp only [← mul_assoc, hgi, Units.mul_inv_cancel_right]
    have e2 : (T.g n : A (n + 2)) * (1 - T.e n) * (gi * T.incl (n + 1) z * gi) =
        (1 - T.e n) * T.incl (n + 1) z * gi := by
      rw [← mul_assoc, ← mul_assoc, hge]
    have e3 : T.incl (n + 1) z + P.eta • T.incl (n + 1) (T.jm n * z) = 1 := by
      rw [← map_smul, ← map_add, ← smul_mul_assoc]
      nth_rw 1 [← one_mul z]
      rw [← add_mul, ← coe_jmUnit, Units.mul_inv, map_one]
    rw [e1, e2, hgdef, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      add_assoc (gi * _ * gi)]
    rw [show P.eta • ((1 - T.e n) * T.incl (n + 1) (T.jm n * z) * gi) +
        (1 - T.e n) * T.incl (n + 1) z * gi = gi - (P.r : k) • T.e n by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add, add_comm (P.eta • _), e3,
        mul_one,
        sub_mul, one_mul, hgi, T.e_mul_g_inv]]
    abel
  rw [eq_sub_iff_add_eq, T.conjJm_add_cst, key, T.conjJm_add_cst, map_smul, mul_smul_comm,
    smul_mul_assoc]
  have hr : (P.r : k)⁻¹ ^ 2 * (P.r : k) = (P.r : k)⁻¹ := by
    rw [pow_two, mul_assoc, inv_mul_cancel₀ P.r.ne_zero, mul_one]
  rw [smul_sub, smul_add, smul_smul, neg_mul, hr]
  module

/-- `y' e = w e` and `e y' = e w`. -/
theorem jm_succ_mul_e_and : ∀ n,
    T.jm (n + 1) * T.e n = T.incl (n + 1) (T.conjJm n) * T.e n ∧
      T.e n * T.jm (n + 1) = T.e n * T.incl (n + 1) (T.conjJm n)
  | 0 => by
    have hc : T.incl 1 (T.conjJm 0) = -P.cst • 1 := by
      simp [conjJm, jm, jmUnit, map_smul]
    simp only [hc, jm, map_zero, mul_zero, zero_mul, zero_add]
    rw [T.g_mul_one_sub_e, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, T.g_mul_e, T.e_mul_g, T.e_mul_e, smul_smul, ← sub_smul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Param.cst]
    constructor <;> module
  | n + 1 => by
    obtain ⟨ih, ih'⟩ := jm_succ_mul_e_and n
    set g := T.incl (n + 2) (T.g n : A (n + 2))
    set gi := T.incl (n + 2) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2))
    set e := T.incl (n + 2) (T.e n)
    set g' := (T.g (n + 1) : A (n + 3))
    set gi' := (((T.g (n + 1))⁻¹ : (A (n + 3))ˣ) : A (n + 3))
    set e' := T.e (n + 1)
    set Y := T.incl (n + 2) (T.incl (n + 1) (T.jm n))
    set W := T.incl (n + 2) (T.incl (n + 1) (T.conjJm n + P.cst • 1))
    have hr := P.r.ne_zero
    have hW : T.incl (n + 2) (T.conjJm (n + 1)) =
        gi * W * gi - ((P.r : k)⁻¹ ^ 2) • gi + (P.r : k)⁻¹ • e - P.cst • 1 := by
      rw [T.conjJm_succ, map_sub, map_add, map_sub, map_mul, map_mul, map_smul, map_smul,
        map_smul, map_one]
    have hy : T.incl (n + 2) (T.jm (n + 1)) = g * Y * g + g - (P.r : k)⁻¹ • e := by
      rw [jm, T.g_mul_one_sub_e, map_add, map_mul, map_mul, map_sub, map_smul]
      abel
    have hgYe : g * Y * e = (P.r : k) • (W * e) := by
      have h := congrArg (fun t => T.incl (n + 2) t) ih
      simp only [map_mul, hy, sub_mul, add_mul, smul_mul_assoc] at h
      have hge : g * e = (P.r : k)⁻¹ • e := by simp only [g, e, ← map_mul, T.g_mul_e, map_smul]
      have hee : e * e = P.d • e := by simp only [e, ← map_mul, T.e_mul_e, map_smul]
      rw [mul_assoc _ g e, hge, hee, mul_smul_comm, smul_smul] at h
      have h' : g * Y * e = (P.r : k) • (T.incl (n + 2) (T.incl (n + 1) (T.conjJm n)) * e) -
          e + P.d • e := by
        rw [← h]
        match_scalars <;> field_simp
        all_goals ring
      simp only [W]
      rw [h', map_add, map_add, map_smul, map_smul, map_one, map_one, add_mul, smul_mul_assoc,
        one_mul, smul_add, smul_smul, P.r_mul_cst, sub_smul, one_smul]
      abel
    have heYg : e * Y * g = (P.r : k) • (e * W) := by
      have h := congrArg (fun t => T.incl (n + 2) t) ih'
      simp only [map_mul, hy, mul_sub, mul_add, mul_smul_comm] at h
      have hge : e * g = (P.r : k)⁻¹ • e := by simp only [g, e, ← map_mul, T.e_mul_g, map_smul]
      have hee : e * e = P.d • e := by simp only [e, ← map_mul, T.e_mul_e, map_smul]
      rw [hge, hee, mul_assoc g Y, ← mul_assoc e g, hge, smul_mul_assoc, smul_smul] at h
      have h' : e * Y * g = (P.r : k) • (e * T.incl (n + 2) (T.incl (n + 1) (T.conjJm n))) -
          e + P.d • e := by
        rw [← h, ← mul_assoc e Y g]
        match_scalars <;> field_simp
        all_goals ring
      simp only [W]
      rw [h', map_add, map_add, map_smul, map_smul, map_one, map_one, mul_add, mul_smul_comm,
        mul_one, smul_add, smul_smul, P.r_mul_cst, sub_smul, one_smul]
      abel
    have hWg' : g' * W = W * g' := (T.commute_g (n + 1) _).eq
    have hYgi' : gi' * Y = Y * gi' := ((T.commute_g (n + 1) _).units_inv_left).eq
    rw [hW, jm, T.g_mul_one_sub_e, hy]
    constructor
    · change (g' * (g * Y * g + g - (P.r : k)⁻¹ • e) * g' + (g' - (P.r : k)⁻¹ • e')) * e' =
        (gi * W * gi - ((P.r : k)⁻¹ ^ 2) • gi + (P.r : k)⁻¹ • e - P.cst • 1) * e'
      have e1 : g' * g * Y * g * e' = (P.r : k) • (gi * W * gi * e') := by
        calc g' * g * Y * g * e' = g' * g * (Y * gi') * (e * e') := by
              rw [mul_assoc (g' * g * Y), show g * e' = gi' * (e * e') from T.g_mul_e_succ n]
              simp only [mul_assoc]
          _ = g' * g * gi' * Y * e * e' := by rw [← hYgi']; simp only [mul_assoc]
          _ = gi * g' * (g * Y * e) * e' := by
              rw [show g' * g * gi' = gi * g' * g from T.g_succ_conj n]; simp only [mul_assoc]
          _ = (P.r : k) • (gi * (g' * W) * e * e') := by
              rw [hgYe]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = (P.r : k) • (gi * W * (g' * e * e')) := by rw [hWg']; simp only [mul_assoc]
          _ = _ := by
              rw [show g' * e * e' = gi * e' from T.g_succ_mul_e_mul_e_succ n]
              simp only [mul_assoc]
      have e2 : g' * g * e' = e * e' := T.g_g_e' n
      have e3 : g' * e * e' = gi * e' := T.g_succ_mul_e_mul_e_succ n
      simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
        show g' * e' = (P.r : k)⁻¹ • e' from T.g_mul_e _, show e' * e' = P.d • e' from T.e_mul_e _,
        smul_smul, one_mul] at e1 e2 e3 ⊢
      rw [e1, e2, e3]
      match_scalars <;> field_simp
      all_goals first | ring1 | linear_combination P.r_mul_cst
    · change e' * (g' * (g * Y * g + g - (P.r : k)⁻¹ • e) * g' + (g' - (P.r : k)⁻¹ • e')) =
        e' * (gi * W * gi - ((P.r : k)⁻¹ ^ 2) • gi + (P.r : k)⁻¹ • e - P.cst • 1)
      have e1 : e' * g * Y * g * g' = (P.r : k) • (e' * gi * W * gi) := by
        calc e' * g * Y * g * g' = e' * e * (gi' * Y) * g * g' := by
              rw [show e' * g = e' * e * gi' from T.e_succ_mul_g n]
              simp only [mul_assoc]
          _ = e' * e * Y * (gi' * g * g') := by rw [hYgi']; simp only [mul_assoc]
          _ = e' * (e * Y * g) * g' * gi := by
              rw [show gi' * g * g' = g * g' * gi from T.g_succ_inv_conj n]; simp only [mul_assoc]
          _ = (P.r : k) • (e' * e * (W * g') * gi) := by
              rw [heYg]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = (P.r : k) • ((e' * e * g') * W * gi) := by rw [← hWg']; simp only [mul_assoc]
          _ = _ := by
              rw [show e' * e * g' = e' * gi from T.e_succ_mul_e_mul_g_succ n]
      have e2 : e' * g * g' = e' * e := T.e_g_g' n
      have e3 : e' * e * g' = e' * gi := T.e_succ_mul_e_mul_g_succ n
      have eg : ∀ t, e' * (g' * t) = (P.r : k)⁻¹ • (e' * t) := fun t => by
        rw [← mul_assoc, show e' * g' = (P.r : k)⁻¹ • e' from T.e_mul_g _, smul_mul_assoc]
      simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
        eg, show e' * g' = (P.r : k)⁻¹ • e' from T.e_mul_g _,
        show e' * e' = P.d • e' from T.e_mul_e _, smul_smul, mul_one] at e1 e2 e3 ⊢
      rw [e1, e2, e3]
      match_scalars <;> field_simp
      all_goals first | ring1 | linear_combination P.r_mul_cst

/-- `y' e = w e`. -/
theorem jm_succ_mul_e (n : ℕ) : T.jm (n + 1) * T.e n = T.incl (n + 1) (T.conjJm n) * T.e n :=
  (T.jm_succ_mul_e_and n).1

/-- `e y' = e w`. -/
theorem e_mul_jm_succ (n : ℕ) : T.e n * T.jm (n + 1) = T.e n * T.incl (n + 1) (T.conjJm n) :=
  (T.jm_succ_mul_e_and n).2

/-- `y' g⁻¹ = g y + 1 - e` and `g⁻¹ y' = y g + 1 - e`. -/
theorem jm_succ_mul_g_inv (n : ℕ) :
    T.jm (n + 1) * (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) =
        (T.g n : A (n + 2)) * T.incl (n + 1) (T.jm n) + (1 - T.e n) ∧
      (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * T.jm (n + 1) =
        T.incl (n + 1) (T.jm n) * T.g n + (1 - T.e n) := by
  rw [jm]
  constructor
  · rw [add_mul, Units.mul_inv_cancel_right, T.g_mul_one_sub_e, sub_mul, Units.mul_inv,
      smul_mul_assoc, T.e_mul_g_inv, smul_smul, inv_mul_cancel₀ P.r.ne_zero, one_smul]
  · rw [mul_add, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_left]

/-- `g y = y' g - (1 + η y') + (1 + η w) e`. -/
theorem g_mul_jm (n : ℕ) : (T.g n : A (n + 2)) * T.incl (n + 1) (T.jm n) =
    T.jm (n + 1) * T.g n - (1 + P.eta • T.jm (n + 1)) +
      T.incl (n + 1) (1 + P.eta • T.conjJm n) * T.e n := by
  have h := (T.jm_succ_mul_g_inv n).1
  rw [T.g_inv_eq, mul_sub, mul_smul_comm, mul_sub, mul_one, T.jm_succ_mul_e] at h
  rw [map_add, map_one, map_smul, add_mul, one_mul, smul_mul_assoc, ← sub_eq_zero]
  rw [← sub_eq_zero] at h
  linear_combination (norm := module) -h

/-- `y g = g y' - (1 + η y') + e (1 + η w)`. -/
theorem jm_mul_g (n : ℕ) : T.incl (n + 1) (T.jm n) * (T.g n : A (n + 2)) =
    (T.g n : A (n + 2)) * T.jm (n + 1) - (1 + P.eta • T.jm (n + 1)) +
      T.e n * T.incl (n + 1) (1 + P.eta • T.conjJm n) := by
  have h := (T.jm_succ_mul_g_inv n).2
  rw [T.g_inv_eq, sub_mul, smul_mul_assoc, sub_mul, one_mul, T.e_mul_jm_succ] at h
  rw [map_add, map_one, map_smul, mul_add, mul_one, mul_smul_comm, ← sub_eq_zero]
  rw [← sub_eq_zero] at h
  linear_combination (norm := module) -h

end Tower

end TubaWenzl
