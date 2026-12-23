import Canon.Lemmas.FurtherTheorems.KnotsQuivers.LineClosure
import Canon.Lemmas.QuiverSeries.RibbonSkein.Coordinates

/-!
# The crossings as permutations of coordinates
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K]

/-- The rewriting of positive webs in negative ones, on coordinates indexed by pairs. -/
noncomputable def expandPair (q : K) (f : ℕ → ℕ → K) (h n : ℕ) : K :=
  ∑ u ∈ range (n + 1), crossCoeff q (h + u) (h + u) u * f (h + u) (n - u)

/-- The coefficients of a crossing in terms of `(q²; q²)_n`. -/
theorem crossCoeff_add_self {q : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (h u : ℕ) :
    crossCoeff q (h + u) (h + u) u = (-1) ^ u * (q ^ (2 * h * u + u))⁻¹ *
      (qPochhammerSelf (q ^ 2) (h + u) ^ 2 /
        (qPochhammerSelf (q ^ 2) h ^ 2 * qPochhammerSelf (q ^ 2) u)) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  rw [crossCoeff_self_eq hq hq0 (Nat.le_add_left u h), Nat.add_sub_cancel, pochCoeff,
    if_pos (Nat.le_add_left u h), Nat.add_sub_cancel,
    show ((u : ℤ) * u - 2 * (((h + u : ℕ) : ℤ) * u)) = -((u ^ 2 + 2 * h * u : ℕ) : ℤ) by
      push_cast; ring, zpow_neg, zpow_natCast]
  have h7 : (q ^ 2) ^ u.choose 2 * q ^ u = q ^ u ^ 2 := by
    rw [← pow_mul, ← pow_add, two_mul_choose_two_add]
  have := hne h; have := hne u; have := hne (h + u)
  rw [pow_add q, ← h7]
  field_simp
  ring

/-- A crossing and its inverse cancel. -/
theorem expandPair_expandPair_inv {q : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0)
    (f : ℕ → ℕ → K) : expandPair q (expandPair q⁻¹ f) = f := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have key : ∀ h u v : ℕ, crossCoeff q (h + u) (h + u) u *
      crossCoeff q⁻¹ (h + u + v) (h + u + v) v = (q ^ (2 * h * (u + v) + (u + v) ^ 2))⁻¹ *
        (qPochhammerSelf (q ^ 2) (h + u + v) ^ 2 / (qPochhammerSelf (q ^ 2) h ^ 2 *
          qPochhammerSelf (q ^ 2) (u + v))) *
        (gaussBinom (q ^ 2) (u + v) u *
          ((-1) ^ u * (q ^ 2) ^ u.choose 2 * 1 ^ u)) := fun h u v => by
    have h1 := eq_div_of_mul_eq (mul_ne_zero (hne u) (hne v))
      (gaussBinom_mul_qPochhammerSelf (q ^ 2) u v)
    have h7 : (q ^ 2) ^ u.choose 2 * q ^ u = q ^ u ^ 2 := by
      rw [← pow_mul, ← pow_add, two_mul_choose_two_add]
    have hs : ((-1 : K) ^ v) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hv : q ^ ((v : ℤ) - v * v) = q ^ v * (q ^ v ^ 2)⁻¹ := by
      rw [zpow_sub₀ hq0, zpow_natCast, div_eq_mul_inv, ← Nat.cast_mul, zpow_natCast, sq v]
    rw [crossCoeff_inv_self hq hq0 (Nat.le_add_left v (h + u)), crossCoeff_add_self hq hq0,
      crossCoeff_add_self hq hq0, h1, hv, one_pow, mul_one,
      show q ^ (2 * h * (u + v) + (u + v) ^ 2) =
        q ^ (2 * h * u + 2 * h * v + 2 * u * v + v ^ 2) * q ^ u ^ 2 by rw [← pow_add]; ring, ← h7]
    have := hne h; have := hne u; have := hne v; have := hne (h + u); have := hne (h + u + v)
    have := hne (u + v)
    field_simp
    rw [hs, one_mul]
    ring
  funext h n
  have hflip := sum_range_diag_flip (n + 1) fun u v => crossCoeff q (h + u) (h + u) u *
    (crossCoeff q⁻¹ (h + u + v) (h + u + v) v * f (h + u + v) (n - u - v))
  rw [expandPair]
  refine Eq.trans (sum_congr rfl fun u hu => ?_) (hflip.symm.trans ?_)
  · rw [expandPair, mul_sum, show n + 1 - u = n - u + 1 by have := mem_range.1 hu; omega]
  · rw [sum_range_succ', sum_eq_zero fun w hw => ?_]
    · simp [crossCoeff_zero (show ∀ n, 0 < n → (q⁻¹ ^ 2) ^ n ≠ 1 from fun n hn h => by
        rw [inv_pow, inv_pow, inv_eq_one] at h; exact hp n hn h), crossCoeff_zero hp]
    · have hz := sum_gaussBinom_choose (q ^ 2) (w + 1) (1 : K)
      rw [qPochhammer_succ_left, sub_self, zero_mul] at hz
      rw [← mul_zero ((q ^ (2 * h * (w + 1) + (w + 1) ^ 2))⁻¹ *
        (qPochhammerSelf (q ^ 2) (h + (w + 1)) ^ 2 / (qPochhammerSelf (q ^ 2) h ^ 2 *
          qPochhammerSelf (q ^ 2) (w + 1))) * f (h + (w + 1)) (n - (w + 1))), ← hz, mul_sum]
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨v, hv⟩ : ∃ v, w + 1 = u + v := ⟨w + 1 - u, by have := mem_range.1 hu; omega⟩
      rw [hv, Nat.add_sub_cancel_left, Nat.sub_sub, ← mul_assoc, key, ← Nat.add_assoc h u v]
      ring

/-- The inverse of a parameter that is no root of unity is none. -/
theorem inv_pow_ne_one {q : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (n : ℕ) (hn : 0 < n) : q⁻¹ ^ n ≠ 1 :=
  fun h => hq n hn (by rwa [inv_pow, inv_eq_one] at h)

section Perms

variable {q a : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)

/-- The rewriting of positive webs in negative ones, as a permutation of coordinates. -/
noncomputable def expandPerm : Equiv.Perm (ℕ → ℕ → K) where
  toFun := expandPair q
  invFun := expandPair q⁻¹
  left_inv f := by simpa using expandPair_expandPair_inv (inv_pow_ne_one hq) (inv_ne_zero hq0) f
  right_inv := expandPair_expandPair_inv hq hq0

/-- The exchange of indices, as a permutation of coordinates. -/
noncomputable def swapPerm : Equiv.Perm (ℕ → ℕ → K) where
  toFun := swapOp q
  invFun := swapOp q⁻¹
  left_inv f := by
    funext h n
    rw [swapOp, swapOp, ← mul_assoc, inv_pow, mul_right_comm 2 h n,
      inv_mul_cancel₀ (pow_ne_zero _ hq0), one_mul]
  right_inv f := by
    funext h n
    rw [swapOp, swapOp, ← mul_assoc, inv_pow, mul_right_comm 2 h n,
      mul_inv_cancel₀ (pow_ne_zero _ hq0), one_mul]

/-- The multiplication by the twist factor of the whole cable. -/
noncomputable def twistPerm : Equiv.Perm (ℕ → ℕ → K) where
  toFun f k l := twistFactor q a (k + l) * f k l
  invFun f k l := (twistFactor q a (k + l))⁻¹ * f k l
  left_inv f := by
    funext k l
    exact inv_mul_cancel_left₀ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)) _
  right_inv f := by
    funext k l
    exact mul_inv_cancel_left₀ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)) _

/-- The multiplication by the squared ratio of twist factors. -/
noncomputable def ratioPerm : Equiv.Perm (ℕ → ℕ → K) where
  toFun f k l := (twistFactor q a k / twistFactor q a (k + l)) ^ 2 * f k l
  invFun f k l := (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * f k l
  left_inv f := by
    have h : ∀ n, twistFactor q a n ≠ 0 := fun n =>
      mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
    funext k l
    have := h k; have := h (k + l)
    field_simp
  right_inv f := by
    have h : ∀ n, twistFactor q a n ≠ 0 := fun n =>
      mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
    funext k l
    have := h k; have := h (k + l)
    field_simp

/-- The crossing of the upward cables. -/
noncomputable def crossPerm : Equiv.Perm (ℕ → ℕ → K) := expandPerm hq hq0 * swapPerm hq0

/-- The double crossing with the downward cable. -/
noncomputable def turnPerm : Equiv.Perm (ℕ → ℕ → K) := ratioPerm hq0 ha * (expandPerm hq hq0)⁻¹

/-- Powers of the twist. -/
theorem twistPerm_zpow_apply (e : ℤ) (f : ℕ → ℕ → K) (k l : ℕ) :
    (twistPerm hq0 ha ^ e) f k l = twistFactor q a (k + l) ^ e * f k l := by
  have h : twistFactor q a (k + l) ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  induction e using Int.induction_on generalizing f with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one₀ h, mul_assoc]
    rfl
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one₀ h, mul_assoc]
    rfl

/-- The twist commutes with the rewriting of webs. -/
theorem commute_twistPerm_expandPerm : Commute (twistPerm hq0 ha) (expandPerm hq hq0) := by
  refine Equiv.ext fun f => funext fun h => funext fun n => ?_
  change twistFactor q a (h + n) * expandPair q f h n =
    expandPair q (fun k l => twistFactor q a (k + l) * f k l) h n
  rw [expandPair, expandPair, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [show h + u + (n - u) = h + n by have := mem_range.1 hu; omega]
  ring

/-- The twist commutes with the exchange of indices. -/
theorem commute_twistPerm_swapPerm : Commute (twistPerm hq0 ha) (swapPerm hq0) := by
  refine Equiv.ext fun f => funext fun h => funext fun n => ?_
  change twistFactor q a (h + n) * (q ^ (2 * h * n) * f n h) =
    q ^ (2 * h * n) * (twistFactor q a (n + h) * f n h)
  rw [add_comm n h]
  ring

/-- The exchange of indices and the ratio of twist factors. -/
theorem swapPerm_mul_ratioPerm_mul_swapPerm :
    swapPerm hq0 * ratioPerm hq0 ha * swapPerm hq0 =
      twistPerm hq0 ha ^ (-2 : ℤ) * (ratioPerm hq0 ha)⁻¹ := by
  have ht : ∀ n, twistFactor q a n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  refine Equiv.ext fun f => funext fun h => funext fun n => ?_
  rw [Equiv.Perm.mul_apply (twistPerm hq0 ha ^ (-2 : ℤ)), twistPerm_zpow_apply]
  change q ^ (2 * h * n) * ((twistFactor q a n / twistFactor q a (n + h)) ^ 2 *
    (q ^ (2 * n * h) * f h n)) = twistFactor q a (h + n) ^ (-2 : ℤ) *
      ((twistFactor q a (h + n) / twistFactor q a h) ^ 2 * f h n)
  rw [add_comm n h, twistFactor_add, zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl,
    zpow_natCast]
  have := ht h; have := ht n
  field_simp
  ring

/-- The braid relation of the two kinds of crossings, up to a twist. -/
theorem turnPerm_mul_crossPerm_mul_turnPerm :
    turnPerm hq hq0 ha * crossPerm hq hq0 * turnPerm hq hq0 ha =
      twistPerm hq0 ha ^ (-2 : ℤ) * (crossPerm hq hq0)⁻¹ := by
  have h := swapPerm_mul_ratioPerm_mul_swapPerm hq0 ha
  have hc := (commute_twistPerm_swapPerm hq0 ha).zpow_left (-2)
  have h1 : ratioPerm hq0 ha * swapPerm hq0 * ratioPerm hq0 ha =
      twistPerm hq0 ha ^ (-2 : ℤ) * (swapPerm hq0)⁻¹ := by
    rw [(hc.inv_right).eq, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, h, inv_mul_cancel_right]
  rw [turnPerm, crossPerm, mul_inv_rev, ← mul_assoc (twistPerm hq0 ha ^ (-2 : ℤ)), ← h1]
  group

end Perms

end FurtherTheorems.KnotsQuivers
