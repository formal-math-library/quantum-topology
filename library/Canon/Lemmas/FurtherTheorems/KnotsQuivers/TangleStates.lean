import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TangleForms
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TanglePerms

/-!
# Rational tangles in quiver form
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K] {q a : K}

/-- Coordinates times the inverse square of a Gaussian binomial coefficient. -/
noncomputable def normPair (q : K) (f : ℕ → ℕ → K) (k l : ℕ) : K :=
  (qPochhammerSelf (q ^ 2) k * qPochhammerSelf (q ^ 2) l / qPochhammerSelf (q ^ 2) (k + l)) ^ 2 *
    f k l

/-- The crossing on normalised coordinates. -/
theorem expandOp_normPair (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (f : ℕ → ℕ → K) :
    expandOp q (normPair q f) = normPair q (expandPair q f) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  funext h n
  rw [expandOp, normPair, expandPair, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨s, rfl⟩ : ∃ s, n = u + s := ⟨n - u, by have := mem_range.1 hu; omega⟩
  have h7 : (q ^ 2) ^ u.choose 2 * q ^ u = q ^ u ^ 2 := by
    rw [← pow_mul, ← pow_add, two_mul_choose_two_add]
  rw [gaussBinom_eq_div hq, eq_div_of_mul_eq (hne s) (prod_pow_sub_pow (q ^ 2) u s),
    crossCoeff_add_self hq hq0, normPair, Nat.add_sub_cancel_left, Nat.add_assoc h u s,
    pow_add q, pow_add q, ← h7]
  have := hne h; have := hne u; have := hne s; have := hne (h + u); have := hne (u + s)
  have := hne (h + (u + s))
  field_simp

/-- The exchange of indices on normalised coordinates. -/
theorem swapOp_normPair (f : ℕ → ℕ → K) : swapOp q (normPair q f) = normPair q (swapOp q f) := by
  funext h n
  rw [swapOp, normPair, normPair, swapOp, add_comm n h]
  ring

/-- An even power of a twist factor has phases zero. -/
theorem isPhaseMonomial_twist {ι : Type*} [Fintype ι] [DecidableEq ι] (hq0 : q ≠ 0)
    (s : Finset ι) (e : ℤ) : IsPhaseMonomial q (a ^ 2) 0
      fun d : ι → ℕ => twistFactor q a (∑ i ∈ s, d i) ^ (2 * e) := by
  let v : ι → ℤ := fun i => if i ∈ s then 1 else 0
  have hv (c : ℤ) (d : ι → ℕ) : ∑ i, c * v i * d i = c * ((∑ i ∈ s, d i : ℕ) : ℤ) := by
    simp [v, ← mul_sum]
  refine ⟨fun i => -(2 * e) * v i, fun i => e * v i, fun i j => 2 * e * v j * v i, ?_, fun i => ?_,
    fun d => ?_⟩
  · ext i j
    exact mul_right_comm _ _ _
  · by_cases hi : i ∈ s
    · simp only [v, if_pos hi, Pi.zero_apply]
      rw [show 2 * e * 1 * 1 - -(2 * e) * 1 = 4 * e by ring, Int.cast_mul]
      exact zero_mul _
    · simp [v, hi]
  · have hC : ∑ i, ∑ j, 2 * e * v j * v i * d i * d j =
        2 * e * ((∑ i ∈ s, d i : ℕ) : ℤ) * ((∑ i ∈ s, d i : ℕ) : ℤ) := by
      rw [← hv]
      refine sum_congr rfl fun i _ => ?_
      rw [← hv, sum_mul, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    simp only [hv, hC, twistFactor_eq_zpow]
    generalize ((∑ i ∈ s, d i : ℕ) : ℤ) = n
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, show -(2 * e) * n = 2 * (-(e * n)) by ring, zpow_mul (-q),
      zpow_ofNat (-q) 2, neg_sq, ← zpow_ofNat q 2, ← zpow_mul, ← zpow_ofNat a 2, ← zpow_mul,
      show (n * n - n) * (2 * e) = 2 * -(e * n) + 2 * e * n * n by ring, zpow_add₀ hq0]
    ring_nf

/-- A squared ratio of twist factors has phases zero. -/
theorem isPhaseMonomial_ratio (hq0 : q ≠ 0) (ha : a ≠ 0) : IsPhaseMonomial q (a ^ 2) 0
    fun d : Fin 2 → ℕ => (twistFactor q a (d 0 + d 1) / twistFactor q a (d 0)) ^ 2 := by
  convert ((isPhaseMonomial_twist (ι := Fin 2) (a := a) hq0 univ 1).mul hq0 (pow_ne_zero 2 ha)
    (isPhaseMonomial_twist hq0 {0} (-1))).congr (add_zero 0) using 2 with d
  rw [Fin.sum_univ_two, sum_singleton, div_pow, mul_one, mul_neg_one, zpow_neg, zpow_ofNat,
    zpow_ofNat, div_eq_mul_inv]

/-- The monomial of a double crossing with the downward cable. -/
theorem isPhaseMonomial_turn (hq0 : q ≠ 0) (ha : a ≠ 0) : IsPhaseMonomial q (a ^ 2) ![-1, 0]
    fun d : Fin 2 → ℕ => (q ^ d 0 ^ 2)⁻¹ *
      (twistFactor q a (d 0 + d 1) / twistFactor q a (d 0)) ^ 2 :=
  ((isPhaseMonomial_sq 0).fun_inv.mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_ratio hq0 ha)).congr
    (by decide)

/-- Coordinates in the first quiver form. -/
def IsPlusForm (q a : K) (f : ℕ → ℕ → K) : Prop :=
  ∃ c : ZMod 4, IsPhaseFamily q (a ^ 2) ![c - 1, c] (plusFamily q (normPair q f))

/-- Coordinates in the second quiver form. -/
def IsMinusForm (q a : K) (f : ℕ → ℕ → K) : Prop :=
  ∃ c : ZMod 4, IsPhaseFamily q (a ^ 2) ![c - 1, c] (minusFamily q (normPair q f))

/-- Coordinates in the first quiver form in the basis of ladders. -/
def IsLadderForm (q a : K) (f : ℕ → ℕ → K) : Prop :=
  ∃ (V : ℕ → ℕ → K) (c : ZMod 4), IsPhaseFamily q (a ^ 2) ![c - 1, c] (plusFamily q V) ∧
    normPair q f = ladderOp q V

section Forms

variable (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0) {f : ℕ → ℕ → K}

/-- The crossing of the upward cables on normalised coordinates. -/
theorem normPair_crossPerm : normPair q (crossPerm hq hq0 f) =
    expandOp q (swapOp q (normPair q f)) := by
  rw [swapOp_normPair, expandOp_normPair hq hq0]
  rfl

/-- The double crossing with the downward cable on normalised coordinates. -/
theorem normPair_turnPerm_inv : normPair q ((turnPerm hq hq0 ha)⁻¹ f) =
    expandOp q fun k l => (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * normPair q f k l := by
  have h : (fun k l => (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * normPair q f k l) =
      normPair q fun k l => (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * f k l := by
    funext k l
    exact mul_left_comm _ _ _
  rw [h, expandOp_normPair hq hq0]
  rfl

include hq hq0 ha

/-- The form in the basis of ladders gives the first form. -/
theorem IsLadderForm.isPlusForm (h : IsLadderForm q a f) : IsPlusForm q a f := by
  obtain ⟨V, c, hV, hf⟩ := h
  exact ⟨c, hf ▸ isPhaseFamily_ladderOp hq hq0 (pow_ne_zero 2 ha) hV⟩

/-- A crossing turns the form in the basis of ladders into the second form. -/
theorem IsLadderForm.isMinusForm (h : IsLadderForm q a f) :
    IsMinusForm q a (crossPerm hq hq0 f) := by
  obtain ⟨V, c, hV, hf⟩ := h
  refine ⟨c + 1, ?_⟩
  rw [normPair_crossPerm, hf, expandOp_swapOp_ladderOp hq0, add_sub_cancel_right]
  exact isPhaseFamily_ladderOp_crossOp hq hq0 (pow_ne_zero 2 ha) hV

/-- Two crossings keep the form in the basis of ladders. -/
theorem IsLadderForm.crossPerm_crossPerm (h : IsLadderForm q a f) :
    IsLadderForm q a (crossPerm hq hq0 (crossPerm hq hq0 f)) := by
  obtain ⟨V, c, hV, hf⟩ := h
  refine ⟨crossOp q (crossOp q V), c + 2, ?_, ?_⟩
  · rw [show c + 2 - 1 = c + 1 by ring]
    exact isPhaseFamily_crossOp_crossOp hq hq0 (pow_ne_zero 2 ha) hV
  · rw [normPair_crossPerm, normPair_crossPerm, hf, expandOp_swapOp_ladderOp hq0,
      expandOp_swapOp_ladderOp hq0]

/-- A double crossing keeps the second form. -/
theorem IsMinusForm.turnPerm_inv (h : IsMinusForm q a f) :
    IsMinusForm q a ((turnPerm hq hq0 ha)⁻¹ f) := by
  obtain ⟨c, hf⟩ := h
  refine ⟨c, ?_⟩
  rw [normPair_turnPerm_inv]
  refine isPhaseFamily_expandOp hq hq0 (pow_ne_zero 2 ha) ?_
  convert (hf.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_ratio hq0 ha)).congr
    (add_zero _) using 2 with g
  exact mul_div_assoc _ _ _

/-- The double crossing with the downward cable in the basis of ladders. -/
theorem normPair_turnPerm_inv_eq : normPair q ((turnPerm hq hq0 ha)⁻¹ f) = ladderOp q (turnOp q
    fun k l => (q ^ k ^ 2)⁻¹ * (twistFactor q a (k + l) / twistFactor q a k) ^ 2 *
      normPair q f k l) := by
  rw [normPair_turnPerm_inv, ladderOp_turnOp hq0]
  simp only [mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ hq0)]

/-- A double crossing turns the first form into the form in the basis of ladders. -/
theorem IsPlusForm.turnPerm_inv (h : IsPlusForm q a f) :
    IsLadderForm q a ((turnPerm hq hq0 ha)⁻¹ f) := by
  obtain ⟨c, hf⟩ := h
  refine ⟨_, c, isPhaseFamily_turnOp hq hq0 (pow_ne_zero 2 ha) ?_,
    normPair_turnPerm_inv_eq hq hq0 ha⟩
  convert (hf.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_turn hq0 ha)).congr
    (show _ = ![c - 2, c] by simp; ring) using 2 with g
  exact mul_div_assoc _ _ _

/-- A double crossing and a crossing turn the second form into the form in the basis of ladders. -/
theorem IsMinusForm.crossPerm_turnPerm_inv (h : IsMinusForm q a f) :
    IsLadderForm q a (crossPerm hq hq0 ((turnPerm hq hq0 ha)⁻¹ f)) := by
  obtain ⟨c, hf⟩ := h
  refine ⟨crossOp q (turnOp q fun k l => (q ^ k ^ 2)⁻¹ *
    (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * normPair q f k l), c + 1, ?_, ?_⟩
  · rw [add_sub_cancel_right]
    refine isPhaseFamily_crossOp_turnOp hq hq0 (pow_ne_zero 2 ha) ?_
    convert (hf.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_turn hq0 ha)).congr
      (show _ = ![c - 2, c] by simp; ring) using 2 with g
    exact mul_div_assoc _ _ _
  · rw [normPair_crossPerm, normPair_turnPerm_inv_eq, expandOp_swapOp_ladderOp hq0]

end Forms

end FurtherTheorems.KnotsQuivers
