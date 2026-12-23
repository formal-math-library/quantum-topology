import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TangleStates

/-!
# The closure of rational tangles in quiver form
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K] {q a : K}

/-- The closure of coordinates indexed by pairs. -/
noncomputable def closePair (q a : K) (f : ℕ → ℕ → K) (j : ℕ) : K :=
  closeCoord q a (fun j i => f i (j - i)) j

/-- The closure of normalised coordinates. -/
theorem closeOp_normPair (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (f : ℕ → ℕ → K) (j : ℕ) :
    closeOp q a (normPair q f) j = closePair q a f j / qPochhammerSelf (q ^ 2) j := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  rw [closeOp, closePair, closeCoord, sum_div]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by have := mem_range.1 hi; omega⟩
  have hT := symTrace_mul_qPochhammerSelf hq hq0 i k ha
  rw [Nat.add_sub_cancel_left, eq_div_of_mul_eq (hne (i + k)) hT, closeWeight, normPair,
    ← div_eq_mul_inv q a, pow_mul q]
  have := hne i; have := hne k; have := hne (i + k)
  field_simp

/-- The closure of a crossing. -/
theorem closePair_expandPair (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (f : ℕ → ℕ → K) (j : ℕ) : closePair q a (expandPair q f) j =
      closePair q a (fun h n => twistFactor q a h ^ 2 * f h n) j := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  refine mul_right_cancel₀ (inv_ne_zero (qPochhammerSelf_ne_zero hp j)) ?_
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← closeOp_normPair hq hq0 ha,
    ← closeOp_normPair hq hq0 ha, ← expandOp_normPair hq hq0, closeOp_expandOp hq hq0 ha]
  congr 1
  funext h n
  exact mul_left_comm _ _ _

/-- Twist factors with inverse parameters. -/
theorem twistFactor_inv (q a : K) (n : ℕ) : twistFactor q⁻¹ a⁻¹ n = (twistFactor q a n)⁻¹ := by
  rw [twistFactor, twistFactor, inv_pow, inv_pow, mul_inv]

/-- The closure of a crossing, with inverse parameters. -/
theorem closePair_expandPair_eq (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (f : ℕ → ℕ → K) (j : ℕ) : closePair q a (expandPair q f) j =
      twistFactor q a j ^ (-2 : ℤ) * closePair q⁻¹ a⁻¹ f j := by
  have ht : ∀ n, twistFactor q a n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  have hs (i k : ℕ) : symTrace q⁻¹ a⁻¹ i k = symTrace q a i k := prod_congr rfl fun l _ => by
    rw [stepTrace, stepTrace, inv_pow, inv_pow, inv_inv, inv_inv, inv_inv, ← neg_sub,
      ← neg_sub (q ^ _), neg_div_neg_eq]
  rw [closePair_expandPair hq hq0 ha, closePair, closePair, closeCoord, closeCoord, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := ht i; have := ht j
  rw [hs, twistFactor_inv, twistFactor_inv, zpow_neg, zpow_ofNat]
  field_simp

/-- The closure of a double crossing with the downward cable. -/
theorem closePair_turnPerm_inv (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (f : ℕ → ℕ → K) (j : ℕ) : closePair q a ((turnPerm hq hq0 ha)⁻¹ f) j =
      twistFactor q a j ^ (2 : ℤ) * closePair q a f j := by
  have ht : ∀ n, twistFactor q a n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  refine (closePair_expandPair hq hq0 ha
    (fun k l => (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * f k l) j).trans ?_
  rw [closePair, closePair, closeCoord, closeCoord, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := ht i; have := ht j
  rw [show i + (j - i) = j by have := mem_range.1 hi; omega, zpow_ofNat]
  field_simp

/-- The closure of a twist. -/
theorem closePair_twistPerm_zpow (hq0 : q ≠ 0) (ha : a ≠ 0) (e : ℤ) (f : ℕ → ℕ → K) (j : ℕ) :
    closePair q a ((twistPerm hq0 ha ^ e) f) j = twistFactor q a j ^ e * closePair q a f j := by
  rw [closePair, closePair, closeCoord, closeCoord, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [twistPerm_zpow_apply, show i + (j - i) = j by have := mem_range.1 hi; omega]
  ring

/-- Coordinates whose closure is in quiver form, up to a power of a twist factor. -/
def HasClosureForm (q a : K) (f : ℕ → ℕ → K) : Prop :=
  ∃ (e : ℤ) (c : ZMod 4), IsPhaseFamily q (a ^ 2) (fun _ : Fin 1 => c) fun g =>
    twistFactor q a (g 0) ^ e * (closePair q a f (g 0) / qPochhammerSelf (q ^ 2) (g 0))

section Forms

variable (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0) {f : ℕ → ℕ → K}

include hq hq0 ha

/-- The closure of a crossing on the form in the basis of ladders is in quiver form. -/
theorem IsLadderForm.hasClosureForm (h : IsLadderForm q a f) :
    HasClosureForm q a (crossPerm hq hq0 f) := by
  obtain ⟨V, c, hV, hf⟩ := h
  refine ⟨0, c, ?_⟩
  convert isPhaseFamily_closeOp hq hq0 ha hV using 2 with g
  rw [← hf, ← normPair_crossPerm hq hq0, closeOp_normPair hq hq0 ha, zpow_zero, one_mul]

omit hq in
/-- The quiver form of a closure does not depend on powers of the twist factor. -/
theorem HasClosureForm.congr {f' : ℕ → ℕ → K} (h : HasClosureForm q a f) (e : ℤ)
    (hf : ∀ j, closePair q a f' j = twistFactor q a j ^ e * closePair q a f j) :
    HasClosureForm q a f' := by
  obtain ⟨e', c, h⟩ := h
  refine ⟨e' - e, c, ?_⟩
  convert h using 2 with g
  have : twistFactor q a (g 0) ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  rw [hf, zpow_sub₀ this]
  have := zpow_ne_zero e this
  field_simp

/-- The closure with inverse parameters. -/
theorem HasClosureForm.expandPair (h : HasClosureForm q⁻¹ a⁻¹ f) :
    HasClosureForm q a (expandPair q f) := by
  obtain ⟨e, c, h⟩ := h
  refine ⟨2 - e, -c, ?_⟩
  have hμ := ((isPhaseMonomial_neg (q := q) (b := a ^ 2) (0 : Fin 1)).fun_inv.mul hq0
    (pow_ne_zero 2 ha) (isPhaseMonomial_sq 0).fun_inv).congr (ψ := 0) (by decide)
  have h' := IsPhaseFamily.inv (q := q) (b := a ^ 2) (φ := fun _ : Fin 1 => -c) hq0
    (by rw [← inv_pow]; exact h.congr (funext fun _ => (neg_neg c).symm))
  convert (h'.monomial_mul hq0 (pow_ne_zero 2 ha) hμ).congr (add_zero _) using 2 with g
  have ht : twistFactor q a (g 0) ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  rw [closePair_expandPair_eq hq hq0 ha, qPochhammerSelf_inv_sq hq0, twistFactor_inv, inv_zpow]
  rw [neg_pow q, show g 0 * (g 0 + 1) = g 0 ^ 2 + g 0 by ring, inv_pow, pow_add,
    zpow_sub₀ ht, zpow_neg]
  have h1 : ((-1 : K) ^ g 0) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have := zpow_ne_zero e ht; have := zpow_ne_zero 2 ht
  field_simp
  rw [h1, mul_one]

omit hq in
/-- The monomial by which the two forms differ when the parameters are inverted. -/
theorem isPhaseMonomial_mirror (i j : Fin 2) (hij : i ≠ j) : IsPhaseMonomial q (a ^ 2) 0
    fun d : Fin 2 → ℕ => ((-q) ^ d i * q ^ d i ^ 2 *
      (q ^ d j * q ^ d j ^ 2 * q ^ (3 * d i * d j)) ^ 2)⁻¹ := by
  have ha2 := pow_ne_zero 2 ha
  have h1 := (isPhaseMonomial_neg (q := q) (b := a ^ 2) i).mul hq0 ha2 (isPhaseMonomial_sq i)
  have h2 := (isPhaseMonomial_neg (q := q) (b := a ^ 2) j).mul hq0 ha2 (isPhaseMonomial_sq j)
  have h3 := (isPhaseMonomial_twoMul (q := q) (b := a ^ 2) i j)
  convert ((h1.mul hq0 ha2 ((h2.mul hq0 ha2 h2).mul hq0 ha2 ((h3.mul hq0 ha2 h3).mul hq0 ha2
    h3))).fun_inv).congr (ψ := 0) (by clear h1 h2 h3; revert i j hij; decide) using 3 with d
  rw [neg_pow q (d j)]
  have h1 : ((-1 : K) ^ d j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-(-q) ^ d i * q ^ d i ^ 2 *
    (q ^ d j * q ^ d j ^ 2 * q ^ (3 * d i * d j)) ^ 2) * h1

/-- Inverting the parameters turns the first form into the second. -/
theorem IsPlusForm.swapOp (h : IsPlusForm q⁻¹ a⁻¹ f) : IsMinusForm q a (swapOp q⁻¹ f) := by
  obtain ⟨c, h⟩ := h
  refine ⟨1 - c, ?_⟩
  have h' := IsPhaseFamily.inv (q := q) (b := a ^ 2) (φ := ![1 - c, - c]) hq0
    (by rw [← inv_pow]; exact h.congr (by simp))
  convert (h'.swap_pair.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_mirror hq0 ha 0 1
    (by decide))).congr (show _ = ![1 - c - 1, 1 - c] by simp) using 2 with g
  simp only [minusFamily, plusFamily, normPair, KnotsQuivers.swapOp, qPochhammerSelf_inv_sq hq0,
    Matrix.cons_val]
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have h1 : ∀ n : ℕ, ((-1 : K) ^ n) ^ 2 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have := hne (g 0); have := hne (g 1); have := hne (g 0 + g 1)
  rw [neg_pow q, pow_add (-1 : K), inv_pow, inv_pow, inv_pow, inv_pow, add_comm (g 1) (g 0),
    show (g 0 + g 1) * (g 0 + g 1 + 1) = g 0 * (g 0 + 1) + g 1 * (g 1 + 1) + 2 * g 0 * g 1 by ring]
  field_simp
  rw [h1, h1]
  ring

/-- Inverting the parameters turns the second form into the first. -/
theorem IsMinusForm.swapOp (h : IsMinusForm q⁻¹ a⁻¹ f) : IsPlusForm q a (swapOp q⁻¹ f) := by
  obtain ⟨c, h⟩ := h
  refine ⟨1 - c, ?_⟩
  have h' := IsPhaseFamily.inv (q := q) (b := a ^ 2) (φ := ![1 - c, - c]) hq0
    (by rw [← inv_pow]; exact h.congr (by simp))
  convert (h'.swap_pair.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_mirror hq0 ha 1 0
    (by decide))).congr (show _ = ![1 - c - 1, 1 - c] by simp) using 2 with g
  simp only [minusFamily, plusFamily, normPair, KnotsQuivers.swapOp, qPochhammerSelf_inv_sq hq0,
    Matrix.cons_val]
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by rw [← pow_mul]; exact hq _ (by omega)
  have hne := qPochhammerSelf_ne_zero hp
  have h1 : ∀ n : ℕ, ((-1 : K) ^ n) ^ 2 = 1 := fun n => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have := hne (g 0); have := hne (g 1); have := hne (g 0 + g 1)
  rw [neg_pow q, pow_add (-1 : K), inv_pow, inv_pow, inv_pow, inv_pow, add_comm (g 1) (g 0),
    show (g 0 + g 1) * (g 0 + g 1 + 1) = g 0 * (g 0 + 1) + g 1 * (g 1 + 1) + 2 * g 0 * g 1 by ring]
  field_simp
  rw [h1, h1]
  ring

end Forms

end FurtherTheorems.KnotsQuivers
