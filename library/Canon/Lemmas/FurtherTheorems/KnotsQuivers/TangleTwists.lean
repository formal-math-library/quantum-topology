import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TangleClosures

/-!
# The quiver forms of a rational tangle under twists
-/

open Finset MelvinMorton QuiverSeries QuiverSeries.RibbonSkein

namespace FurtherTheorems.KnotsQuivers

variable {K : Type*} [Field K] {q a : K} (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
  {f : ℕ → ℕ → K}

/-- The crossing with inverse parameters. -/
theorem crossPerm_inv : crossPerm (inv_pow_ne_one hq) (inv_ne_zero hq0) =
    swapPerm hq0 * (crossPerm hq hq0)⁻¹ * (swapPerm hq0)⁻¹ := by
  have h1 : expandPerm (inv_pow_ne_one hq) (inv_ne_zero hq0) = (expandPerm hq hq0)⁻¹ := by
    refine Equiv.ext fun f => rfl
  have h2 : swapPerm (inv_ne_zero hq0) = (swapPerm hq0)⁻¹ := Equiv.ext fun f => rfl
  rw [crossPerm, crossPerm, h1, h2]
  group

/-- The twist commutes with the ratio of twist factors. -/
theorem commute_twistPerm_ratioPerm : Commute (twistPerm hq0 ha) (ratioPerm hq0 ha) :=
  Equiv.ext fun _ => funext fun _ => funext fun _ => mul_left_comm _ _ _

/-- The twist commutes with the double crossing. -/
theorem commute_twistPerm_turnPerm : Commute (twistPerm hq0 ha) (turnPerm hq hq0 ha) :=
  (commute_twistPerm_ratioPerm hq0 ha).mul_right (commute_twistPerm_expandPerm hq hq0 ha).inv_right

/-- The double crossing with inverse parameters. -/
theorem turnPerm_inv_inv : (turnPerm (inv_pow_ne_one hq) (inv_ne_zero hq0) (inv_ne_zero ha))⁻¹ =
    swapPerm hq0 * (twistPerm hq0 ha ^ (-2 : ℤ) * (crossPerm hq hq0 ^ (-2 : ℤ) *
      (turnPerm hq hq0 ha)⁻¹)) * (swapPerm hq0)⁻¹ := by
  have h1 : expandPerm (inv_pow_ne_one hq) (inv_ne_zero hq0) = (expandPerm hq hq0)⁻¹ := by
    refine Equiv.ext fun f => rfl
  have h3 : ratioPerm (inv_ne_zero hq0) (inv_ne_zero ha) = (ratioPerm hq0 ha)⁻¹ := by
    refine Equiv.ext fun f => funext fun k => funext fun l => ?_
    change (twistFactor q⁻¹ a⁻¹ k / twistFactor q⁻¹ a⁻¹ (k + l)) ^ 2 * f k l =
      (twistFactor q a (k + l) / twistFactor q a k) ^ 2 * f k l
    rw [twistFactor_inv, twistFactor_inv, inv_div_inv]
  have hS := ((commute_twistPerm_swapPerm hq0 ha).zpow_left (-2)).eq
  have hE := ((commute_twistPerm_expandPerm hq hq0 ha).zpow_left (-2)).inv_right.eq
  have hG := ((commute_twistPerm_ratioPerm hq0 ha).zpow_left (-2)).eq
  have h := swapPerm_mul_ratioPerm_mul_swapPerm hq0 ha
  rw [turnPerm, turnPerm, crossPerm, h1, h3]
  generalize expandPerm hq hq0 = E at *
  generalize swapPerm hq0 = S at *
  generalize ratioPerm hq0 ha = G at *
  generalize twistPerm hq0 ha ^ (-2 : ℤ) = Z at *
  calc (G⁻¹ * E⁻¹⁻¹)⁻¹ = E⁻¹ * (Z * G * Z⁻¹) := by rw [hG]; group
    _ = Z * (E⁻¹ * (Z * G⁻¹)⁻¹) := by rw [← mul_assoc, ← mul_assoc, ← hE]; group
    _ = S * Z * S⁻¹ * (E⁻¹ * (S * G * S)⁻¹) := by rw [h, ← hS]; group
    _ = _ := by rw [zpow_neg, zpow_ofNat, sq]; group

/-- Coordinates in one of the two quiver forms, by a parity. -/
def IsForm (q a : K) (p : ℤ) (f : ℕ → ℕ → K) : Prop :=
  if Even p then IsPlusForm q a f else IsMinusForm q a f

/-- The form depends only on the parity. -/
theorem IsForm.congr {p p' : ℤ} (h : IsForm q a p f) (hp : Even p ↔ Even p') : IsForm q a p' f := by
  simpa only [IsForm, hp] using h

include ha in
/-- Crossings on the form in the basis of ladders. -/
theorem IsLadderForm.pow (h : IsLadderForm q a f) (m : ℕ) :
    IsForm q a m ((crossPerm hq hq0 ^ m) f) ∧
      (Odd m → HasClosureForm q a ((crossPerm hq hq0 ^ m) f)) := by
  have hk : ∀ k, IsLadderForm q a ((crossPerm hq hq0 ^ (2 * k)) f) := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, pow_succ', pow_succ']
      exact ih.crossPerm_crossPerm hq hq0 ha
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
  · refine ⟨?_, fun h => absurd h (by simp)⟩
    rw [IsForm, if_pos (by simp)]
    exact (hk k).isPlusForm hq hq0 ha
  · rw [IsForm, if_neg (by simp [parity_simps]), pow_succ']
    exact ⟨(hk k).isMinusForm hq hq0 ha, fun _ => (hk k).hasClosureForm hq hq0 ha⟩

include ha in
/-- A double crossing and positive crossings. -/
theorem IsForm.pow {p : ℤ} (h : IsForm q a p f) (m : ℕ) :
    IsForm q a (p + m) ((crossPerm hq hq0 ^ m * (turnPerm hq hq0 ha)⁻¹) f) ∧ (m ≠ 0 → Odd (p + m) →
      HasClosureForm q a ((crossPerm hq hq0 ^ m * (turnPerm hq hq0 ha)⁻¹) f)) := by
  rw [IsForm] at h
  split_ifs at h with hp
  · have h' := (h.turnPerm_inv hq hq0 ha).pow hq hq0 ha m
    exact ⟨h'.1.congr (by simp [parity_simps, hp]), fun _ hm => h'.2 (by
      simpa [parity_simps, hp, ← Int.not_even_iff_odd] using hm)⟩
  · rcases m with _ | m
    · refine ⟨?_, fun h => absurd rfl h⟩
      rw [IsForm, if_neg (by simpa using hp)]
      exact h.turnPerm_inv hq hq0 ha
    · have h' := (h.crossPerm_turnPerm_inv hq hq0 ha).pow hq hq0 ha m
      rw [pow_succ]
      exact ⟨h'.1.congr (by simp [parity_simps, hp]), fun _ hm => h'.2 (by
        simpa [parity_simps, hp, ← Int.not_even_iff_odd] using hm)⟩

include hq hq0 ha

/-- Inverting the parameters exchanges the forms. -/
theorem IsForm.swapOp {p : ℤ} (h : IsForm q⁻¹ a⁻¹ p f) : IsForm q a (p + 1) (swapOp q⁻¹ f) := by
  rw [IsForm] at h
  split_ifs at h with hp
  · rw [IsForm, if_neg (by simpa [parity_simps] using hp)]
    exact h.swapOp hq hq0 ha
  · rw [IsForm, if_pos (by simpa [parity_simps] using hp)]
    exact h.swapOp hq hq0 ha

omit hq in
/-- Even powers of the twist keep the form. -/
theorem IsForm.twist {p : ℤ} (h : IsForm q a p f) (e : ℤ) :
    IsForm q a p ((twistPerm hq0 ha ^ (2 * e)) f) := by
  have h1 : ∀ g : Fin 2 → ℕ, normPair q ((twistPerm hq0 ha ^ (2 * e)) f) (g 0) (g 1) =
      twistFactor q a (∑ i, g i) ^ (2 * e) * normPair q f (g 0) (g 1) := fun g => by
    rw [normPair, normPair, twistPerm_zpow_apply, Fin.sum_univ_two, mul_left_comm]
  rw [IsForm] at h ⊢
  split_ifs at h ⊢ with hp
  · obtain ⟨c, h⟩ := h
    refine ⟨c, ?_⟩
    convert (h.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_twist hq0 univ e)).congr
      (add_zero _) using 2 with g
    rw [plusFamily, h1, plusFamily, mul_div_assoc]
  · obtain ⟨c, h⟩ := h
    refine ⟨c, ?_⟩
    convert (h.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_twist hq0 univ e)).congr
      (add_zero _) using 2 with g
    rw [minusFamily, h1, minusFamily, mul_div_assoc]

omit hq in
/-- The twist keeps the quiver form of the closure. -/
theorem HasClosureForm.twist (h : HasClosureForm q a f) (e : ℤ) :
    HasClosureForm q a ((twistPerm hq0 ha ^ e) f) :=
  h.congr hq0 ha e (closePair_twistPerm_zpow hq0 ha e f)

omit ha in
/-- The twist commutes with the crossing. -/
theorem commute_twistPerm_crossPerm (ha : a ≠ 0) :
    Commute (twistPerm hq0 ha) (crossPerm hq hq0) :=
  (commute_twistPerm_expandPerm hq hq0 ha).mul_right (commute_twistPerm_swapPerm hq0 ha)

/-- Positive crossings with inverse parameters are negative crossings. -/
theorem mirror_mul (m : ℕ) : (swapPerm hq0)⁻¹ *
    (crossPerm (inv_pow_ne_one hq) (inv_ne_zero hq0) ^ m *
      (turnPerm (inv_pow_ne_one hq) (inv_ne_zero hq0) (inv_ne_zero ha))⁻¹) * swapPerm hq0 =
    twistPerm hq0 ha ^ (-2 : ℤ) * (crossPerm hq hq0 ^ (-(m + 2) : ℤ) * (turnPerm hq hq0 ha)⁻¹) := by
  have hM := (commute_twistPerm_crossPerm hq hq0 ha).zpow_left (-2)
  rw [crossPerm_inv hq hq0, turnPerm_inv_inv hq hq0 ha, conj_pow, neg_add, zpow_add,
    zpow_neg (crossPerm hq hq0) m, zpow_natCast, ← inv_pow]
  have := (hM.inv_right.pow_right m).eq
  generalize (crossPerm hq hq0)⁻¹ ^ m = A at *
  generalize twistPerm hq0 ha ^ (-2 : ℤ) = Z at *
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [← mul_assoc Z A, this, mul_assoc]

/-- A double crossing and crossings of any sign but one. -/
theorem IsForm.zpow {p : ℤ} (h : IsForm q a p f) {n : ℤ} (hn : n ≠ -1) :
    IsForm q a (p + n) ((crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹) f) ∧ (n ≠ 0 → Odd (p + n) →
      HasClosureForm q a ((crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹) f)) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = m ∨ n = -(m + 2) := by
    rcases le_or_gt 0 n with h0 | h0
    · exact ⟨n.toNat, Or.inl (by omega)⟩
    · exact ⟨(-n - 2).toNat, Or.inr (by omega)⟩
  · simpa only [zpow_natCast, ne_eq, Nat.cast_eq_zero] using h.pow hq hq0 ha m
  · have hq' := inv_pow_ne_one hq
    have hq0' := inv_ne_zero hq0
    have ha' := inv_ne_zero ha
    have h1 : IsForm q⁻¹ a⁻¹ (p + 1) (swapPerm hq0 f) := by
      have h' := IsForm.swapOp (q := q⁻¹) (a := a⁻¹) (f := f) (p := p) hq' hq0' ha'
        (by rwa [inv_inv, inv_inv])
      rwa [inv_inv] at h'
    set X := crossPerm hq hq0 ^ (-(m + 2) : ℤ) * (turnPerm hq hq0 ha)⁻¹
    have hm := mirror_mul hq hq0 ha m
    have hZ : (twistPerm hq0 ha ^ (2 * 1 : ℤ)) ((twistPerm hq0 ha ^ (-2 : ℤ) * X) f) = X f := by
      rw [← Equiv.Perm.mul_apply, ← mul_assoc, ← zpow_add]
      exact congrArg (· f) (one_mul X)
    refine ⟨?_, fun _ hp => ?_⟩
    · have h2 : IsForm q a (p + 1 + m + 1) (((swapPerm hq0)⁻¹ *
          (crossPerm hq' hq0' ^ m * (turnPerm hq' hq0' ha')⁻¹) * swapPerm hq0) f) :=
        (h1.pow hq' hq0' ha' m).1.swapOp hq hq0 ha
      rw [hm] at h2
      have h3 := h2.twist hq0 ha 1
      rw [hZ] at h3
      exact h3.congr (by simp [parity_simps])
    · have h2 : HasClosureForm q a ((expandPerm hq hq0 * _ * swapPerm hq0) f) :=
        ((h1.pow hq' hq0' ha' (m + 1)).2 (by omega) (by
          obtain ⟨k, hk⟩ := hp
          exact ⟨k + m + 2, by push_cast; omega⟩)).expandPair hq hq0 ha
      have h3 : expandPerm hq hq0 * (crossPerm hq' hq0' ^ (m + 1) * (turnPerm hq' hq0' ha')⁻¹) =
          (swapPerm hq0)⁻¹ * (crossPerm hq' hq0' ^ m * (turnPerm hq' hq0' ha')⁻¹) := by
        have h4 : expandPerm hq hq0 * crossPerm hq' hq0' = (swapPerm hq0)⁻¹ := by
          rw [crossPerm_inv hq hq0, crossPerm]
          group
        rw [pow_succ', mul_assoc (crossPerm hq' hq0'), ← mul_assoc, h4]
      rw [h3, hm] at h2
      have h3 := h2.twist hq0 ha (2 * 1)
      rwa [hZ] at h3

end FurtherTheorems.KnotsQuivers
