/-
The values of the section of a neck on all translates of the sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SheetRing
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PairTwist

/-!
# Values on the translates of the sheets

The group of the changes of two signs acts on the slice.  The translates of the two sheets cover it,
and the values on the translates nearly agree.

## Main definitions

* `FurtherProofs.PropertyP.sheetValue`: the values on the two sheets.
* `FurtherProofs.PropertyP.turnValue`: the values on a translate.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_dist_sheetValue`: two points of the sheets in one
  orbit.
* `FurtherProofs.PropertyP.IsFramedNeck.dist_turnValue_le`: the values at one point.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The values on the two sheets. -/
def sheetValue (σ : ℤˣ) (E E' : ℝ × ℂ → ℍ[ℝ]) (U V A J : ℍ[ℝ]) : Fin 2 → ℝ × ℂ → ℍ[ℝ] :=
  ![fun x => E x * signWord σ U V J x.2, fun x => E' x * stepWord A 1 J x.2]

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {ε : ℝ} {E E' : ℝ × ℂ → ℍ[ℝ]} {U V A J T : ℍ[ℝ]}
  {x x' : ℝ × ℂ} {g : Fin 2 → ℤˣ} {σ : ℤˣ}

omit [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N] in
theorem IsNeckTwist.eq_one (h : IsNeckTwist pairTwist d d') : d 1 = 1 ∧ d 2 = 1 ∧ d' 1 = 1 :=
  ⟨eq_one_of_pairTwist h.up_one, eq_one_of_pairTwist h.up_I, eq_one_of_pairTwist h.low_one⟩

/-- Translations of the upper sheet. -/
theorem IsSheet.apply_add {p : ℝ × ℂ → N} (hp : IsSheet I d p) (hx : x ∈ sheet) (m n k : ℤ) :
    p (x + latticeVector m n k) = (d 0 ^ m * (d 1 ^ n * d 2 ^ k)) • p x := by
  have h := apply_add_latticeVector (σ := fun i => MulAction.toPermHom _ N (d i)) hp.add_time
    hp.add_one hp.add_I hx m n k
  rwa [← map_zpow, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul] at h

omit [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N] in
theorem sheetCell_subset_coreSheet : sheetCell ⊆ coreSheet :=
  sheetCell_subset.trans (union_subset coreHorizontal_subset coreVertical_subset)

/-- The elements of the group which carry a point of the cell of the upper sheet to the cell of the
lower one. -/
theorem IsFramedNeck.dist_sheetValue_low (hN : IsFramedNeck I e pairTwist d d' up low)
    (h : IsNeckTransport (pairTwist (d' 2)) ε E E' U V A J T) (hx : x ∈ sheetCell)
    (hx' : x' ∈ sheetCell) (hg : g • up x = low x') : ∃ n : ℤ, (n = 0 ∨ n = 1 ∨ n = -1) ∧
      g = d' 2 ^ n ∧ dist (sheetValue σ E E' U V A J 1 x')
        (pairTwist (d' 2) ^ n * sheetValue σ E E' U V A J 0 x * J ^ n) ≤ 14 * ε := by
  obtain ⟨h1, h2, h1'⟩ := hN.toIsNeckTwist.eq_one
  obtain ⟨t, z, hz, m, n, k, m', n', k', e, e'⟩ := hN.exists_mem_ring g x x'
    (coreSheet_subset (sheetCell_subset_coreSheet hx))
    (coreSheet_subset (sheetCell_subset_coreSheet hx')) hg
  have hmm : m' = m := by
    have h3 := (mem_Ioo_of_mem_sheetCell hx).1
    have h4 := (mem_Ioo_of_mem_sheetCell hx').1
    have h5 : x.1 = t + m := by rw [e]; rfl
    have h6 : x'.1 = t + m' := by rw [e']; rfl
    have h7 : |((m' - m : ℤ) : ℝ)| < 1 := by
      rw [show ((m' - m : ℤ) : ℝ) = x'.1 - x.1 by push_cast; linarith]
      exact (abs_sub _ _).trans_lt (by linarith)
    have h8 : |m' - m| < 1 := by exact_mod_cast h7
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h8)
  subst hmm
  have e1 : x = (t + m', z) + latticeVector 0 n k := by
    rw [e]
    simp [latticeVector]
  have e1' : x' = ringMap (t + m', z) + latticeVector 0 n' k' := by
    rw [e']
    simp [latticeVector, ringMap]
  have hw : (t + m', z) ∈ sheet := mem_sheet_of_mem_gluingRing hz _
  have hw' : ringMap (t + m', z) ∈ sheet := mem_sheet_of_mem_gluingRing (ringInversion_mem hz) _
  rw [e1] at hx hg ⊢
  rw [e1'] at hx' hg ⊢
  obtain ⟨hk, h3⟩ := h.dist_up_low (norm_pairTwist _) hx hx'
  refine ⟨k', hk.imp_right .inl, ?_, h3⟩
  rw [hN.isSheet_up.apply_add hw, hN.isSheet_low.apply_add hw', h1, h2, h1'] at hg
  simp only [one_zpow, zpow_zero, one_mul, one_smul] at hg
  refine group_eq_of_smul_eq (fun g x => hN.isTwist.eq_one_of_smul_eq g x) (x := up (t + m', z)) ?_
  rw [hg, hN.up_eq _ _ hz]
  rfl

/-- **The values at the same place of the slice**, up to the group. -/
theorem IsFramedNeck.exists_dist_sheetValue (hN : IsFramedNeck I e pairTwist d d' up low)
    (h : IsNeckTransport (pairTwist (d' 2)) ε E E' U V A J T) {i j : Fin 2} (hx : x ∈ sheetCell)
    (hx' : x' ∈ sheetCell) (hg : g • ![up, low] i x = ![up, low] j x') :
    ∃ n : ℤ, (n = 0 ∨ n = 1 ∨ n = -1) ∧ g = d' 2 ^ n ∧ dist (sheetValue σ E E' U V A J j x')
      (pairTwist (d' 2) ^ n * sheetValue σ E E' U V A J i x * J ^ n) ≤ 14 * ε := by
  obtain ⟨h1, h2, h1'⟩ := hN.toIsNeckTwist.eq_one
  have h0 := h.nonneg
  have hG := fun (g : Fin 2 → ℤˣ) (x : N) => hN.isTwist.eq_one_of_smul_eq g x
  have hs := coreSheet_subset (sheetCell_subset_coreSheet hx)
  have hs' := coreSheet_subset (sheetCell_subset_coreSheet hx')
  fin_cases i <;> fin_cases j
  · obtain ⟨l, m, n, e⟩ := hN.isSheet_up.exists_eq_add g x x' hs hs' hg
    have h3 := h.dist_up_lattice (σ := σ) hx hx' e
    have hl := (sheetCell_cases hx hx' e).1
    refine ⟨0, .inl rfl, group_eq_of_smul_eq hG (x := up x) ?_, ?_⟩
    · refine hg.trans ?_
      show up x' = _
      rw [e, hl, hN.isSheet_up.apply_add hs, h1, h2]
      simp
    · rw [zpow_zero, zpow_zero, one_mul, mul_one]
      exact h3.trans (by linarith)
  · exact hN.dist_sheetValue_low h hx hx' hg
  · obtain ⟨n, hn, hgn, h3⟩ :=
      hN.dist_sheetValue_low h (g := g⁻¹) hx' hx (inv_smul_eq_iff.2 hg.symm)
    refine ⟨-n, ?_, ?_, ?_⟩
    · rcases hn with rfl | rfl | rfl <;> simp
    · rw [zpow_neg, ← hgn, inv_inv]
    · have hp : ∀ k : ℤ, ‖pairTwist (d' 2) ^ k‖ = 1 := fun k => by
        rw [norm_zpow, norm_pairTwist, one_zpow]
      have hJ : ∀ k : ℤ, ‖J ^ k‖ = 1 := fun k => by rw [norm_zpow, h.norm_J, one_zpow]
      rw [dist_comm]
      refine le_of_eq_of_le ?_ h3
      rw [← dist_mul_left_of_norm (hp n), ← dist_mul_right_of_norm (hJ n)]
      have hp0 : pairTwist (d' 2) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_pairTwist])
      have hJ0 : J ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_J])
      simp only [mul_assoc, ← zpow_add₀ hJ0, neg_add_cancel, zpow_zero, mul_one]
      rw [← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul]
      rfl
  · obtain ⟨l, m, n, e⟩ := hN.isSheet_low.exists_eq_add g x x' hs hs' hg
    have h3 := h.dist_low_lattice (norm_pairTwist _) hx hx' e
    have hl := sheetCell_cases hx hx' e
    refine ⟨n, ?_, group_eq_of_smul_eq hG (x := low x) ?_, h3.trans (by linarith)⟩
    · obtain ⟨-, ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩⟩ := hl <;> simp
    · refine hg.trans ?_
      show low x' = _
      rw [e, hl.1, hN.isSheet_low.apply_add hs, h1']
      simp

theorem pairTwist_mul_self {g : Fin 2 → ℤˣ} (hg : g ≠ 1) : pairTwist g * pairTwist g = -1 := by
  have h1 : ¬(g 0 = 1 ∧ g 1 = 1) := fun h => hg (funext fun i => by fin_cases i; exacts [h.1, h.2])
  by_cases h2 : g 0 = 1 <;> by_cases h3 : g 1 = 1
  · exact (h1 ⟨h2, h3⟩).elim
  · simp [pairTwist, h2, h3, unitJ_mul_self]
  · simp [pairTwist, h2, h3, unitI_mul_self]
  · simp only [pairTwist, h2, h3, if_false]
    rw [mul_assoc, ← mul_assoc unitJ, unitJ_mul_unitI, neg_mul, mul_neg, mul_assoc, unitJ_mul_self,
      mul_neg_one, mul_neg, unitI_mul_self, neg_neg]

/-- The value at a translate. -/
def turnValue (m b J : ℍ[ℝ]) (r : Fin 2 × Fin 2) (X : ℍ[ℝ]) : ℍ[ℝ] :=
  m ^ (r.1 : ℕ) * (b ^ (r.2 : ℕ) * X * J ^ (r.2 : ℕ))

theorem dist_turnValue {m b J : ℍ[ℝ]} (hm : ‖m‖ = 1) (hb : ‖b‖ = 1) (hJ : ‖J‖ = 1)
    (r : Fin 2 × Fin 2) (X Y : ℍ[ℝ]) :
    dist (turnValue m b J r X) (turnValue m b J r Y) = dist X Y := by
  rw [turnValue, turnValue, dist_mul_left_of_norm (by rw [norm_pow, hm, one_pow]),
    dist_mul_right_of_norm (by rw [norm_pow, hJ, one_pow]),
    dist_mul_left_of_norm (by rw [norm_pow, hb, one_pow])]

/-- The relation between the numbers of the translations. -/
theorem eq_of_translate_eq {m b : Fin 2 → ℤˣ}
    (hq : pairTwist m * pairTwist b = -(pairTwist b * pairTwist m)) {r r' : Fin 2 × Fin 2} {n : ℤ}
    (hn : n = 0 ∨ n = 1 ∨ n = -1)
    (h : m ^ (r.1 : ℕ) * b ^ (r.2 : ℕ) = m ^ (r'.1 : ℕ) * b ^ (r'.2 : ℕ) * b ^ n) :
    r.1 = r'.1 ∧ (r.2 = r'.2 ∧ n = 0 ∨ r.2 = 1 ∧ r'.2 = 0 ∧ (n = 1 ∨ n = -1) ∨
      r.2 = 0 ∧ r'.2 = 1 ∧ (n = 1 ∨ n = -1)) := by
  obtain ⟨h1, h2, h3⟩ := ne_of_pairTwist_mul hq
  have key : ∀ (m b : Fin 2 → ℤˣ) (i j i' j' : Fin 2), m ≠ 1 → b ≠ 1 → m ≠ b →
      (m ^ (i : ℕ) * b ^ (j : ℕ) = m ^ (i' : ℕ) * b ^ (j' : ℕ) → i = i' ∧ j = j') ∧
      (m ^ (i : ℕ) * b ^ (j : ℕ) = m ^ (i' : ℕ) * b ^ (j' : ℕ) * b →
        i = i' ∧ (j = 1 ∧ j' = 0 ∨ j = 0 ∧ j' = 1)) := by
    decide
  obtain ⟨h4, h5⟩ := key m b r.1 r.2 r'.1 r'.2 h1 h2 h3
  have hb : b⁻¹ = b := funext fun i => Int.units_inv_eq_self (b i)
  rcases hn with rfl | rfl | rfl
  · rw [zpow_zero, mul_one] at h
    exact ⟨(h4 h).1, .inl ⟨(h4 h).2, rfl⟩⟩
  · rw [zpow_one] at h
    exact ⟨(h5 h).1, .inr ((h5 h).2.imp (fun h => ⟨h.1, h.2, .inl rfl⟩)
      fun h => ⟨h.1, h.2, .inl rfl⟩)⟩
  · rw [zpow_neg_one, hb] at h
    exact ⟨(h5 h).1, .inr ((h5 h).2.imp (fun h => ⟨h.1, h.2, .inr rfl⟩)
      fun h => ⟨h.1, h.2, .inr rfl⟩)⟩

theorem IsNeckTransport.norm_sheetValue_le {p : ℍ[ℝ]} (h : IsNeckTransport p ε E E' U V A J T)
    (i : Fin 2) (hx : x ∈ sheetCell) : ‖sheetValue σ E E' U V A J i x‖ ≤ 4 := by
  have hx' := sheetCell_subset hx
  fin_cases i
  · exact (norm_mul_le _ _).trans (by
      rw [h.norm_up hx', one_mul]
      exact norm_signWord_le h.norm_U h.norm_V h.norm_J)
  · exact (norm_mul_le _ _).trans (by
      rw [h.norm_low hx', one_mul]
      exact (norm_stepWord_le h.norm_A norm_one h.norm_J).trans (by norm_num))

/-- **The values at one point** of the translates of the pieces. -/
theorem IsFramedNeck.dist_turnValue_le (hN : IsFramedNeck I e pairTwist d d' up low)
    (h : IsNeckTransport (pairTwist (d' 2)) ε E E' U V A J T) {r r' : Fin 2 × Fin 2} {i j : Fin 2}
    (hx : x ∈ sheetCell) (hx' : x' ∈ sheetCell)
    (hy : (d 0 ^ (r.1 : ℕ) * d' 2 ^ (r.2 : ℕ)) • ![up, low] i x =
      (d 0 ^ (r'.1 : ℕ) * d' 2 ^ (r'.2 : ℕ)) • ![up, low] j x') :
    dist (turnValue (pairTwist (d 0)) (pairTwist (d' 2)) J r (sheetValue σ E E' U V A J i x))
      (turnValue (pairTwist (d 0)) (pairTwist (d' 2)) J r' (sheetValue σ E E' U V A J j x')) ≤
        18 * ε := by
  have hd := hN.time_eq fun g x => hN.isTwist.eq_one_of_smul_eq g x
  have hq := hN.anticommute
  rw [← hd] at hq
  obtain ⟨n, hn, hg, h1⟩ := hN.exists_dist_sheetValue h hx hx'
    (g := (d 0 ^ (r'.1 : ℕ) * d' 2 ^ (r'.2 : ℕ))⁻¹ * (d 0 ^ (r.1 : ℕ) * d' 2 ^ (r.2 : ℕ)))
    (by rw [mul_smul, hy, inv_smul_smul])
  obtain ⟨h2, h3⟩ := eq_of_translate_eq hq hn (inv_mul_eq_iff_eq_mul.1 hg)
  have h0 := h.nonneg
  have hX := h.norm_sheetValue_le (σ := σ) i hx
  have hb := pairTwist_mul_self (ne_of_pairTwist_mul hq).2.1
  have hJ := h.norm_J
  have hJ0 : J ≠ 0 := norm_ne_zero_iff.1 (by simp [hJ])
  have hbn := norm_pairTwist (d' 2)
  have hb0 : pairTwist (d' 2) ≠ 0 := norm_ne_zero_iff.1 (by simp [hbn])
  obtain ⟨r1, r2⟩ := r
  obtain ⟨r1', r2'⟩ := r'
  dsimp only at h2 h3
  subst h2
  generalize sheetValue σ E E' U V A J i x = X at hX h1 ⊢
  generalize sheetValue σ E E' U V A J j x' = Y at h1 ⊢
  generalize pairTwist (d' 2) = b at hb hbn hb0 h1 ⊢
  -- the square of the turn is nearly the identity
  have h4 : dist (b * (b * X * J) * J) X ≤ 4 * ε := by
    rw [dist_eq_norm, show b * (b * X * J) * J - X = -(X * (J * J + 1)) by
      have : b * (b * X * J) * J = (b * b) * (X * (J * J)) := by noncomm_ring
      rw [this, hb]
      noncomm_ring, norm_neg, norm_mul]
    exact mul_le_mul hX h.J_J (norm_nonneg _) zero_le_four
  have h5 : ∀ {Z W : ℍ[ℝ]}, dist (b * Z * J) (b * W * J) = dist Z W := fun {Z W} => by
    rw [dist_mul_right_of_norm hJ, dist_mul_left_of_norm hbn]
  have key : ∀ (k k' : ℕ), dist (b ^ k * X * J ^ k) (b ^ k' * Y * J ^ k') ≤ 18 * ε →
      dist (pairTwist (d 0) ^ (r1 : ℕ) * (b ^ k * X * J ^ k))
        (pairTwist (d 0) ^ (r1 : ℕ) * (b ^ k' * Y * J ^ k')) ≤ 18 * ε := fun k k' h => by
    rwa [dist_mul_left_of_norm (by rw [norm_pow, norm_pairTwist, one_pow])]
  refine key _ _ ?_
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩
  · rw [dist_mul_right_of_norm (by rw [norm_pow, hJ, one_pow]),
      dist_mul_left_of_norm (by rw [norm_pow, hbn, one_pow])]
    rw [zpow_zero, zpow_zero, one_mul, mul_one, dist_comm] at h1
    linarith
  · have h6 : dist (b * X * J) Y ≤ 18 * ε := by
      rcases hn with rfl | rfl
      · rw [zpow_one, zpow_one, dist_comm] at h1
        linarith
      · rw [zpow_neg_one, zpow_neg_one, ← h5] at h1
        have h7 : b * (b⁻¹ * X * J⁻¹) * J = X := by
          simp only [mul_assoc, mul_inv_cancel_left₀ hb0, inv_mul_cancel₀ hJ0, mul_one]
        rw [h7] at h1
        rw [← h5]
        have h8 := dist_triangle_right (b * (b * X * J) * J) (b * Y * J) X
        linarith
    simpa using h6
  · have h6 : dist X (b * Y * J) ≤ 18 * ε := by
      rcases hn with rfl | rfl
      · rw [zpow_one, zpow_one, ← h5] at h1
        have h8 := dist_triangle_left X (b * Y * J) (b * (b * X * J) * J)
        rw [dist_comm] at h1
        linarith
      · rw [zpow_neg_one, zpow_neg_one, ← h5] at h1
        have h7 : b * (b⁻¹ * X * J⁻¹) * J = X := by
          simp only [mul_assoc, mul_inv_cancel_left₀ hb0, inv_mul_cancel₀ hJ0, mul_one]
        rw [h7, dist_comm] at h1
        linarith
    simpa using h6

end FurtherProofs.PropertyP
