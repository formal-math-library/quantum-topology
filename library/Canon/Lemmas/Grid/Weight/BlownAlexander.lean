/-
The Alexander polynomial of a blown grid of framing zero.
-/
import Canon.Lemmas.Grid.AlexanderRankDet
import Canon.Lemmas.Grid.Weight.BlownMatrices
import Canon.Lemmas.Grid.Weight.BlownRanks
import Canon.Lemmas.Grid.Weight.Closing

/-!
# The Alexander polynomial of a blown grid

In the powers `u ^ rankBefore` of a blown grid the lines at the starts of the blocks carry the
matrix of the companion at `v = u ^ n`, one of them after a combination.  Every other line is an
interpolation of these plus a defect inside two blocks, and the defects form a chain that closes
exactly when the blown framing is zero.  So the Alexander polynomial of the blown grid is that
of the companion at `T ^ n`.

## Main results

* `Grid.IsBlownPair.det_rankBefore`.
* `Grid.IsBlownPair.isAlexanderPolynomial_one`.
* `Grid.isAlexanderPolynomial_one_of_blown`: the same from the marks of the two grids.
-/

open scoped Manifold LaurentPolynomial
open Finset Matrix

namespace Grid

section Defect

variable {K : Type*} [Field K] {u : K} {m : ℕ}

/-- The share of the top of a block at the height `j + 1`. -/
private def ratio (u : K) (m j : ℕ) : K :=
  (u ^ (j + 1) - 1) / (u ^ (m + 1) - 1)

/-- What the powers at the height `j + 1` of a block add to those at its bottom and top. -/
private def defect (u : K) (m : ℕ) (R : ℕ → ℤ) (j : ℕ) : K :=
  u ^ R (j + 1) - (1 - ratio u m j) * u ^ R 0 - ratio u m j * u ^ R (m + 1)

/-- The defect of a single step that stops at the height `p`. -/
private def bump (u : K) (m p j : ℕ) : K :=
  u ^ min p (j + 1) - 1 - ratio u m j * (u ^ p - 1)

private theorem ratio_mul (hv : u ^ (m + 1) ≠ 1) (j : ℕ) :
    ratio u m j * (u ^ (m + 1) - 1) = u ^ (j + 1) - 1 :=
  div_mul_cancel₀ _ (sub_ne_zero.2 hv)

private theorem defect_eq (hu : u ≠ 0) {R : ℕ → ℤ} {j : ℕ} (R₀ : ℤ) {x y z : ℕ}
    (hx : R (j + 1) = R₀ + x) (hy : R 0 = R₀ + y) (hz : R (m + 1) = R₀ + z) :
    defect u m R j = u ^ R₀ * (u ^ x - (1 - ratio u m j) * u ^ y - ratio u m j * u ^ z) := by
  simp only [defect, hx, hy, hz, zpow_add₀ hu, zpow_natCast]
  ring

/-- A line of slope zero or one has no defect. -/
private theorem defect_eq_zero (hu : u ≠ 0) (hv : u ^ (m + 1) ≠ 1) {R : ℕ → ℤ} (R₀ t : ℤ)
    (ht : t = 0 ∨ t = 1) (hR : ∀ k ≤ m + 1, R k = R₀ + t * k) {j : ℕ} (hj : j ≤ m) :
    defect u m R j = 0 := by
  rcases ht with rfl | rfl
  · rw [defect_eq hu R₀ (x := 0) (y := 0) (z := 0) (by simp [hR (j + 1) (by omega)])
      (by simp [hR 0 (Nat.zero_le _)]) (by simp [hR (m + 1) le_rfl])]
    ring
  · rw [defect_eq hu R₀ (x := j + 1) (y := 0) (z := m + 1) (by simp [hR (j + 1) (by omega)])
      (by simp [hR 0 (Nat.zero_le _)]) (by simp [hR (m + 1) le_rfl])]
    linear_combination (-(u ^ R₀)) * ratio_mul hv j

/-- A slope one that stops at the height `a`. -/
private theorem defect_step_up (hu : u ≠ 0) {R : ℕ → ℤ} (R₀ : ℤ) {a : ℕ} (ha : a ≤ m + 1)
    (hR : ∀ k ≤ m + 1, R k = R₀ + (min k a : ℕ)) {j : ℕ} (hj : j ≤ m) :
    defect u m R j = u ^ R₀ * bump u m a j := by
  rw [defect_eq hu R₀ (hR (j + 1) (by omega)) (hR 0 (Nat.zero_le _)) (hR (m + 1) le_rfl),
    Nat.zero_min, min_eq_right ha, bump, min_comm a]
  ring

/-- A slope one that starts at the height `a`. -/
private theorem defect_step_down (hu : u ≠ 0) (hv : u ^ (m + 1) ≠ 1) {R : ℕ → ℤ} (R₀ : ℤ)
    {a : ℕ} (ha : a ≤ m + 1) (hR : ∀ k ≤ m + 1, R k = R₀ + k - (min k a : ℕ)) {j : ℕ}
    (hj : j ≤ m) : defect u m R j = -(u ^ (R₀ - a) * bump u m a j) := by
  rw [defect_eq hu (R₀ - a) (x := max (j + 1) a) (y := a) (z := m + 1)
    (by rw [hR (j + 1) (by omega)]; omega) (by simp [hR 0 (Nat.zero_le _)])
    (by rw [hR (m + 1) le_rfl]; omega), bump, min_comm a]
  have h := ratio_mul hv j
  rcases le_total (j + 1) a with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    linear_combination (-(u ^ (R₀ - (a : ℤ)))) * h
  · rw [max_eq_left hle, min_eq_right hle]
    linear_combination (-(u ^ (R₀ - (a : ℤ)))) * h

/-- A slope one that pauses from the height one to the height `a + 1`. -/
private theorem defect_step_back (hu : u ≠ 0) (hv : u ^ (m + 1) ≠ 1) {R : ℕ → ℤ} (R₀ : ℤ)
    {a : ℕ} (ha : a ≤ m) (hR : ∀ k ≤ m + 1, R k = R₀ + k + a - (min a (k - 1) : ℕ)) {j : ℕ}
    (hj : j ≤ m) : defect u m R j = u ^ R₀ * (u ^ a * bump u m 1 j - bump u m (a + 1) j) := by
  rw [defect_eq hu R₀ (x := max a j + 1) (y := a) (z := m + 1)
    (by rw [hR (j + 1) (by omega)]; omega) (by simp [hR 0 (Nat.zero_le _)])
    (by rw [hR (m + 1) le_rfl]; omega), bump, bump, min_eq_left (by omega : 1 ≤ j + 1)]
  have h := ratio_mul hv j
  rcases le_total a j with hle | hle
  · rw [max_eq_right hle, min_eq_left (by omega : a + 1 ≤ j + 1)]
    linear_combination (-(u ^ R₀)) * h
  · rw [max_eq_left hle, min_eq_right (by omega : j + 1 ≤ a + 1)]
    linear_combination (-(u ^ R₀)) * h

/-- The steps of the corner in terms of the other steps. -/
private theorem sum_shift_bump (hv : u ^ (m + 1) ≠ 1) (a j : Fin m) :
    ∑ p : Fin m, ((if (p : ℕ) = 0 then u ^ ((a : ℕ) + 1) else 0) -
        if (p : ℕ) = (a : ℕ) + 1 then 1 else 0) * bump u m ((p : ℕ) + 1) j =
      u ^ ((a : ℕ) + 1) * bump u m 1 j - bump u m ((a : ℕ) + 2) j := by
  simp only [sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single ⟨0, a.pos⟩ (fun p _ hp => if_neg fun e => hp (Fin.ext e))
      (fun hh => absurd (mem_univ _) hh), if_pos rfl]
  · by_cases ha : (a : ℕ) + 1 < m
    · rw [sum_eq_single ⟨(a : ℕ) + 1, ha⟩ (fun p _ hp => if_neg fun e => hp (Fin.ext e))
        (fun hh => absurd (mem_univ _) hh), if_pos rfl]
    · rw [sum_eq_zero fun p _ => if_neg (by omega), show (a : ℕ) + 2 = m + 1 by omega, bump,
        min_eq_right (by omega : (j : ℕ) + 1 ≤ m + 1), ratio_mul hv]
      ring

/-- A combination of two powers a block apart. -/
private theorem ratio_combine (hu : u ≠ 0) (hv : u ^ (m + 1) ≠ 1) (e : ℤ) (a : ℕ) :
    (1 - ratio u m a) * u ^ e + ratio u m a * u ^ (e + ((m + 1 : ℕ) : ℤ)) =
      u ^ (e + ((a + 1 : ℕ) : ℤ)) := by
  simp only [zpow_add₀ hu, zpow_natCast]
  linear_combination (u ^ e) * ratio_mul hv a

/-- A combination of two powers a block apart, downwards. -/
private theorem ratio_combine_inv (hu : u ≠ 0) (hv : u ^ (m + 1) ≠ 1) (e : ℤ) (a : ℕ) :
    (1 - ratio u⁻¹ m a) * u ^ e + ratio u⁻¹ m a * u ^ (e - ((m + 1 : ℕ) : ℤ)) =
      u ^ (e - ((a + 1 : ℕ) : ℤ)) := by
  have hv' : u⁻¹ ^ (m + 1) ≠ 1 := by rwa [inv_pow, Ne, inv_eq_one]
  have h := ratio_combine (inv_ne_zero hu) hv' (-e) a
  simpa only [_root_.inv_zpow', neg_add, neg_neg, ← sub_eq_add_neg] using h

/-- A determinant after reordering lines and columns. -/
private theorem exists_det_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : Matrix κ κ K) {f g : ι → κ} (hf : Function.Bijective f)
    (hg : Function.Bijective g) : ∃ s : ℤˣ, P.det = ((s : ℤ) : K) * (P.submatrix f g).det := by
  set ef := Equiv.ofBijective f hf
  set eg := Equiv.ofBijective g hg
  refine ⟨Equiv.Perm.sign (ef.symm.trans eg), ?_⟩
  rw [show P.submatrix f g = (P.submatrix id (ef.symm.trans eg)).submatrix ef ef by
      ext a b; simp [ef, eg], det_submatrix_equiv_self, det_permute', ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- Combinations of the first columns, then of the first lines, leave a triangular matrix. -/
private theorem det_eq_mul_of_combinations {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (Q : Matrix (ι ⊕ κ) (ι ⊕ κ) K) (C : Matrix ι κ K) (Λ : Matrix κ ι K)
    (hD : Λ * (Q.toBlocks₁₂ - Q.toBlocks₁₁ * C) = 0) (hQ : Λ * Q.toBlocks₁₁ = Q.toBlocks₂₁) :
    Q.det = Q.toBlocks₁₁.det * (Q.toBlocks₂₂ - Q.toBlocks₂₁ * C).det := by
  have e1 : Q * fromBlocks 1 (-C) 0 1 = fromBlocks Q.toBlocks₁₁
      (Q.toBlocks₁₂ - Q.toBlocks₁₁ * C) Q.toBlocks₂₁ (Q.toBlocks₂₂ - Q.toBlocks₂₁ * C) := by
    conv_lhs => rw [← fromBlocks_toBlocks Q]
    rw [fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  have e2 : fromBlocks 1 0 (-Λ) 1 * fromBlocks Q.toBlocks₁₁
      (Q.toBlocks₁₂ - Q.toBlocks₁₁ * C) Q.toBlocks₂₁ (Q.toBlocks₂₂ - Q.toBlocks₂₁ * C) =
      fromBlocks Q.toBlocks₁₁ (Q.toBlocks₁₂ - Q.toBlocks₁₁ * C) 0
        (Q.toBlocks₂₂ - Q.toBlocks₂₁ * C) := by
    rw [fromBlocks_multiply]
    simp [hD, hQ, Matrix.neg_mul]
  have d1 := congrArg Matrix.det e1
  have d2 := congrArg Matrix.det e2
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_one] at d1
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, one_mul,
    det_fromBlocks_zero₂₁] at d2
  rw [d1, d2]

end Defect

namespace IsBlownPair

variable {m L : ℕ} {cp rp : Equiv.Perm (Fin (L + 1))} {G : Diagram ((m + 1) * L + 1)}
  {J : Diagram (L + 1)}

/-- The rows met before a line, from those met before the first. -/
private theorem rowsBelow_eq_add_sum {N : ℕ} (H : Diagram N) {c : ℕ} (hc : c ≤ N) (y : ℕ) :
    H.rowsBelow c y = H.rowsBelow 0 y + ∑ a : Fin N, if (a : ℕ) < c then
      (if (H.O a : ℕ) < y then (1 : ℤ) else 0) - (if (H.X a : ℕ) < y then 1 else 0) else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h := H.rowsBelow_succ ⟨c, hc⟩ y
    simp only at h
    rw [h, ih (by omega)]
    have hs : ∀ f : Fin N → ℤ, (∑ a : Fin N, if (a : ℕ) < c + 1 then f a else 0) =
        (∑ a : Fin N, if (a : ℕ) < c then f a else 0) + f ⟨c, hc⟩ := fun f => by
      rw [← sum_ite_eq' univ (⟨c, hc⟩ : Fin N) f |>.trans (if_pos (mem_univ _)),
        ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a = ⟨c, hc⟩
      · subst ha
        simp
      · have : (a : ℕ) ≠ c := fun e => ha (Fin.ext e)
        simp only [ha, if_false, add_zero]
        exact if_congr (by omega) rfl rfl
    rw [hs]
    ring

/-- **The blown framing from the rows met.** -/
theorem blownFraming_eq_sum (h : IsBlownPair cp rp G J) :
    blownFraming cp rp =
      ∑ i, (J.rowsBelow (cp i) (rp (i - 1)) - J.rowsBelow (cp i) (rp i)) := by
  have hdef : blownFraming cp rp = ∑ i,
      ((∑ i', ((if cp i < cp i' ∧ rp i < rp i' then (1 : ℤ) else 0) -
          if cp i < cp i' ∧ rp i < rp (i' - 1) then 1 else 0)) -
        ∑ i', ((if cp i < cp i' ∧ rp (i - 1) < rp i' then (1 : ℤ) else 0) -
          if cp i < cp i' ∧ rp (i - 1) < rp (i' - 1) then 1 else 0)) := rfl
  have hF : ∀ i y : Fin (L + 1), (∑ i', ((if cp i < cp i' ∧ y < rp i' then (1 : ℤ) else 0) -
      if cp i < cp i' ∧ y < rp (i' - 1) then 1 else 0)) =
      J.rowsBelow 0 (y + 1) - J.rowsBelow (cp i + 1) (y + 1) := by
    intro i y
    have h1 := rowsBelow_eq_add_sum J (c := (cp i : ℕ) + 1) (by omega) (y + 1)
    have h2 := rowsBelow_eq_add_sum J (c := L + 1) le_rfl (y + 1)
    rw [show J.rowsBelow (L + 1) ((y : ℕ) + 1) = J.rowsBelow 0 ((y : ℕ) + 1) by
      unfold Diagram.rowsBelow; rw [J.rowsBefore_grid], left_eq_add] at h2
    rw [h1, sub_add_cancel_left, ← zero_sub, ← h2, ← sum_sub_distrib]
    conv_rhs => rw [← Equiv.sum_comp cp]
    refine sum_congr rfl fun a _ => ?_
    simp only [h.J_O, h.J_X, Fin.lt_def]
    have := (cp a).isLt
    split_ifs <;> omega
  rw [hdef]
  simp only [hF]
  have h0 : ∑ i, J.rowsBelow 0 ((rp (i - 1) : ℕ) + 1) = ∑ i, J.rowsBelow 0 ((rp i : ℕ) + 1) :=
    Equiv.sum_comp (Equiv.subRight 1) fun i => J.rowsBelow 0 ((rp i : ℕ) + 1)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [show (0 : ℤ) = ∑ i, (J.rowsBelow 0 ((rp i : ℕ) + 1) -
    J.rowsBelow 0 ((rp (i - 1) : ℕ) + 1)) by rw [sum_sub_distrib, h0, sub_self]]
  refine sum_congr rfl fun i _ => ?_
  have hX : rp i ∈ J.rowsBefore (cp i) := by rw [← h.J_X i]; exact J.X_mem_rowsBefore _
  have hO : rp (i - 1) ∉ J.rowsBefore (cp i) := by rw [← h.J_O i]; exact J.O_notMem_rowsBefore _
  have hne : (rp (i - 1) : ℕ) ≠ rp i := fun e => hO (by rwa [Fin.ext e])
  have e1 := J.rowsBelow_succ (cp i) ((rp i : ℕ) + 1)
  have e2 := J.rowsBelow_succ (cp i) ((rp (i - 1) : ℕ) + 1)
  have e3 := J.rowsBelow_succ_height (cp i) (rp i)
  have e4 := J.rowsBelow_succ_height (cp i) (rp (i - 1))
  rw [if_pos hX] at e3
  rw [if_neg hO] at e4
  rw [h.J_O, h.J_X] at e1 e2
  rw [e1, e2, e3, e4]
  split_ifs <;> omega

/-- The lines at the starts of the blocks and the others list every line. -/
private theorem bijective_lines {l : ℕ} (cp rp : Equiv.Perm (Fin (l + 1 + 1))) :
    Function.Bijective (Sum.elim (fun i => colAt cp (0 : Fin (m + 1)) i)
        fun x : Fin (l + 1) × Fin m => colAt cp x.2.succ x.1.succ) ∧
      Function.Bijective (Sum.elim (fun i => rowAt rp (0 : Fin (m + 1)) i)
        fun x : Fin (l + 1) × Fin m => rowAt rp x.2.succ x.1.castSucc) := by
  have hcard : Fintype.card (Fin (l + 1 + 1) ⊕ (Fin (l + 1) × Fin m)) =
      Fintype.card (Fin ((m + 1) * (l + 1) + 1)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  constructor <;> refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, hcard⟩
  · rintro (i | ⟨i, a⟩) (i' | ⟨i', a'⟩) e <;>
      obtain ⟨e1, e2⟩ := (blowPos_eq_iff cp 0 _ _ _ _).1 e
    · rw [e1]
    · exact absurd (e2.resolve_left (by rw [e1]; exact Fin.succ_ne_zero _))
        (Fin.succ_ne_zero _).symm
    · exact absurd (e2.resolve_left (Fin.succ_ne_zero _)) (Fin.succ_ne_zero _)
    · cases Fin.succ_inj.1 e1
      cases Fin.succ_inj.1 (e2.resolve_left (Fin.succ_ne_zero _))
      rfl
  · rintro (i | ⟨i, a⟩) (i' | ⟨i', a'⟩) e <;>
      obtain ⟨e1, e2⟩ := (rowAt_eq_iff rp _ _ _ _).1 e
    · rw [e1]
    · exact absurd (e2.resolve_left (by rw [e1]; exact Fin.castSucc_ne_last _))
        (Fin.succ_ne_zero _).symm
    · exact absurd (e2.resolve_left (Fin.castSucc_ne_last _)) (Fin.succ_ne_zero _)
    · cases Fin.castSucc_inj.1 e1
      cases Fin.succ_inj.1 (e2.resolve_left (Fin.castSucc_ne_last _))
      rfl

variable (h : IsBlownPair cp rp G J)
include h

/-- The first line of the blocks after a companion line. -/
private theorem start (i' : Fin (L + 1)) (hi' : i' ≠ 0) {i : Fin (L + 1)} (hi : i ≠ Fin.last L)
    {j : ℕ} (hj : j ≤ m + 1) : G.rowsBelow (colAt cp (0 : Fin (m + 1)) i') (height (m + 1) rp i j) =
      1 + ((m : ℤ) + 1) * (J.rowsBelow (cp i') (rp i) - 1) + met J (cp i') (rp i) * j := by
  by_cases hl : i' = Fin.last L
  · subst hl
    rw [h.val_colAt_last, Fin.val_zero, h.rowsBelow_first hi hj, h.cp_last, Fin.val_zero]
    push_cast
    ring
  · rw [h.val_colAt _ hi' hl, Fin.val_zero, add_zero,
      h.rowsBelow_start hi hj (h.two_le_cp hi' hl) (cp i').isLt.le]
    push_cast
    ring

/-- The companion lines beside a companion column. -/
private theorem exists_next (c : Fin (L + 1)) (hc : 1 ≤ (cp c : ℕ)) :
    ∃ c' : Fin (L + 1), c' ≠ 0 ∧
      J.rowsBefore (cp c') = J.rowsBefore ((cp c : ℕ) + 1) := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (cp c).isLt) with hlt | heq
  · refine ⟨cp.symm ⟨(cp c : ℕ) + 1, by omega⟩, fun e => ?_, by simp⟩
    have := congrArg (fun x => (cp x : ℕ)) e
    simp only [Equiv.apply_symm_apply, h.cp_zero] at this
    omega
  · refine ⟨Fin.last L, h.last_ne_zero, ?_⟩
    rw [h.cp_last, Fin.val_zero, heq, J.rowsBefore_grid]

/-- The companion's rows at its first two lines. -/
private theorem companion_first {i : Fin (L + 1)} (hi : i ≠ Fin.last L) :
    J.rowsBelow 1 (rp i) = J.rowsBelow 0 (rp i) +
        (if rp (Fin.last L - 1) < rp i then 1 else 0) - 1 ∧
      J.rowsBelow 2 (rp i) = J.rowsBelow 1 (rp i) + 1 - if rp 0 < rp i then 1 else 0 := by
  have h1 : (if rp (Fin.last L) < rp i then (1 : ℤ) else 0) = 1 := if_pos
    (Fin.lt_def.2 (by rw [h.rp_last, Fin.val_zero]; exact h.one_le_rp hi))
  obtain ⟨e1, -⟩ := h.companion_succ (q := 0) (c := Fin.last L) (by simp [h.cp_last]) i
  obtain ⟨e2, -⟩ := h.companion_succ (q := 1) (c := 0) h.cp_zero i
  rw [zero_add, h1] at e1
  rw [show (0 : Fin (L + 1)) - 1 = Fin.last L by ext; simp, h1] at e2
  exact ⟨e1, e2⟩

/-- The lines of the last column's block, near the corner. -/
private theorem cornerLine {i : Fin (L + 1)} (hi : i ≠ Fin.last L) (a : Fin m) {k : ℕ}
    (hk : k ≤ m + 1) : G.rowsBelow ((a : ℕ) + 1) (height (m + 1) rp i k) =
      1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp i) - 1) + met J 0 (rp i) * k +
        ((a : ℕ) + 1 : ℕ) * ((if rp (Fin.last L - 1) < rp i then 1 else 0) -
          if rp 0 < rp i then 1 else 0) +
        (if Fin.last L - 1 = i then ((min k ((a : ℕ) + 1) : ℕ) : ℤ) else 0) -
        (if 0 = i then ((min ((a : ℕ) + 1) (k - 1) : ℕ) : ℤ) else 0) := by
  rw [h.rowsBelow_corner hi hk (by omega), h.rowsBelow_first hi hk,
    show min ((a : ℕ) + 1) (m + 1 - 1) = (a : ℕ) + 1 by omega,
    if_neg (show ¬ (a : ℕ) + 1 = m + 1 by omega)]
  push_cast
  ring

/-- The defects near the corner. -/
private theorem defect_cornerLine {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    (hv : u ^ (m + 1) ≠ 1) {i : Fin (L + 1)} (hi : i ≠ Fin.last L) (a j : Fin m) :
    defect u m (fun k => G.rowsBelow ((a : ℕ) + 1) (height (m + 1) rp i k)) j =
      (if i = Fin.last L - 1 then
        u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp i) - 1)) * bump u m ((a : ℕ) + 1) j else 0) +
      if i = 0 then u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp 0) - 1)) *
        (u ^ ((a : ℕ) + 1) * bump u m 1 j - bump u m ((a : ℕ) + 2) j) else 0 := by
  have hc := h.corner
  have hne : Fin.last L - 1 ≠ 0 := fun e => (e ▸ hc).ne rfl
  by_cases hi0 : i = 0
  · subst hi0
    have hm : met J 0 (rp 0) = 1 := by
      have hX : J.X.symm (rp 0) = cp 0 := by rw [Equiv.symm_apply_eq, h.J_X]
      have hO : J.O.symm (rp 0) = cp 1 := by rw [Equiv.symm_apply_eq, h.J_O, sub_self]
      have h1 : (1 : Fin (L + 1)) ≠ 0 ∧ (1 : Fin (L + 1)) ≠ Fin.last L := by
        have := h.two_le_L
        constructor <;> intro e <;> have := congrArg Fin.val e <;>
          simp [Nat.mod_eq_of_lt (show 1 < L + 1 by omega)] at this
        omega
      have := h.two_le_cp h1.1 h1.2
      rw [met, if_pos]
      rw [J.mem_rowsBefore, hX, hO, h.cp_zero]
      omega
    rw [if_neg hne.symm, if_pos rfl, zero_add]
    refine defect_step_back hu hv _ (by omega : (a : ℕ) + 1 ≤ m) (fun k hk => ?_) (by omega)
    rw [h.cornerLine hi a hk, hm, if_pos hc, if_neg (lt_irrefl _), if_neg hne, if_pos rfl]
    push_cast
    ring
  · rw [if_neg hi0, add_zero]
    by_cases him : i = Fin.last L - 1
    · subst him
      have hm : met J 0 (rp (Fin.last L - 1)) = 0 := by
        rw [met, if_neg]
        have e := J.O_notMem_rowsBefore (cp (Fin.last L))
        rw [h.J_O] at e
        simpa [h.cp_last] using e
      rw [if_pos rfl]
      refine defect_step_up hu _ (by omega) (fun k hk => ?_) (by omega)
      rw [h.cornerLine hi a hk, hm, if_neg (lt_irrefl _), if_neg hc.asymm, if_pos rfl,
        if_neg (Ne.symm hi0)]
      ring
    · rw [if_neg him]
      refine defect_eq_zero hu hv
        (1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp i) - 1) + ((a : ℕ) + 1 : ℕ) *
          ((if rp (Fin.last L - 1) < rp i then 1 else 0) - if rp 0 < rp i then 1 else 0))
        (met J 0 (rp i)) (by unfold met; split_ifs <;> simp) (fun k hk => ?_) (by omega)
      rw [h.cornerLine hi a hk, if_neg (Ne.symm him), if_neg (Ne.symm hi0)]
      ring

/-- The bottoms of the blocks near the corner. -/
private theorem coarse_cornerLine {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    (hv : u ^ (m + 1) ≠ 1) {i : Fin (L + 1)} (hi : i ≠ Fin.last L) (a : Fin m) :
    (1 - ratio u m a) * u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp i) - 1)) +
        ratio u m a * u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 2 (rp i) - 1)) =
      u ^ G.rowsBelow ((a : ℕ) + 1) (height (m + 1) rp i 0) := by
  obtain ⟨e1, e2⟩ := h.companion_first hi
  rw [h.cornerLine hi a (Nat.zero_le _), e2, e1]
  simp only [Nat.zero_min, Nat.zero_sub, Nat.min_zero, Nat.cast_zero, mul_zero, add_zero,
    ite_self, sub_zero]
  generalize J.rowsBelow 0 (rp i : ℕ) = x
  by_cases hB : rp 0 < rp i
  · rw [if_pos hB, if_pos (h.corner.trans hB)]
    ring_nf
  · by_cases hA : rp (Fin.last L - 1) < rp i
    · rw [if_pos hA, if_neg hB]
      convert ratio_combine hu hv (1 + ((m : ℤ) + 1) * (x - 1)) a using 3 <;> push_cast <;> ring_nf
    · rw [if_neg hA, if_neg hB]
      ring_nf

/-- The bottoms of the blocks at the single column. -/
private theorem coarse_singleLine {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    (hv : u ^ (m + 1) ≠ 1) {i : Fin (L + 1)} (hi : i ≠ Fin.last L) :
    (1 - ratio u m (m - 1)) * u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 1 (rp i) - 1)) +
        ratio u m (m - 1) * u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 2 (rp i) - 1)) =
      u ^ G.rowsBelow (m + 1) (height (m + 1) rp i 0) := by
  obtain ⟨e1, e2⟩ := h.companion_first hi
  have hm : ((m - 1 + 1 : ℕ) : ℤ) = m := by have := h.two_le_n; omega
  rw [h.rowsBelow_single hi (Nat.zero_le _), e2, e1]
  simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, add_zero, ite_self, sub_zero]
  generalize J.rowsBelow 0 (rp i : ℕ) = x
  by_cases hB : rp 0 < rp i
  · rw [if_pos hB, if_pos (h.corner.trans hB)]
    push_cast
    ring_nf
  · by_cases hA : rp (Fin.last L - 1) < rp i
    · rw [if_pos hA, if_neg hB]
      convert ratio_combine hu hv (1 + ((m : ℤ) + 1) * (x - 1)) (m - 1) using 3 <;>
        first | (rw [hm]; push_cast; ring_nf) | (push_cast; ring_nf)
    · rw [if_neg hA, if_neg hB]
      convert ratio_combine hu hv (1 + ((m : ℤ) + 1) * (x - 1 - 1)) (m - 1) using 3 <;>
        first | (rw [hm]; push_cast; ring_nf) | (push_cast; ring_nf)

/-- The lines of the blocks beside a companion column. -/
private theorem blockLine {i c : Fin (L + 1)} (hi : i ≠ Fin.last L) (h0 : c ≠ 0)
    (hc : c ≠ Fin.last L) (a : Fin m) {k : ℕ} (hk : k ≤ m + 1) :
    G.rowsBelow (colAt cp a.succ c) (height (m + 1) rp i k) =
      1 + ((m : ℤ) + 1) * (J.rowsBelow (cp c) (rp i) - 1) + met J (cp c) (rp i) * k +
        ((a : ℕ) + 1 : ℕ) * ((if rp (c - 1) < rp i then 1 else 0) -
          if rp c < rp i then 1 else 0) +
        ((if c - 1 = i then ((min k ((a : ℕ) + 1) : ℕ) : ℤ) else 0) -
          if c = i then ((min k ((a : ℕ) + 1) : ℕ) : ℤ) else 0) := by
  rw [h.val_colAt _ h0 hc, Fin.val_succ, h.rowsBelow_block hi h0 hc hk (by omega),
    h.rowsBelow_start hi hk (h.two_le_cp h0 hc) (cp c).isLt.le]
  push_cast
  ring

/-- The defects beside a companion column. -/
private theorem defect_blockLine {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    (hv : u ^ (m + 1) ≠ 1) {i c : Fin (L + 1)} (hi : i ≠ Fin.last L) (h0 : c ≠ 0)
    (hc : c ≠ Fin.last L) (a j : Fin m) :
    defect u m (fun k => G.rowsBelow (colAt cp a.succ c) (height (m + 1) rp i k)) j =
      u ^ (-(m : ℤ) - if rp c < rp (c - 1) then (((a : ℕ) + 1 : ℕ) : ℤ) else 0) *
        ((if i = c - 1 then u ^ (((m : ℤ) + 1) * J.rowsBelow (cp c) (rp (c - 1))) else 0) -
          if i = c then u ^ (((m : ℤ) + 1) * J.rowsBelow (cp c) (rp c)) else 0) *
        bump u m ((a : ℕ) + 1) j := by
  have hO : rp (c - 1) ∉ J.rowsBefore (cp c) := by rw [← h.J_O]; exact J.O_notMem_rowsBefore _
  have hX : rp c ∈ J.rowsBefore (cp c) := by rw [← h.J_X]; exact J.X_mem_rowsBefore _
  have hne : c - 1 ≠ c := fun e => hO (e.symm ▸ hX)
  by_cases h1 : i = c - 1
  · subst h1
    rw [if_pos rfl, if_neg hne, sub_zero, ← zpow_add₀ hu,
      defect_step_up hu (1 + ((m : ℤ) + 1) * (J.rowsBelow (cp c) (rp (c - 1)) - 1) +
        ((a : ℕ) + 1 : ℕ) * (0 - if rp c < rp (c - 1) then 1 else 0))
        (a := (a : ℕ) + 1) (by omega) (fun k hk => ?_) (by omega)]
    · congr 2
      split_ifs <;> ring
    · rw [h.blockLine hi h0 hc a hk, met, if_neg hO, if_neg (lt_irrefl _), if_pos rfl,
        if_neg hne.symm]
      ring
  · rw [if_neg h1, zero_sub]
    by_cases h2 : i = c
    · subst h2
      rw [if_pos rfl, mul_neg, ← zpow_add₀ hu, neg_mul,
        defect_step_down hu hv (1 + ((m : ℤ) + 1) * (J.rowsBelow (cp i) (rp i) - 1) +
          ((a : ℕ) + 1 : ℕ) * if rp (i - 1) < rp i then 1 else 0)
          (a := (a : ℕ) + 1) (by omega) (fun k hk => ?_) (by omega)]
      · congr 3
        have : (rp (i - 1) : ℕ) ≠ rp i := fun e => hne (rp.injective (Fin.ext e))
        simp only [Fin.lt_def]
        split_ifs <;> first | (exfalso; omega) | ring
      · rw [h.blockLine hi h0 hc a hk, met, if_pos hX, if_neg (lt_irrefl (rp i)), if_pos rfl,
          if_neg hne]
        ring
    · rw [if_neg h2, neg_zero, mul_zero, zero_mul]
      refine defect_eq_zero hu hv
        (1 + ((m : ℤ) + 1) * (J.rowsBelow (cp c) (rp i) - 1) + ((a : ℕ) + 1 : ℕ) *
          ((if rp (c - 1) < rp i then 1 else 0) - if rp c < rp i then 1 else 0))
        (met J (cp c) (rp i)) (by unfold met; split_ifs <;> simp) (fun k hk => ?_) (by omega)
      rw [h.blockLine hi h0 hc a hk, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
      ring

/-- The bottoms of the blocks beside a companion column. -/
private theorem coarse_blockLine {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    (hv : u ^ (m + 1) ≠ 1) {i c : Fin (L + 1)} (hi : i ≠ Fin.last L) (h0 : c ≠ 0)
    (hc : c ≠ Fin.last L) (a : Fin m) :
    (1 - if rp (c - 1) < rp c then ratio u m a else ratio u⁻¹ m a) *
          u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow (cp c) (rp i) - 1)) +
        (if rp (c - 1) < rp c then ratio u m a else ratio u⁻¹ m a) *
          u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow ((cp c : ℕ) + 1) (rp i) - 1)) =
      u ^ G.rowsBelow (colAt cp a.succ c) (height (m + 1) rp i 0) := by
  obtain ⟨e1, -⟩ := h.companion_succ (q := (cp c : ℕ)) rfl i
  rw [h.blockLine hi h0 hc a (Nat.zero_le _), e1]
  simp only [Nat.zero_min, Nat.cast_zero, mul_zero, add_zero, ite_self, sub_zero]
  generalize J.rowsBelow (cp c : ℕ) (rp i : ℕ) = x
  by_cases hA : rp (c - 1) < rp i <;> by_cases hB : rp c < rp i
  · rw [if_pos hA, if_pos hB]
    ring_nf
  · rw [if_pos hA, if_neg hB, if_pos (lt_of_lt_of_le hA (not_lt.1 hB))]
    convert ratio_combine hu hv (1 + ((m : ℤ) + 1) * (x - 1)) a using 3 <;> push_cast <;> ring_nf
  · rw [if_neg hA, if_pos hB, if_neg fun e => hA (e.trans hB)]
    convert ratio_combine_inv hu hv (1 + ((m : ℤ) + 1) * (x - 1)) a using 3 <;>
      push_cast <;> ring_nf
  · rw [if_neg hA, if_neg hB]
    ring_nf

/-- The rows at the top of a block in terms of the rows at the bottoms. -/
private theorem exists_top {K : Type*} [Field K] (u : K) {i : Fin (L + 1)} (hi : i ≠ Fin.last L) :
    ∃ t : Fin (L + 1) → K, ∀ c : Fin ((m + 1) * L + 1),
      ∑ i', u ^ G.rowsBelow c (rowAt rp (0 : Fin (m + 1)) i' : ℕ) * t i' =
        u ^ G.rowsBelow c (height (m + 1) rp i (m + 1)) := by
  classical
  have hI := h.one_le_rp hi
  by_cases hlt : (rp i : ℕ) < L
  · set i' := rp.symm ⟨(rp i : ℕ) + 1, by omega⟩
    have hv' : (rp i' : ℕ) = rp i + 1 := by simp [i']
    have hne : i' ≠ Fin.last L := fun e => by
      rw [e, h.rp_last, Fin.val_zero] at hv'
      omega
    refine ⟨fun j => if j = i' then 1 else 0, fun c => ?_⟩
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [h.val_rowAt, if_neg hne]
    congr 2
    simp only [hv', Fin.val_zero, height]
    have : (m + 1) * ((rp i : ℕ) + 1 - 1) = (m + 1) * ((rp i : ℕ) - 1) + (m + 1) := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    omega
  · refine ⟨fun j => if j = Fin.last L then u ^ (G.braidStrands : ℤ) else 0, fun c => ?_⟩
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    have h2 : (rp i : ℕ) = L := by have := (rp i).isLt; omega
    have hN : height (m + 1) rp i (m + 1) = (m + 1) * L + 1 := by
      have : (m + 1) * (L - 1) + (m + 1) = (m + 1) * L := by
        rw [← Nat.mul_succ]; congr 1; omega
      simp only [height, h2]
      omega
    rw [hN, G.rowsBelow_top c.isLt.le, h.val_rowAt, if_pos rfl, Diagram.rowsBelow_zero,
      zpow_zero, one_mul]

/-- The bottom of a block lies at its row. -/
private theorem rowsBelow_bottom (c : ℕ) {i : Fin (L + 1)} (hi : i ≠ Fin.last L) :
    G.rowsBelow c (rowAt rp (0 : Fin (m + 1)) i : ℕ) =
      G.rowsBelow c (height (m + 1) rp i 0) := by
  rw [h.val_rowAt, if_neg hi]
  rfl

/-- The first line of a block at the bottoms. -/
private theorem start_bottom (a : Fin (L + 1)) (ha : a ≠ 0) {i : Fin (L + 1)}
    (hi : i ≠ Fin.last L) :
    G.rowsBelow (colAt cp (0 : Fin (m + 1)) a) (height (m + 1) rp i 0) =
      1 + ((m : ℤ) + 1) * (J.rowsBelow (cp a) (rp i) - 1) := by
  rw [h.start a ha hi (Nat.zero_le _)]
  push_cast
  ring

/-- The powers on the first lines of the blocks have the determinant of the companion. -/
private theorem det_firstLines {K : Type*} [Field K] (S : Submonoid K) (hneg : (-1 : K) ∈ S)
    {u : K} (hz : ∀ e : ℤ, u ^ e ∈ S) (hu : u ≠ 0) (hv : u ^ (m + 1) ≠ 1) :
    ∃ s ∈ S, (Matrix.of fun a b : Fin (L + 1) => u ^ G.rowsBelow (colAt cp (0 : Fin (m + 1)) a)
        (rowAt rp (0 : Fin (m + 1)) b : ℕ)).det * (∑ i ∈ range (m + 1), u ^ i) =
      s * (Matrix.of fun a b : Fin (L + 1) => (u ^ (m + 1)) ^ J.rankBefore a b).det := by
  classical
  have hsign : ∀ s : ℤˣ, ((s : ℤ) : K) ∈ S := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp [hneg]
  have h2L : 2 < L + 1 := by have := h.two_le_L; omega
  set i2 := cp.symm (⟨2, h2L⟩ : Fin (L + 1))
  have hi2 : (cp i2 : ℕ) = 2 := by simp [i2]
  have hi20 : i2 ≠ 0 := fun e => by rw [e, h.cp_zero] at hi2; omega
  set PJ := Matrix.of fun a b : Fin (L + 1) => (u ^ (m + 1)) ^ J.rankBefore a b
  set A : Matrix (Fin (L + 1)) (Fin (L + 1)) K := Matrix.of fun a i => PJ (cp a) (rp i)
  set dg : Fin (L + 1) → K := fun i => if i = Fin.last L then 1 else u ^ (-(m : ℤ))
  have hlast : ∀ a, A a (Fin.last L) = 1 := fun a => by
    simp [A, PJ, h.rp_last, J.rankBefore_zero]
  have hAdg : ∀ a (I : Fin L), A a I.castSucc * dg I.castSucc =
      u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow (cp a) (rp I.castSucc) - 1)) := fun a I => by
    rw [show A a I.castSucc = u ^ (((m : ℤ) + 1) * J.rowsBelow (cp a) (rp I.castSucc)) by
      rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, Diagram.rowsBelow_val,
        ← Nat.cast_mul, zpow_natCast, pow_mul]
      rfl]
    simp only [dg, if_neg (Fin.castSucc_ne_last I), ← zpow_add₀ hu]
    ring_nf
  set γ := ratio u m (m - 1) with hγ
  set W : Matrix (Fin (L + 1)) (Fin (L + 1)) K := Matrix.of fun a a' => if a = 0 then
    (if a' = 0 then 1 - γ else 0) + (if a' = i2 then γ else 0) else if a' = a then 1 else 0
  have hQ : (Matrix.of fun a b : Fin (L + 1) => u ^ G.rowsBelow (colAt cp (0 : Fin (m + 1)) a)
      (rowAt rp (0 : Fin (m + 1)) b : ℕ)) = W * A * diagonal dg := by
    ext a i
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [W, of_apply]
    by_cases ha : a = 0
    · subst ha
      simp only [if_true, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ]
      induction i using Fin.lastCases with
      | last => simp [h.val_rowAt, Diagram.rowsBelow_zero, hlast, dg]
      | cast I =>
        rw [mul_assoc _ _ (dg _), mul_assoc _ _ (dg _), hAdg, hAdg,
          h.rowsBelow_bottom _ (Fin.castSucc_ne_last I), h.val_colAt_zero, h.cp_zero, hi2, hγ,
          h.coarse_singleLine hu hv (Fin.castSucc_ne_last I)]
    · simp only [if_neg ha, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      induction i using Fin.lastCases with
      | last => simp [h.val_rowAt, Diagram.rowsBelow_zero, hlast, dg]
      | cast I =>
        rw [hAdg, h.rowsBelow_bottom _ (Fin.castSucc_ne_last I),
          h.start_bottom a ha (Fin.castSucc_ne_last I)]
  have hdg : (diagonal dg).det ∈ S := by
    rw [det_diagonal]
    refine prod_mem fun i _ => ?_
    simp only [dg]
    split_ifs
    exacts [one_mem S, hz _]
  have hW : W.det = 1 - γ := by
    have e1 : W = 1 + replicateCol Unit (Pi.single (0 : Fin (L + 1)) (1 : K)) *
        replicateRow Unit ((fun a' => (if a' = 0 then 1 - γ else 0) + if a' = i2 then γ else 0) -
          Pi.single 0 1) := by
      ext a a'
      by_cases ha : a = 0
      · subst ha
        simp only [W, of_apply, if_true, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
          replicateCol_apply, replicateRow_apply, Fintype.sum_unique, Pi.sub_apply,
          Pi.single_apply, eq_comm (a := (0 : Fin (L + 1)))]
        ring
      · simp [W, ha, Matrix.one_apply, Matrix.mul_apply, eq_comm (a := a)]
    rw [e1, det_one_add_replicateCol_mul_replicateRow, dotProduct_single, mul_one,
      Pi.sub_apply, Pi.single_eq_same]
    simp [Ne.symm hi20, sub_eq_add_neg]
  have hWN : (1 - γ) * (∑ i ∈ range (m + 1), u ^ i) = u ^ m := by
    have hm : 1 ≤ m := by have := h.two_le_n; omega
    have hN : (∑ i ∈ range (m + 1), u ^ i) * (u - 1) = u ^ (m + 1) - 1 := geom_sum_mul u (m + 1)
    refine mul_right_cancel₀ (b := u - 1) (fun e => sub_ne_zero.2 hv ?_) ?_
    · rw [← hN, e, mul_zero]
    · rw [mul_assoc, hN, one_sub_mul, hγ, ratio_mul hv, Nat.sub_add_cancel hm]
      ring
  refine ⟨u ^ (m : ℤ) * (diagonal dg).det * (((Equiv.Perm.sign cp : ℤˣ) : ℤ) *
    ((Equiv.Perm.sign rp : ℤˣ) : ℤ)), mul_mem (mul_mem (hz _) hdg) (mul_mem (hsign _) (hsign _)),
    ?_⟩
  rw [hQ, det_mul, det_mul, hW, show A = (PJ.submatrix id rp).submatrix cp id from rfl,
    det_permute, det_permute', zpow_natCast, ← hWN]
  ring

/-- The lines inside the blocks are combinations of the first lines at the bottoms. -/
private theorem exists_combination {K : Type*} [Field K] {u : K} (hu : u ≠ 0)
    (hv : u ^ (m + 1) ≠ 1) (I : Fin L) (a : Fin m) :
    ∃ w : Fin (L + 1) → K, w 0 = 0 ∧ ∀ i, ∑ a', w a' * u ^ G.rowsBelow
        (colAt cp (0 : Fin (m + 1)) a') (rowAt rp (0 : Fin (m + 1)) i : ℕ) =
      u ^ G.rowsBelow (colAt cp a.succ I.succ) (rowAt rp (0 : Fin (m + 1)) i : ℕ) := by
  classical
  have h2L : 2 < L + 1 := by have := h.two_le_L; omega
  set i2 := cp.symm (⟨2, h2L⟩ : Fin (L + 1))
  have hi2 : (cp i2 : ℕ) = 2 := by simp [i2]
  have hi20 : i2 ≠ 0 := fun e => by rw [e, h.cp_zero] at hi2; omega
  by_cases hI : I.succ = Fin.last L
  · refine ⟨fun a' => (if a' = Fin.last L then 1 - ratio u m a else 0) +
      if a' = i2 then ratio u m a else 0, by simp [h.last_ne_zero.symm, Ne.symm hi20], fun i => ?_⟩
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    induction i using Fin.lastCases with
    | last => simp [h.val_rowAt, Diagram.rowsBelow_zero]
    | cast I' =>
      have hI' := Fin.castSucc_ne_last I'
      rw [h.rowsBelow_bottom _ hI', h.rowsBelow_bottom _ hI', h.rowsBelow_bottom _ hI',
        h.start_bottom _ h.last_ne_zero hI', h.start_bottom _ hi20 hI', hi2, h.cp_last,
        Fin.val_zero, hI, h.val_colAt_last, Fin.val_succ, h.coarse_cornerLine hu hv hI' a]
  · obtain ⟨c', hc'0, hc'⟩ := h.exists_next I.succ
      (le_trans one_le_two (h.two_le_cp (Fin.succ_ne_zero I) hI))
    set μ : K := if rp (I.succ - 1) < rp I.succ then ratio u m a else ratio u⁻¹ m a with hμ
    refine ⟨fun a' => (if a' = I.succ then 1 - μ else 0) + if a' = c' then μ else 0,
      by simp [(Fin.succ_ne_zero I).symm, Ne.symm hc'0], fun i => ?_⟩
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    induction i using Fin.lastCases with
    | last => simp [h.val_rowAt, Diagram.rowsBelow_zero]
    | cast I' =>
      have hI' := Fin.castSucc_ne_last I'
      rw [h.rowsBelow_bottom _ hI', h.rowsBelow_bottom _ hI', h.rowsBelow_bottom _ hI',
        h.start_bottom _ (Fin.succ_ne_zero I) hI', h.start_bottom _ hc'0 hI', hμ,
        show ∀ y, J.rowsBelow (cp c') y = J.rowsBelow ((cp I.succ : ℕ) + 1) y from fun y => by
          rw [Diagram.rowsBelow, Diagram.rowsBelow, hc'],
        h.coarse_blockLine hu hv hI' (Fin.succ_ne_zero I) hI a]

omit h in
/-- For framing zero the chain of the blocks closes. -/
private theorem chain_closes {l : ℕ} {cp rp : Equiv.Perm (Fin (l + 1 + 1))}
    {G : Diagram ((m + 1) * (l + 1) + 1)} {J : Diagram (l + 1 + 1)} (h : IsBlownPair cp rp G J)
    (hk : blownFraming cp rp = 0) :
    J.rowsBelow 0 (rp (Fin.last l).castSucc) + (∑ i : Fin (l + 1), if i < Fin.last l then
        J.rowsBelow (cp i.succ) (rp i.castSucc) - J.rowsBelow (cp i.succ) (rp i.succ) else 0) =
      J.rowsBelow 0 (rp 0) := by
  have hfr := h.blownFraming_eq_sum
  have hsub : ∀ I : Fin (l + 1), I.succ - 1 = I.castSucc := fun I => by
    rw [sub_eq_iff_eq_add]
    exact Fin.coeSucc_eq_succ.symm
  rw [hk, Fin.sum_univ_succ] at hfr
  simp only [hsub] at hfr
  rw [Fin.sum_univ_castSucc (n := l)] at hfr ⊢
  simp only [Fin.castSucc_lt_last, if_true, lt_irrefl, if_false, add_zero]
  simp only [Fin.succ_last, show (0 : Fin (l + 1 + 1)) - 1 = Fin.last (l + 1) by ext; simp,
    h.rp_last, h.cp_last, h.cp_zero, Fin.val_zero, Diagram.rowsBelow_zero] at hfr ⊢
  obtain ⟨e1, -⟩ := h.companion_first (i := 0) h.last_ne_zero.symm
  rw [if_pos h.corner] at e1
  linarith

/-- **The determinant of the winding powers of a blown grid of framing zero.** -/
theorem det_rankBefore (hk : blownFraming cp rp = 0) {K : Type*} [Field K] (S : Submonoid K)
    (hneg : (-1 : K) ∈ S) (hinv : ∀ x ∈ S, x⁻¹ ∈ S) (h0 : (0 : K) ∉ S) {u : K} (hu : u ∈ S)
    (hu1 : u ^ (m + 1) ≠ 1) :
    ∃ s ∈ S, (Matrix.of fun a b : Fin ((m + 1) * L + 1) => u ^ G.rankBefore a b).det *
        (∑ i ∈ range (m + 1), u ^ i) ^ L =
      s * (u - 1) ^ (m * L) *
        (Matrix.of fun a b : Fin (L + 1) => (u ^ (m + 1)) ^ J.rankBefore a b).det := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by have := h.two_le_L; omega⟩
  have hu0 : u ≠ 0 := fun e => h0 (e ▸ hu)
  have hz : ∀ e : ℤ, u ^ e ∈ S := fun e => by
    obtain ⟨k, rfl | rfl⟩ := e.eq_nat_or_neg
    · rw [zpow_natCast]; exact pow_mem hu _
    · rw [_root_.zpow_neg, zpow_natCast]; exact hinv _ (pow_mem hu _)
  have hsign : ∀ s : ℤˣ, ((s : ℤ) : K) ∈ S := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hneg]
  set P := Matrix.of fun a b : Fin ((m + 1) * (l + 1) + 1) => u ^ G.rankBefore a b
  set PJ := Matrix.of fun a b : Fin (l + 1 + 1) => (u ^ (m + 1)) ^ J.rankBefore a b
  obtain ⟨hf, hg⟩ := bijective_lines (m := m) cp rp
  obtain ⟨s₁, hdetP⟩ := exists_det_submatrix P hf hg
  set Q := P.submatrix (Sum.elim (fun i => colAt cp (0 : Fin (m + 1)) i)
    fun x : Fin (l + 1) × Fin m => colAt cp x.2.succ x.1.succ)
    (Sum.elim (fun i => rowAt rp (0 : Fin (m + 1)) i)
    fun x : Fin (l + 1) × Fin m => rowAt rp x.2.succ x.1.castSucc) with hQ
  have hP : ∀ c y, P c y = u ^ G.rowsBelow c (y : ℕ) := fun c y => by
    rw [G.rowsBelow_val, zpow_natCast]
    rfl
  have hbot : ∀ c (i : Fin (l + 1)), P c (rowAt rp (0 : Fin (m + 1)) i.castSucc) =
      u ^ G.rowsBelow c (height (m + 1) rp i.castSucc 0) := fun c i => by
    rw [hP, h.val_rowAt, if_neg (Fin.castSucc_ne_last i)]
    rfl
  choose t ht using fun I : Fin (l + 1) => h.exists_top u (Fin.castSucc_ne_last I)
  set C : Matrix (Fin (l + 1 + 1)) (Fin (l + 1) × Fin m) K := Matrix.of fun i y =>
    (if i = y.1.castSucc then 1 - ratio u m y.2 else 0) + ratio u m y.2 * t y.1 i
  have key : ∀ c y, P c (rowAt rp (Fin.succ y.2) y.1.castSucc) -
      ∑ i, P c (rowAt rp (0 : Fin (m + 1)) i) * C i y =
        defect u m (fun k => G.rowsBelow c (height (m + 1) rp y.1.castSucc k)) y.2 := by
    intro c y
    have htop := ht y.1 c
    simp only [← hP] at htop
    simp only [C, of_apply, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      if_true, mul_left_comm _ (ratio u m y.2), ← mul_sum, htop, hbot, defect]
    rw [hP, h.val_rowAt, if_neg (Fin.castSucc_ne_last _), Fin.val_succ]
    simp only [height]
    ring
  have hD1 : ∀ a, a ≠ 0 → ∀ y : Fin (l + 1) × Fin m, defect u m (fun k => G.rowsBelow
      (colAt cp (0 : Fin (m + 1)) a) (height (m + 1) rp y.1.castSucc k)) y.2 = 0 := fun a ha y =>
    defect_eq_zero hu0 hu1 _ (met J (cp a) (rp y.1.castSucc)) (by unfold met; split_ifs <;> simp)
      (fun k hk => h.start a ha (Fin.castSucc_ne_last _) hk) (by omega)
  -- the other lines
  set Gm : Matrix (Fin m) (Fin m) K := Matrix.of fun p j => u ^ (min (p : ℕ) j + 1) - 1 -
    (u ^ ((j : ℕ) + 1) - 1) / (u ^ (m + 1) - 1) * (u ^ ((p : ℕ) + 1) - 1)
  have hGm : ∀ p j : Fin m, Gm p j = bump u m ((p : ℕ) + 1) j := fun p j => by
    simp only [Gm, bump, ratio, of_apply, Nat.succ_min_succ]
  set o : Fin (l + 1) → Fin (l + 1 + 1) := fun I => I.castSucc
  set c₀ : K := u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp (o (Fin.last l))) - 1))
  set d₀ : K := u ^ (1 + ((m : ℤ) + 1) * (J.rowsBelow 0 (rp 0) - 1))
  set κ : Fin (l + 1) → Fin m → K := fun I a =>
    u ^ (-(m : ℤ) - if rp I.succ < rp (o I) then (((a : ℕ) + 1 : ℕ) : ℤ) else 0)
  set r : Fin (l + 1) → K := fun I => u ^ (((m : ℤ) + 1) * J.rowsBelow (cp I.succ) (rp (o I)))
  set r' : Fin (l + 1) → K := fun I => u ^ (((m : ℤ) + 1) * J.rowsBelow (cp I.succ) (rp I.succ))
  set Ac : Matrix (Fin m) (Fin m) K := Matrix.of fun a p =>
    (if (p : ℕ) = 0 then u ^ ((a : ℕ) + 1) else 0) - if (p : ℕ) = (a : ℕ) + 1 then 1 else 0
  set B : Matrix (Fin (l + 1) × Fin m) (Fin (l + 1) × Fin m) K := Matrix.of fun x y =>
    if x.1 = Fin.last l then
      (if y.1 = Fin.last l then (if y.2 = x.2 then c₀ else 0) else 0) +
        if y.1 = 0 then d₀ * Ac x.2 y.2 else 0
    else if y.2 = x.2 then κ x.1 x.2 * ((if y.1 = x.1 then r x.1 else 0) -
      if y.1 = x.1 + 1 then r' x.1 else 0) else 0
  have hsub : ∀ I : Fin (l + 1), I.succ - 1 = o I := fun I => by
    rw [sub_eq_iff_eq_add]
    exact Fin.coeSucc_eq_succ.symm
  have hline : ∀ x y : Fin (l + 1) × Fin m, defect u m (fun k => G.rowsBelow
      (colAt cp x.2.succ x.1.succ) (height (m + 1) rp y.1.castSucc k)) y.2 =
        ∑ p, B x (y.1, p) * Gm p y.2 := by
    rintro ⟨I, a⟩ ⟨I', j⟩
    by_cases hI : I = Fin.last l
    · subst hI
      rw [Fin.succ_last, h.val_colAt_last, Fin.val_succ,
        h.defect_cornerLine hu0 hu1 (Fin.castSucc_ne_last I') a j, ← Fin.succ_last, hsub]
      simp only [B, of_apply, if_true, hGm, add_mul (R := K), ite_mul, zero_mul, sum_add_distrib, o,
        Fin.castSucc_inj, Fin.castSucc_eq_zero_iff]
      congr 1
      · split_ifs with e
        · subst e; simp [c₀, o]
        · simp
      · split_ifs
        · simp only [mul_assoc, ← mul_sum, Ac, of_apply, sum_shift_bump hu1, d₀]
        · simp
    · rw [h.defect_blockLine hu0 hu1 (Fin.castSucc_ne_last I') (Fin.succ_ne_zero I)
        (fun e => hI (Fin.succ_inj.1 (e.trans (Fin.succ_last l).symm))) a j, hsub]
      have hiff : I'.castSucc = I.succ ↔ I' = I + 1 := by
        obtain ⟨I₀, rfl⟩ := Fin.exists_castSucc_eq.2 hI
        rw [Fin.coeSucc_eq_succ]
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      simp only [B, of_apply, if_neg hI, hGm, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
        o, Fin.castSucc_inj, hiff, κ, r, r']
  choose w hw0 hwQ using fun x : Fin (l + 1) × Fin m => h.exists_combination hu0 hu1 x.1 x.2
  have hD2 : Q.toBlocks₂₂ - Q.toBlocks₂₁ * C =
      B * kroneckerMap (· * ·) (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) K) Gm := by
    ext x y
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      sum_eq_single y.1 (fun i _ hi => sum_eq_zero fun p _ => by simp [one_apply, hi])
        fun hh => absurd (mem_univ _) hh]
    refine ((key _ y).trans (hline x y)).trans ?_
    simp
  have hdetQ := det_eq_mul_of_combinations Q C (Matrix.of w) (by
    ext x y
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : a = 0
    · subst ha; simp [hw0]
    · have e : (Q.toBlocks₁₂ - Q.toBlocks₁₁ * C) a y = 0 := by
        rw [Matrix.sub_apply, Matrix.mul_apply]
        exact (key _ y).trans (hD1 a ha y)
      rw [e, mul_zero]) (by
    ext x i
    rw [Matrix.mul_apply]
    simp only [toBlocks₁₁, toBlocks₂₁, hQ, submatrix_apply, Sum.elim_inl, Sum.elim_inr, of_apply,
      hP]
    exact hwQ x i)
  -- the factors
  obtain ⟨s₂, hs₂, hQ11⟩ := h.det_firstLines S hneg hz hu0 hu1
  have hblock : Q.toBlocks₁₁ = Matrix.of fun a b : Fin (l + 1 + 1) =>
      u ^ G.rowsBelow (colAt cp (0 : Fin (m + 1)) a) (rowAt rp (0 : Fin (m + 1)) b : ℕ) :=
    Matrix.ext fun a b => hP _ _
  set e : Fin (l + 1) → ℤ := fun i =>
    J.rowsBelow (cp i.succ) (rp (o i)) - J.rowsBelow (cp i.succ) (rp i.succ) with hedef
  set z : Fin (l + 1) → K := fun I =>
    u ^ (((m : ℤ) + 1) * ∑ i : Fin (l + 1), if i < I then e i else 0) with hzdef
  have hchain : ∀ I : Fin l, r I.castSucc * z I.castSucc = r' I.castSucc * z I.succ := fun I => by
    simp only [hzdef, r, r', ← zpow_add₀ hu0]
    congr 1
    have hs : (∑ i, if i < I.succ then e i else 0) =
        (∑ i, if i < I.castSucc then e i else 0) + e I.castSucc := by
      rw [← sum_ite_eq' univ I.castSucc e |>.trans (if_pos (mem_univ _)), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    rw [hs, hedef]
    ring
  have hclose : c₀ * z (Fin.last l) = d₀ := by
    simp only [hzdef, hedef, c₀, d₀, o, ← zpow_add₀ hu0]
    congr 1
    linear_combination ((m : ℤ) + 1) * h.chain_closes hk
  obtain ⟨s₃, hs₃, hBdet⟩ := det_chainedBlocks S hneg hinv h0 κ r r' z c₀ d₀ Ac
    (fun I a => hz _) (fun I => hz _) (fun I => hz _) (hz _)
    (by simp [hzdef]) hchain hclose
  obtain ⟨q, hGdet⟩ := det_interpolationDefect u m hu1
  set N := ∑ i ∈ range (m + 1), u ^ i with hNdef
  have hD2det : (Q.toBlocks₂₂ - Q.toBlocks₂₁ * C).det = s₃ * N * Gm.det ^ (l + 1) := by
    rw [hD2, det_mul, det_kronecker, det_one, one_pow, one_mul, Fintype.card_fin, hBdet, hNdef,
      ← det_shiftCorner u m]
    congr 3
    ext a p
    simp only [Ac, Matrix.add_apply, one_apply, of_apply, eq_comm (a := a)]
    ring
  have hN : N * (u - 1) = u ^ (m + 1) - 1 := geom_sum_mul u (m + 1)
  have hu1' : u - 1 ≠ 0 := fun e' => sub_ne_zero.2 hu1 (by rw [← hN, e', mul_zero])
  have hGN : Gm.det * N = (u - 1) ^ m * u ^ q := by
    refine mul_right_cancel₀ hu1' ?_
    rw [mul_assoc, hN, hGdet, pow_succ]
    ring
  refine ⟨((s₁ : ℤ) : K) * s₂ * s₃ * (u ^ q) ^ (l + 1), ?_, ?_⟩
  · exact mul_mem (mul_mem (mul_mem (hsign _) hs₂) hs₃) (pow_mem (pow_mem hu _) _)
  · rw [hdetP, hdetQ, hD2det, hblock]
    calc _ = ((s₁ : ℤ) : K) * s₃ * ((Matrix.of fun a b : Fin (l + 1 + 1) => u ^ G.rowsBelow
          (colAt cp (0 : Fin (m + 1)) a) (rowAt rp (0 : Fin (m + 1)) b : ℕ)).det * N) *
            (Gm.det * N) ^ (l + 1) := by ring
      _ = _ := by
        rw [hQ11, hGN, mul_pow, ← pow_mul]
        ring

open LaurentPolynomial in
/-- **A blown grid of framing zero of a companion with Alexander polynomial one presents a knot
with Alexander polynomial one.** -/
theorem isAlexanderPolynomial_one (hk : blownFraming cp rp = 0)
    {K K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.Presents K) (hJ : J.Presents K₀)
    (hΔ : Alexander.IsAlexanderPolynomial ↥K₀.complement (1 : ℤ[T;T⁻¹])) :
    Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) := by
  classical
  obtain ⟨Δ, hΔK⟩ := Alexander.exists_isAlexanderPolynomial_knot_complement K
  refine hΔK.of_associated ?_
  set F := FractionRing ℤ[T;T⁻¹]
  set φ : ℤ[T;T⁻¹] →+* F := algebraMap _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set S : Submonoid F := (IsUnit.submonoid ℤ[T;T⁻¹]).map (φ : ℤ[T;T⁻¹] →* F)
  have hT1 : ∀ k : ℕ, 0 < k → (T 1 : ℤ[T;T⁻¹]) ^ k ≠ 1 := fun k hk0 e => by
    rw [T_pow, ← T_zero] at e
    have e2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff ((k : ℤ) * 1)) e
    simp only [T_apply, if_true] at e2
    split_ifs at e2 <;> omega
  obtain ⟨s, ⟨w, hw, rfl⟩, hs⟩ := h.det_rankBefore hk S
    ⟨-1, isUnit_one.neg, by simp⟩
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := hx
      exact ⟨↑x⁻¹, Units.isUnit _, by simp⟩)
    (by
      rintro ⟨x, hx, e⟩
      exact not_isUnit_zero ((hφ (e.trans (map_zero φ).symm)) ▸ hx))
    (u := φ (T 1)) ⟨T 1, isUnit_T 1, rfl⟩
    fun e => hT1 (m + 1) (by omega) (hφ (by rw [map_pow, e, map_one]))
  have hL : Associated ((Matrix.of fun a b : Fin ((m + 1) * L + 1) =>
      (T 1 : ℤ[T;T⁻¹]) ^ G.rankBefore a b).det * (∑ i ∈ range (m + 1), T 1 ^ i) ^ L)
      ((T 1 - 1) ^ (m * L) * (Matrix.of fun a b : Fin (L + 1) =>
        ((T 1 : ℤ[T;T⁻¹]) ^ (m + 1)) ^ J.rankBefore a b).det) := by
    refine Associated.symm ⟨(show IsUnit w from hw).unit, hφ ?_⟩
    simp only [map_mul, map_pow, map_sub, map_sum, map_one, φ.map_det, IsUnit.unit_spec,
      RingHom.mapMatrix_apply]
    have hmap : ∀ {N : ℕ} (f : Fin N → Fin N → ℕ) (x : ℤ[T;T⁻¹]),
        (Matrix.of fun a b => x ^ f a b).map φ = Matrix.of fun a b => φ x ^ f a b :=
      fun f x => Matrix.ext fun a b => map_pow φ x _
    rw [hmap, hmap, map_pow, mul_comm _ (φ w), ← mul_assoc]
    exact hs.symm
  set E : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    LaurentPolynomial.eval₂ (algebraMap ℤ ℤ[T;T⁻¹]) (Burau.tUnit ^ (m + 1))
  have hE : E (T 1) = T 1 ^ (m + 1) := by
    rw [show E (T 1) = ((Burau.tUnit ^ (m + 1)) ^ (1 : ℤ) : (ℤ[T;T⁻¹])ˣ) from eval₂_T _ _ _,
      zpow_one, Units.val_pow_eq_pow_val, Burau.tUnit_val]
  have hJdet := (Diagram.associated_det_rankBefore hJ hΔ).map E.toMonoidHom
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_pow, map_sub, map_one,
    hE, RingHom.map_det, RingHom.mapMatrix_apply, mul_one] at hJdet
  have hJdet' : Associated ((Matrix.of fun a b : Fin (L + 1) =>
      ((T 1 : ℤ[T;T⁻¹]) ^ (m + 1)) ^ J.rankBefore a b).det) ((T 1 ^ (m + 1) - 1) ^ L) := by
    convert hJdet using 2
    congr 1
    ext a b : 2
    simp only [of_apply, map_pow, hE]
  have hGdet := (Diagram.associated_det_rankBefore hG hΔK).mul_right
    ((∑ i ∈ range (m + 1), (T 1 : ℤ[T;T⁻¹]) ^ i) ^ L)
  have h1 := hGdet.symm.trans (hL.trans (hJdet'.mul_left _))
  rw [← geom_sum_mul, mul_pow, mul_comm _ ((T 1 - 1 : ℤ[T;T⁻¹]) ^ L), ← mul_assoc, ← pow_add,
    show m * L + L = (m + 1) * L by ring, mul_right_comm, ← mul_one ((T 1 - 1 : ℤ[T;T⁻¹]) ^ _ *
      (∑ i ∈ range (m + 1), (T 1 : ℤ[T;T⁻¹]) ^ i) ^ L)] at h1
  rw [mul_one] at h1
  refine Associated.of_mul_left (a := ((T 1 : ℤ[T;T⁻¹]) - 1) ^ ((m + 1) * L) *
    (∑ i ∈ range (m + 1), (T 1 : ℤ[T;T⁻¹]) ^ i) ^ L) (c := (T 1 - 1) ^ ((m + 1) * L) *
    (∑ i ∈ range (m + 1), (T 1 : ℤ[T;T⁻¹]) ^ i) ^ L) ?_ (Associated.refl _) ?_
  · rw [mul_one]
    exact h1
  · have ht : (T 1 : ℤ[T;T⁻¹]) - 1 ≠ 0 := fun e => hT1 1 one_pos (by rw [pow_one, sub_eq_zero.1 e])
    refine mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ fun e => ?_)
    have h2 := geom_sum_mul (T 1 : ℤ[T;T⁻¹]) (m + 1)
    rw [e, zero_mul] at h2
    exact hT1 (m + 1) (by omega) (sub_eq_zero.1 h2.symm)

end IsBlownPair

/-- **The blown grid of framing zero, from its marks**: its knot has Alexander polynomial one when
the companion's has. -/
theorem isAlexanderPolynomial_one_of_blown (n L : ℕ) (cp rp : Equiv.Perm (Fin (L + 1)))
    (b : Fin n) (H : Diagram (L + 1)) (G : Diagram (n * L + 1))
    (K₀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hn : 2 ≤ n) (hb : (b : ℕ) + 1 = n) (hL : 2 ≤ L) (hc0 : cp 0 = 1)
    (hcL : cp (Fin.last L) = 0) (hrL : rp (Fin.last L) = 0) (hr : rp (Fin.last L - 1) < rp 0)
    (hk : blownFraming cp rp = 0) (hO : ∀ i, H.O (cp i) = rp (i - 1))
    (hX : ∀ i, H.X (cp i) = rp i) (hGO : ∀ k i, G.O (colAt cp k i) = rowAt rp k (i - 1))
    (hGX : ∀ k i, G.X (colAt cp k i) = if i = 0 then rowAt rp (finRotate n b) 0
      else if i = Fin.last L ∧ k ≠ b then rowAt rp (finRotate n k) 0 else rowAt rp k i)
    (hH : H.Presents K₀) (hG : G.Presents K)
    (hΔ : Alexander.IsAlexanderPolynomial ↥K₀.complement (1 : ℤ[T;T⁻¹])) :
    Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb' : b = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
  have hpair : IsBlownPair cp rp G H :=
    { two_le_n := hn
      two_le_L := hL
      cp_last := hcL
      cp_zero := by rw [hc0, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rp_last := hrL
      corner := hr
      J_O := hO
      J_X := hX
      G_O := hGO
      G_X := fun k i => by
        rw [hGX k i, hb', finRotate_last]
        simp only [ne_eq, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
        rfl }
  exact hpair.isAlexanderPolynomial_one hk hG hH hΔ

end Grid
