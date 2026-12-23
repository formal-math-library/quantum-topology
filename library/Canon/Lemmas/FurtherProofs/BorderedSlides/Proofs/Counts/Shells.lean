/-
Domains that contain the square of a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites

/-!
# Domains that contain the square of a slide

Inside the tip of a finger an edge is slid over a circle through a square.  A domain of index one
that contains the square is a row of squares through it or, if it contains the tip too, a row
together with the squares on both sides of the tip.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.exists_row_or_shell`: the domains with the square.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {a t e : M.Dart} {k l n : ℕ} {ι κ : Type} {C : Curves M ι κ}
  {X Y : Set M.Dart} {v : M.Dart → ℤ}

/-- A row of squares ends on both sides at a marked face. -/
theorem IsNiceMap.exists_marked_sA (hC : IsNiceMap C)
    (hm : ∃ i : ℕ, M.marked ((turn M ^ i) (M.sA a))) : ∃ i : ℕ, M.marked ((turn M ^ i) a) := by
  classical
  obtain h | h := Nat.eq_zero_or_pos (Nat.find hm)
  · have := Nat.find_spec hm
    rw [h, pow_zero, Equiv.Perm.one_apply, M.marked_sA] at this
    exact ⟨0, this⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h
    have h1 := Nat.find_spec hm
    have h2 := hC.sA_turn_pow (a := M.sA a) (n := n) (fun i _ hi => Nat.find_min hm (by omega))
      le_rfl
    refine ⟨n + 1, ?_⟩
    rw [hn, pow_succ', Equiv.Perm.mul_apply, turn_apply, M.marked_sB, ← M.marked_sA, M.sA_fA, h2,
      M.sA_sA] at h1
    rwa [pow_succ', Equiv.Perm.mul_apply, turn_apply, M.marked_sB]

/-- A step back on the other side of the curve. -/
theorem back_fB (l : ℕ) (a : M.Dart) : back l (M.fB a) = M.fB (back l a) := by
  have h := fB_turn_zpow l (M.sB a)
  rw [zpow_natCast] at h
  rw [back, back, M.sB_fB, ← h, M.fA_fB]

/-- Bands on the two sides of a curve have no common darts. -/
theorem band_eq_zero_or (a d : M.Dart) (m n : ℕ) : band a m d = 0 ∨ band (M.fB a) n d = 0 := by
  classical
  have hne : ∀ i j : ℕ, M.sB ((turn M ^ i) a) ≠ (turn M ^ j) (M.fB a) := fun i j h => by
    refine turn_zpow_ne (i + j) a ?_
    have h2 := fB_turn_zpow j a
    rw [zpow_natCast] at h2
    have h3 := congrArg M.sB h
    rw [M.sB_sB, ← zpow_natCast (turn M) j, sB_turn_zpow, ← zpow_natCast] at h3
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply, h3, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have hpar : ∀ i j : ℕ, (turn M ^ i) a ≠ (turn M ^ j) (M.fB a) := fun i j h => by
    have h1 := dartSign_turn_pow i a
    rw [h, dartSign_turn_pow, dartSign_fB] at h1
    have := dartSign_eq a
    omega
  have key : ∀ b n, band b n d ≠ 0 → ∃ i : ℕ, (turn M ^ i) b = d ∨ (turn M ^ i) b = M.sB d := by
    intro b n h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_contra! h'
    exact hi (by rw [single_of_ne (h' (i + 1)).1.symm, single_of_ne (h' (i + 1)).2.symm, add_zero])
  by_contra! h
  obtain ⟨i, hi⟩ := key _ _ h.1
  obtain ⟨j, hj⟩ := key _ _ h.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hpar i j (hi.trans hj.symm)
  · exact hne i j (by rw [hi, hj])
  · exact hne i j (by rw [hi, hj, M.sB_sB])
  · exact hpar i j (hi.trans hj.symm)

/-- All quadrants have the same crossing. -/
@[simp]
theorem crossing_fA (x : M.Dart) : crossing (M.fA x) = crossing x :=
  crossing_eq (.inr (.inl rfl))

/-- All quadrants have the same crossing. -/
@[simp]
theorem crossing_fB (x : M.Dart) : crossing (M.fB x) = crossing x :=
  crossing_eq (.inr (.inr (.inl rfl)))

namespace IsTipSite

variable (hs : IsTipSite C t e)
include hs

/-- The other alpha edge of the square. -/
theorem sA_eq : M.sA t = M.sB e := by
  rw [hs.eq_sA, ← hs.nice.comm _ fun h => hs.not_marked ((M.marked_sB t).1 h), M.sB_sB]

/-- The square is unmarked at each dart. -/
theorem not_marked_sB : ¬ M.marked (M.sB t) := fun h => hs.not_marked ((M.marked_sB t).1 h)

/-- The side towards the square of the curve that is slid meets a marked face. -/
theorem marked_side_src : ∃ i : ℤ, M.marked ((turn M ^ i) (M.sB t)) := by
  obtain ⟨i, hi⟩ := hs.nice.exists_marked_sA (a := M.sB t)
    (by rw [← hs.eq_sA]; exact (exists_marked_pow hs.marked_side).1)
  exact ⟨i, by rwa [zpow_natCast]⟩

/-- The points of the curve that is slid along the row through the square. -/
theorem free_src (b : M.Dart) (hb : b = M.sB t ∨ b = M.sB (M.sB t)) (i : ℕ)
    (hi : ∀ j ≤ i, ¬ M.marked ((turn M ^ j) b)) : (turn M ^ i) b ∈ C.free := by
  refine hs.free_sA _ ?_ ?_
  · rw [beta_turn_pow]
    rcases hb with rfl | rfl <;> simp [C.beta_sB]
  · rw [hs.nice.sA_turn_pow (n := i) (fun j _ => hi j) le_rfl, beta_turn_pow]
    rcases hb with rfl | rfl
    · rw [← hs.eq_sA]
    · rw [M.sB_sB, hs.sA_eq, C.beta_sB]

/-- The side towards the square of the circle. -/
theorem isBand_row (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t)))
    (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) : IsBand C (back l (M.sB t)) (k + l + 1) ∧
      IsBand C (M.sA (back l (M.sB t))) (k + l + 1) ∧ M.sA (back l (M.sB t)) = back l e := by
  have h1 : IsBand C (back l (M.sB t)) (k + l + 1) := isBand_back hs.marked_side_src
    (fun i hi => ⟨hU i hi, hs.free_src _ (.inl rfl) i fun j hj => hU j (hj.trans hi)⟩)
    fun i hi => by
      have h := hs.free_src _ (.inr rfl) i
      rw [M.sB_sB] at h ⊢
      exact ⟨hV i hi, h fun j hj => hV j (hj.trans hi)⟩
  have h2 : M.sA (back l (M.sB t)) = back l e := by
    rw [hs.nice.sA_back hs.not_marked_sB (by rwa [M.sB_sB]), ← hs.eq_sA]
  have h3 : C.beta (back l e) = C.beta e := by
    rw [back, C.beta_fA, beta_turn_pow, C.beta_sB]
  refine ⟨h1, hs.nice.isBand_sA h1 (fun i _ => hs.free _ ?_) ?_, h2⟩
  · rw [h2, beta_turn_pow, h3]
  · obtain ⟨i, hi⟩ := (exists_marked_pow hs.marked_side).1
    exact ⟨i + (l + 1), by rwa [h2, turn_pow_back]⟩

/-- The squares on both sides of the tip. -/
theorem isBand_tip (hW : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.fB e))) :
    IsBand C (back k (M.fB e)) (2 * k + 1) := by
  have hf : ∀ i : ℕ, ∀ b, C.beta b = C.beta e → (turn M ^ i) b ∈ C.free := fun i b hb =>
    hs.free _ (by rw [beta_turn_pow, hb])
  rw [two_mul]
  refine isBand_back hs.marked_side_tip (fun i hi => ⟨hW i hi, hf _ _ (C.beta_fB e)⟩) fun i hi =>
    ⟨?_, hf _ _ (by rw [C.beta_sB, C.beta_fB])⟩
  rw [← hs.tip, ← hs.nice.sA_turn_pow (n := k) (fun j _ => hW j) hi, M.marked_sA]
  exact hW i hi

/-- The square and the row lie between two different curves. -/
theorem beta_back : C.beta (back l e) ≠ C.beta (back l (M.sB t)) := by
  rw [back, back, C.beta_fA, C.beta_fA, beta_turn_pow, beta_turn_pow]
  simpa [C.beta_sB] using hs.beta_ne.symm

end IsTipSite

/-- The squares on both sides of the tip and the row beyond them. -/
def shell (t e : M.Dart) (k : ℕ) : M.Dart → ℤ :=
  row (back k (M.sB t)) (2 * k + 1) + band (back k (M.fB e)) (2 * k + 1)

namespace IsTipSite

variable (hs : IsTipSite C t e) (hsign : dartSign e = -1)
  (hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t)))
include hs hsign

/-- The sign at the square. -/
theorem dartSign_sB_src : dartSign (M.sB t) = 1 := by
  have := dartSign_sA (M.sB t)
  rw [← hs.eq_sA, hsign] at this
  omega

include hU

section Row

variable (hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) (hXY : Differ X Y
  [(turn M ^ k) (M.sB t), (turn M ^ l) (M.sB e)] [(turn M ^ l) t, (turn M ^ k) e])
include hV hXY

omit hsign in
/-- The corners of the row through the square. -/
theorem differ_row : Differ X Y [(turn M ^ (k + l + 1)) (back l (M.sB t)), M.sA (back l (M.sB t))]
    [back l (M.sB t), (turn M ^ (k + l + 1)) (M.sA (back l (M.sB t)))] := fun d => by
  have h := hXY d
  simp only [pts_cons, pts_nil, add_zero] at h ⊢
  rw [(hs.isBand_row hU hV).2.2, add_assoc, turn_pow_back, turn_pow_back, back, back, crossing_fA,
    crossing_fA, M.sB_sB]
  exact h

/-- **The row through the square is a domain.** -/
theorem row_mem (hX : IsTuple C X) (hY : IsTuple C Y) {σ : Type} {z : σ → M.Dart}
    (hz : ∀ j, z j ∉ C.free) : row (back l (M.sB t)) (k + l + 1) ∈ rigid C.free z 0 4 X Y ∧
      row (back l (M.sB t)) (k + l + 1) t ≠ 0 := by
  obtain ⟨b1, b2, b3⟩ := hs.isBand_row hU hV
  refine ⟨row_mem_rigid hs.nice b1 b2 (b3 ▸ hs.beta_back)
    (by rw [dartSign_back, hs.dartSign_sB_src hsign]) (hs.differ_row hU hV hXY) hX hY hz
    (by omega), ?_⟩
  have h1 := one_le_band (a := back l (M.sB t)) (n := k + l + 1) (i := 0 + (l + 1)) (by omega)
    (by omega)
  rw [turn_pow_back, pow_zero, Equiv.Perm.one_apply] at h1
  have h2 := band_nonneg (M.sA (back l (M.sB t))) (k + l + 1) (M.sB t)
  rw [← row_sB, row, Pi.add_apply]
  omega

end Row

section Shell

variable (hV : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) t))
  (hW : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.fB e)))

/-- The corners of the shell. -/
theorem cornerSum_shell (hV : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) t)) (d : M.Dart) :
    cornerSum (shell t e k) d =
      dartSign d * (pts [(turn M ^ k) (M.sB t)] d - pts [(turn M ^ k) t] d) := by
  have h1 := cornerSum_row (a := back k (M.sB t)) (n := 2 * k + 1)
    (by rw [dartSign_back, hs.dartSign_sB_src hsign]) d
  have h2 := cornerSum_tip (a := M.fB e) (n := k) (by rw [dartSign_fB, hsign, neg_neg]) d
  have h3 : cornerSum (shell t e k) d = cornerSum (row (back k (M.sB t)) (2 * k + 1)) d +
      cornerSum (band (back k (M.fB e)) (2 * k + 1)) d := by
    simp only [cornerSum, shell, Pi.add_apply]
    ring
  have h4 : ∀ b, crossing ((turn M ^ k) (M.fB b)) = crossing ((turn M ^ k) b) := fun b => by
    have := fB_turn_zpow k b
    rw [zpow_natCast] at this
    rw [← this, crossing_fB]
  rw [h3, h1, h2]
  simp only [pts_cons, pts_nil, add_zero]
  rw [(hs.isBand_row hU hV).2.2, turn_pow_back_tip, turn_pow_back_tip, M.sB_fB, h4, h4, back, back,
    crossing_fA, crossing_fA, M.sB_sB]
  ring

include hV hW

omit hsign in
/-- The shell is constant along alpha edges. -/
theorem shell_sA (d : M.Dart) : shell t e k (M.sA d) = shell t e k d := by
  obtain ⟨b1, b2, -⟩ := hs.isBand_row hU hV
  rw [← two_mul] at b1 b2
  rw [shell, Pi.add_apply, Pi.add_apply, row_sA hs.nice b1 b2,
    hs.nice.band_sA_tip hs.tip (hs.isBand_tip hW)]

omit hsign in
/-- The shell lies below every domain that contains it. -/
theorem shell_le (hA : ∀ d, v (M.sA d) = v d) (hB : ∀ d, v (M.sB d) = v d) (h0 : ∀ d, 0 ≤ v d)
    (h1 : ∀ i, 1 ≤ i → i ≤ 2 * k + 1 → 1 ≤ v ((turn M ^ i) (back k (M.sB t))))
    (h2 : ∀ i, 1 ≤ i → i ≤ 2 * k + 1 → 1 ≤ v ((turn M ^ i) (back k (M.fB e)))) (d : M.Dart) :
    shell t e k d ≤ v d := by
  obtain ⟨b1, b2, b3⟩ := hs.isBand_row hU hV
  rw [← two_mul] at b1 b2
  have h3 := row_le hs.nice b1 b2 (b3 ▸ hs.beta_back) hA hB h0 h1 d
  have h4 := (hs.isBand_tip hW).band_le hB h0 h2 d
  rw [shell, Pi.add_apply]
  rw [row, Pi.add_apply, b3] at h3 ⊢
  by_cases h : C.beta d = C.beta (back k (M.sB t))
  · have h5 : C.beta (M.fB (back k e)) = C.beta (back k e) := C.beta_fB _
    rw [band_eq_zero_of_beta (C := C) (a := back k (M.fB e))
      (by rw [back_fB, h5, h]; exact hs.beta_back.symm), add_zero]
    exact h3
  · rw [band_eq_zero_of_beta (C := C) h, zero_add] at h3 ⊢
    rw [back_fB] at h4 ⊢
    rcases band_eq_zero_or (back k e) d (2 * k + 1) (2 * k + 1) with h6 | h6 <;> rw [h6] <;> omega

/-- **The shell is a domain**, if the generators have no points on the circle inside it. -/
theorem shell_mem (hXY : Differ X Y [(turn M ^ k) (M.sB t)] [(turn M ^ k) t])
    (hq : ∀ i ≤ k, (turn M ^ i) e ∉ X ∧ (turn M ^ i) (M.sB e) ∉ X) (hX : IsTuple C X)
    (hY : IsTuple C Y) {σ : Type} {z : σ → M.Dart} (hz : ∀ j, z j ∉ C.free) :
    shell t e k ∈ rigid C.free z 0 4 X Y ∧ shell t e k t ≠ 0 := by
  obtain ⟨b1, b2, b3⟩ := hs.isBand_row hU hV
  rw [← two_mul] at b1 b2
  have b4 := hs.isBand_tip hW
  have hc : crossing (back k (M.sB t)) = crossing ((turn M ^ k) t) := by
    rw [back, crossing_fA, M.sB_sB]
  have hne : (turn M ^ k) (M.sB t) ∉ crossing ((turn M ^ k) t) := by
    have := b1.notMem_crossing (by omega)
    rwa [turn_pow_back_tip, hc] at this
  have hA := hXY.mem (x := (turn M ^ k) (M.sB t)) (by simp) (by simpa using hne)
  have hB := hXY.symm.mem (x := (turn M ^ k) t) (by simp)
    (by simpa using fun h => hne (mem_crossing_comm.1 h))
  -- no points on the circle inside the shell
  have hq' : ∀ i ≤ 2 * k + 1, (turn M ^ i) (back k e) ∉ X := fun i hi => by
    rcases le_or_gt (k + 1) i with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [turn_pow_back]
      exact (hq j (by omega)).1
    · rw [turn_pow_back_of_le (by omega)]
      exact fun h' => (hq (k - i) (by omega)).2 (by simpa using hX.fA_mem _ h')
  have hqY : ∀ x, C.beta x = C.beta e → x ∉ X → x ∉ Y := fun x hx h h' => by
    have h2 := hXY x
    rw [pts_eq_zero, pts_eq_zero, Set.indicator_of_notMem h, Set.indicator_of_mem h'] at h2
    · simp at h2
    · simpa using notMem_crossing_of_beta (C := C)
        (by rw [hx, beta_turn_pow, C.beta_sB]; exact hs.beta_ne.symm)
    · simpa using notMem_crossing_of_beta (C := C)
        (by rw [hx, beta_turn_pow]; exact hs.beta_ne.symm)
  have hbe : ∀ i : ℕ, C.beta ((turn M ^ i) (back k e)) = C.beta e := fun i => by
    rw [beta_turn_pow, back, C.beta_fA, beta_turn_pow, C.beta_sB]
  have hfB : ∀ i : ℕ, (turn M ^ i) (back k (M.fB e)) = M.fB ((turn M ^ i) (back k e)) := fun i => by
    have := fB_turn_zpow i (back k e)
    rw [zpow_natCast] at this
    rw [back_fB, this]
  have h0 : ∀ d, (M.marked d ∨ d ∉ C.free) → shell t e k d = 0 := fun d hd => by
    rw [shell, Pi.add_apply, row, Pi.add_apply, b1.eq_zero hd, b2.eq_zero hd, b4.eq_zero hd]
    rfl
  have hsum : ∀ {Z}, IsTuple C Z → (∀ i ≤ 2 * k + 1, (turn M ^ i) (back k e) ∉ Z) →
      dartSum Z (band (M.sA (back k (M.sB t))) (2 * k + 1)) = 0 ∧
        dartSum Z (band (back k (M.fB e)) (2 * k + 1)) = 0 := fun hZ h => by
    refine ⟨dartSum_band_eq_zero hZ.fA_mem (by rwa [b3]), dartSum_band_eq_zero hZ.fA_mem
      fun i hi h' => h i hi ?_⟩
    rw [hfB] at h'
    simpa using hZ.fB_mem _ h'
  refine ⟨⟨⟨hs.shell_sA hU hV hW, fun d => ?_, fun d hd => h0 d (.inl hd), fun d =>
    add_nonneg (row_nonneg _) (band_nonneg _ _ _), fun d _ => ?_⟩, fun j => h0 _ (.inr (hz j)), ?_⟩,
    ?_⟩
  · rw [shell, Pi.add_apply, Pi.add_apply, row_sB, band_sB]
  · rw [hs.cornerSum_shell hsign hU hV]
    linear_combination (dartSign d) * (hXY d).symm
  · rw [weight, shell, dartSum_add, dartSum_add, dartSum_add,
      dartSum_bigonDarts_row hs.nice b1 b2 (b3 ▸ hs.beta_back),
      hs.nice.dartSum_bigonDarts_tip hs.tip b4, row, dartSum_add, dartSum_add,
      b1.dartSum_end hX (by omega) (by rw [turn_pow_back_tip]; exact hA.1),
      b1.dartSum_start hY (by omega) (hY.crossing_subset hB.1 (hc ▸ self_mem_crossing _)),
      (hsum hX hq').1, (hsum hX hq').2, (hsum hY fun i hi => hqY _ (hbe i) (hq' i hi)).1,
      (hsum hY fun i hi => hqY _ (hbe i) (hq' i hi)).2]
    norm_num
  · have h1 := one_le_band (a := back k (M.sB t)) (n := 2 * k + 1) (i := 0 + (k + 1)) (by omega)
      (by omega)
    rw [turn_pow_back, pow_zero, Equiv.Perm.one_apply, band_sB] at h1
    have h2 := band_nonneg (M.sA (back k (M.sB t))) (2 * k + 1) t
    have h3 := band_nonneg (back k (M.fB e)) (2 * k + 1) t
    rw [shell, Pi.add_apply, row, Pi.add_apply]
    omega

end Shell

end IsTipSite

/-- **The domains that contain the square.** -/
theorem IsTipSite.exists_row_or_shell (hs : IsTipSite C t e) (hsign : dartSign e = -1)
    (hv : IsDomain C.free X Y v) (hX : IsTuple C X) (hY : IsTuple C Y) (hw : weight X Y v ≤ 4)
    (ht : v t ≠ 0) : weight X Y v = 4 ∧ ∃ k l : ℕ,
    (∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t))) ∧ (∀ i ≤ l, ¬ M.marked ((turn M ^ i) t)) ∧
      (Differ X Y [(turn M ^ k) (M.sB t), (turn M ^ l) (M.sB e)]
          [(turn M ^ l) t, (turn M ^ k) e] ∧ v = row (back l (M.sB t)) (k + l + 1) ∨
        k = l ∧ (∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.fB e))) ∧
          Differ X Y [(turn M ^ k) (M.sB t)] [(turn M ^ k) t] ∧
          (∀ i ≤ k, (turn M ^ i) e ∉ X ∧ (turn M ^ i) (M.sB e) ∉ X) ∧
          v = shell t e k) := by
  have hnn := hv.nonneg
  have hst := hs.dartSign_sB_src hsign
  have h0 : v (M.fB (M.sB t)) = 0 := by
    rw [← M.sB_fB, hv.sB, hv.marked _ hs.marked_beyond]
  have h1 : v (M.fB (M.sB t)) < v (M.sB t) := by
    have := hnn t
    rw [h0, hv.sB]
    omega
  obtain ⟨k, l, hk, hl, hA, hB⟩ := hv.exists_ends hX hY hw hst h1 hs.marked_side_src hs.free_src
  rw [M.sB_sB] at hl hB
  have hpos : ∀ d, v d = v (M.fB d) + 1 → v d ≠ 0 := fun d h => by
    have := hnn (M.fB d)
    omega
  have hU : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.sB t)) := fun i hi h =>
    hpos _ (hk i hi) (hv.marked _ h)
  have hV : ∀ i ≤ l, ¬ M.marked ((turn M ^ i) t) := fun i hi h => hpos _ (hl i hi) (hv.marked _ h)
  have hve : v e = 1 := by
    have := hk 0 (Nat.zero_le k)
    rw [pow_zero, Equiv.Perm.one_apply, h0, zero_add] at this
    rw [hs.eq_sA, hv.sA, this]
  obtain ⟨b1, b2, b3⟩ := hs.isBand_row hU hV
  by_cases hT : v (M.fB e) = 0
  · -- a row of squares
    have hq1 : dartSign (M.sB e) = 1 := by rw [dartSign_sB, hsign, neg_neg]
    have hq2 : v (M.fB (M.sB e)) < v (M.sB e) := by
      rw [← M.sB_fB, hv.sB, hv.sB, hT, hve]
      exact zero_lt_one
    obtain ⟨l', k', hl', hk', hA', hB'⟩ := hv.exists_ends hX hY hw hq1 hq2
      ((exists_marked_pow hs.marked_side).2.imp' (↑) fun i hi => by rwa [zpow_natCast])
      fun b hb i _ => hs.free _ (by
        rw [beta_turn_pow]
        rcases hb with rfl | rfl <;> simp [C.beta_sB])
    rw [M.sB_sB] at hk' hB'
    have hp : ∀ x ∈ [(turn M ^ k) (M.sB t), (turn M ^ l') (M.sB e)], x ∈ X \ Y := by
      simp only [List.forall_mem_cons]
      exact ⟨hA, hA', by simp⟩
    have hq : ∀ x ∈ [(turn M ^ l) t, (turn M ^ k') e], x ∈ Y \ X := by
      simp only [List.forall_mem_cons]
      exact ⟨hB, hB', by simp⟩
    have hp' : [(turn M ^ k) (M.sB t), (turn M ^ l') (M.sB e)].Pairwise
        fun x y => y ∉ crossing x := by
      simpa using notMem_crossing_of_beta (C := C)
        (by simpa [beta_turn_pow, C.beta_sB] using hs.beta_ne.symm)
    have hq' : [(turn M ^ l) t, (turn M ^ k') e].Pairwise fun x y => y ∉ crossing x := by
      simpa using notMem_crossing_of_beta (C := C) (by simpa [beta_turn_pow] using hs.beta_ne.symm)
    have hb4 : 4 ≤ dartSum (bigonDarts M) v +
        [(turn M ^ k) (M.sB t), (turn M ^ l') (M.sB e)].length +
          [(turn M ^ l) t, (turn M ^ k') e].length := by
      have := dartSum_nonneg hnn (bigonDarts M)
      simp only [List.length_cons, List.length_nil]
      omega
    obtain ⟨hw4, hp1, hq1, -⟩ := hv.points_of_weight hX hY hw hp hq hp' hq' hb4
    have hXY := hv.differ hX hY hw hp hq hp' hq' hb4
    simp only [List.forall_mem_cons] at hp1 hq1
    have hkk : k = k' := by
      refine hv.eq_of_stretch hs.nice (a := M.sB t) (fun i hi => hpos _ (hk i hi))
        (hv.turn_pow_succ_eq_zero hp1.1 (hk k le_rfl)) (fun i hi => ?_) ?_
      · rw [← hs.eq_sA]
        exact hpos _ (hk' i hi)
      · rw [← hs.eq_sA]
        exact hv.turn_pow_succ_eq_zero hq1.2.1 (hk' k' le_rfl)
    have hll : l = l' := by
      refine hv.eq_of_stretch hs.nice (a := t) (fun i hi => hpos _ (hl i hi))
        (hv.turn_pow_succ_eq_zero hq1.1 (hl l le_rfl)) (fun i hi => ?_) ?_
      · rw [hs.sA_eq]
        exact hpos _ (hl' i hi)
      · rw [hs.sA_eq]
        exact hv.turn_pow_succ_eq_zero hp1.2.1 (hl' l' le_rfl)
    subst hkk hll
    refine ⟨hw4, k, l, hU, hV, .inl ⟨hXY, IsDomain.eq_row hs.nice b1 b2 (b3 ▸ hs.beta_back)
      (by rw [dartSign_back, hst]) (hs.differ_row hU hV hXY) hv
      (hv.one_le_back (fun i hi => hpos _ (hk i hi)) fun i hi => ?_)⟩⟩
    rw [M.sB_sB]
    exact hpos _ (hl i hi)
  · -- squares on both sides of the tip and a row beyond them
    have hT1 := hv.two_mul_le_bigonDarts hs.tip
    have hT0 : 1 ≤ v (M.fB e) := by
      have := hnn (M.fB e)
      omega
    have hb4 : 4 ≤ dartSum (bigonDarts M) v + [(turn M ^ k) (M.sB t)].length +
        [(turn M ^ l) t].length := by
      simp only [List.length_singleton]
      omega
    obtain ⟨hw4, hA1, hB1, hXo, hYo⟩ := hv.points_of_weight hX hY hw (p := [(turn M ^ k) (M.sB t)])
      (q := [(turn M ^ l) t]) (by simpa using hA) (by simpa using hB) (by simp) (by simp) hb4
    have hXY := hv.differ hX hY hw (p := [(turn M ^ k) (M.sB t)])
      (q := [(turn M ^ l) t]) (by simpa using hA) (by simpa using hB) (by simp) (by simp) hb4
    simp only [List.forall_mem_singleton] at hA1 hB1 hXo hYo
    have hTe : v (M.fB e) = 1 := by
      have h1 := sum_around_le hnn [(turn M ^ k) (M.sB t)] X
        (by simpa using hX.crossing_subset hA.1) (by simp)
      have h2 := sum_around_le hnn [(turn M ^ l) t] Y
        (by simpa using hY.crossing_subset hB.1) (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_singleton, hA1, hB1] at h1 h2
      unfold weight at hw4
      omega
    -- the points on the circle are common
    have hcom : ∀ x, C.beta x = C.beta e → (x ∈ X ↔ x ∈ Y) ∧ (x ∈ X → around v x = 0) :=
      fun x hx => by
        have h1 : x ∉ crossing ((turn M ^ k) (M.sB t)) := notMem_crossing_of_beta (C := C) (by
          rw [hx, beta_turn_pow, C.beta_sB]
          exact hs.beta_ne.symm)
        have h2 : x ∉ crossing ((turn M ^ l) t) := notMem_crossing_of_beta (C := C) (by
          rw [hx, beta_turn_pow]
          exact hs.beta_ne.symm)
        exact ⟨⟨fun h => (hXo x h h1).1, fun h => (hYo x h h2).1⟩, fun h => (hXo x h h1).2⟩
    have hdrop : ∀ b, C.beta b = C.beta e → v b = v (M.fB b) → ∀ i : ℕ,
        v ((turn M ^ i) (M.fB b)) = v ((turn M ^ i) b) := fun b hb h i => by
      have h1 := hv.drop_turn_pow b i fun j _ =>
        ⟨hs.free _ (by rw [beta_turn_pow, hb]), (hcom _ (by rw [beta_turn_pow, hb])).1⟩
      have h2 := fB_turn_zpow i b
      rw [zpow_natCast] at h2
      rw [← h2]
      omega
    have hde := hdrop e rfl (by rw [hve, hTe])
    have hde' := hdrop (M.sB e) (C.beta_sB e) (by rw [← M.sB_fB, hv.sB, hv.sB, hve, hTe])
    have hse : ∀ i ≤ k + 1, v ((turn M ^ i) e) = v ((turn M ^ i) (M.sB t)) := fun i hi => by
      have := hv.turn_pow_sA hs.nice (a := M.sB t) hU hi
      rwa [← hs.eq_sA] at this
    have hse' : ∀ i ≤ l + 1, v ((turn M ^ i) (M.sB e)) = v ((turn M ^ i) t) := fun i hi => by
      have := hv.turn_pow_sA hs.nice (a := t) hV hi
      rwa [hs.sA_eq] at this
    have hW : ∀ i ≤ k, v ((turn M ^ i) (M.fB e)) ≠ 0 := fun i hi => by
      rw [hde, hse i (by omega)]
      exact hpos _ (hk i hi)
    have hW' : ∀ i ≤ l, v ((turn M ^ i) (M.fB (M.sB e))) ≠ 0 := fun i hi => by
      rw [hde', hse' i (by omega)]
      exact hpos _ (hl i hi)
    have hsT : M.sA (M.fB e) = M.fB (M.sB e) := by rw [hs.tip, M.sB_fB]
    have hkl : k = l := by
      refine hv.eq_of_stretch hs.nice (a := M.fB e) hW ?_ ?_ ?_
      · rw [hde, hse _ le_rfl]
        exact hv.turn_pow_succ_eq_zero hA1 (hk k le_rfl)
      · rwa [hsT]
      · rw [hsT, hde', hse' _ le_rfl]
        exact hv.turn_pow_succ_eq_zero hB1 (hl l le_rfl)
    subst hkl
    have hW0 : ∀ i ≤ k, ¬ M.marked ((turn M ^ i) (M.fB e)) := fun i hi h =>
      hW i hi (hv.marked _ h)
    have hout : ∀ x, C.beta x = C.beta e → v x ≠ 0 → x ∉ X := fun x hx h h' => by
      have h1 := (hcom x hx).2 h'
      have := hnn x
      have := hnn (M.fA x)
      have := hnn (M.fB x)
      have := hnn (M.fA (M.fB x))
      unfold around at h1
      omega
    refine ⟨hw4, k, k, hU, hV, .inr ⟨rfl, hW0, hXY, fun i hi =>
      ⟨hout _ (beta_turn_pow _ _ _) ?_, hout _ (by rw [beta_turn_pow, C.beta_sB]) ?_⟩,
      hv.eq_of_le hs.nice.eq_zero (hs.shell_sA hU hV hW0) (fun d => ?_) (fun d hd => ?_) (fun d =>
        add_nonneg (row_nonneg _) (band_nonneg _ _ _))
        (hs.shell_le hU hV hW0 hv.sA hv.sB hnn ?_ ?_)⟩⟩
    · rw [hse i (by omega)]
      exact hpos _ (hk i hi)
    · rw [hse' i (by omega)]
      exact hpos _ (hl i hi)
    · rw [shell, Pi.add_apply, Pi.add_apply, row_sB, band_sB]
    · rw [hs.cornerSum_shell hsign hU hV, hv.corner d hd]
      linear_combination (dartSign d) * (hXY d).symm
    · rw [two_mul]
      exact hv.one_le_back (fun i hi => hpos _ (hk i hi)) fun i hi => by
        rw [M.sB_sB]
        exact hpos _ (hl i hi)
    · rw [two_mul]
      refine hv.one_le_back hW fun i hi => ?_
      rw [M.sB_fB]
      exact hW' i hi

end FurtherProofs.BorderedSlides
