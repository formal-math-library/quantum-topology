/-
Boundary paths of directions over constant strands.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Directions of arcs over constant strands

The boundary of a disc over constant strands runs along finitely many points of the plane.  At each
of them its direction turns, and it leaves for the next point in its direction.  If the arcs on one
side of each line cross the direction of the line at least as often forwards as backwards, then a
path that makes half a turn always turns to the same side.

## Main results

* `KnotContact.Thin.exists_strictMono_of_crossings`
-/

open Real Set Filter Topology

namespace KnotContact.Thin

variable {k n : ℕ}

/-- Summation by parts. -/
private theorem sum_mul_sub (s : Fin (k + 1) → ℤ) (N : Fin (k + 2) → ℤ) :
    ∑ i, s i * (N i.succ - N i.castSucc) = s (Fin.last k) * N (Fin.last (k + 1)) - s 0 * N 0 +
      ∑ j : Fin k, (s j.castSucc - s j.succ) * N j.succ.castSucc := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ fun i => s i * N i.castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]
  ring

/-- Quotients by `2 * π`. -/
private theorem floor_div_eq {t : ℝ} (N : ℤ) (h : 2 * π * N ≤ t) (h' : t < 2 * π * (N + 1)) :
    ⌊t / (2 * π)⌋ = N := by
  rw [Int.floor_eq_iff, le_div_iff₀' two_pi_pos, div_lt_iff₀' two_pi_pos]
  exact ⟨h, h'⟩

/-- **No corner is below the arcs next to it.** -/
private theorem le_of_sum_nonneg {β : Fin (k + 2) → ℝ} (h0 : β 0 = 0) (hπ : β (Fin.last _) = π)
    (hβ : ∀ j : Fin k, β j.succ.castSucc ∈ Ioo 0 π) {φ : ℝ} (hφ : φ ∈ Ioo 0 π)
    {H : Fin (k + 1) → ℝ} (hH : ∀ j : Fin k, ∃ l > 0,
      H j.castSucc - H j.succ = l * sin (β j.succ.castSucc - φ))
    (hs : ∀ h, 0 ≤ ∑ i, (if H i ≤ h then 1 else 0) *
      (⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋))
    {i j : Fin k} (hij : i.succ = j.castSucc) (hi : φ < β i.succ.castSucc) :
    φ ≤ β j.succ.castSucc := by
  have hN (t : ℝ) (ht : t ∈ Icc 0 π) : ⌊(t - φ) / (2 * π)⌋ = if t < φ then -1 else 0 := by
    split_ifs with h
    · exact floor_div_eq _ (by push_cast; linarith [ht.1, hφ.2]) (by push_cast; linarith)
    · exact floor_div_eq _ (by push_cast; linarith) (by push_cast; linarith [ht.2, hφ.1, pi_pos])
  have hup (q : Fin k) : β q.succ.castSucc < φ ↔ H q.castSucc < H q.succ := by
    obtain ⟨l, hl, h⟩ := hH q
    have h1 := hβ q
    constructor
    · intro h2
      have := mul_neg_of_pos_of_neg hl
        (sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 h2) (by linarith [h1.1, hφ.2]))
      linarith
    · intro h2
      by_contra! h3
      have := mul_nonneg hl.le
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h3) (by linarith [h1.2, hφ.1]))
      linarith
  by_contra! hj
  set s : Fin (k + 1) → ℤ := fun p => if H p ≤ H i.succ then 1 else 0
  have hs := hs (H i.succ)
  rw [sum_mul_sub s fun p => ⌊(β p - φ) / (2 * π)⌋, hπ, h0, hN π ⟨pi_pos.le, le_rfl⟩,
    hN 0 ⟨le_rfl, pi_pos.le⟩, if_neg hφ.2.not_gt, if_pos hφ.1] at hs
  have hs01 (p : Fin (k + 1)) : s p = 0 ∨ s p = 1 := by
    by_cases h : H p ≤ H i.succ <;> simp [s, h]
  set g : Fin k → ℤ := fun q => (s q.succ - s q.castSucc) * ⌊(β q.succ.castSucc - φ) / (2 * π)⌋
  have hg (q : Fin k) : 0 ≤ g q := by
    simp only [g, hN _ (Ioo_subset_Icc_self (hβ q))]
    split_ifs with h
    · have h1 := (hup q).1 h
      by_cases h2 : H q.succ ≤ H i.succ
      · simp [s, h2, h1.le.trans h2]
      · rcases hs01 q.castSucc with h3 | h3 <;> simp [show s q.succ = 0 from if_neg h2, h3]
    · simp
  have hg1 (q : Fin k) (h1 : H q.castSucc ≤ H i.succ) (h2 : H i.succ < H q.succ) : g q = 1 := by
    simp only [g, hN _ (Ioo_subset_Icc_self (hβ q)), if_pos ((hup q).2 (h1.trans_lt h2))]
    simp [s, h1, h2.not_ge]
  have hj1 : g j = 1 := hg1 j (by rw [hij]) (by rw [hij]; exact (hup j).1 hj)
  have hsum : ∑ q, g q ≤ s 0 := by
    have : ∑ q, g q = -∑ q : Fin k, (s q.castSucc - s q.succ) *
        ⌊(β q.succ.castSucc - φ) / (2 * π)⌋ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => by simp only [g]; ring
    linarith
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q < i, H q.castSucc ≤ H i.succ ∧ H i.succ < H q.succ := by
    by_contra! h
    have h0 : H 0 ≤ H i.succ := by
      by_contra h0
      have h1 := Finset.single_le_sum (fun p _ => hg p) (Finset.mem_univ j)
      rw [hj1] at h1
      exact (h1.trans hsum).not_gt (by simp [s, h0])
    have h1 (p : Fin (k + 1)) : p ≤ i.castSucc → H p ≤ H i.succ := by
      induction p using Fin.induction with
      | zero => exact fun _ => h0
      | succ q ih =>
        exact fun hq => h q (Fin.succ_le_castSucc_iff.1 hq) (ih (q.castSucc_lt_succ.le.trans hq))
    obtain ⟨l, hl, h2⟩ := hH i
    have h3 := mul_pos hl (sin_pos_of_pos_of_lt_pi (sub_pos.2 hi) (by linarith [(hβ i).2, hφ.1]))
    linarith [h1 _ le_rfl]
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, q}) fun p _ _ => hg p
  have hjq : j ≠ q := fun h => hq.not_ge
    (Fin.castSucc_le_castSucc_iff.1 (h ▸ hij ▸ i.castSucc_lt_succ.le))
  rw [Finset.sum_pair hjq, hj1, hg1 q hq1 hq2] at h3
  rcases hs01 0 with h4 | h4 <;> omega

/-- **All corners point up.** -/
private theorem mem_Ioo_of_sum_nonneg {β : Fin (k + 2) → ℝ} (h0 : β 0 = 0)
    (hπ : β (Fin.last _) = π) {ε : ℝ} (hε : ε ∈ Ioo 0 (π / 2)) {f : Fin (k + 1) → ℝ}
    (hf : ∀ j : Fin k, ∃ l > 0, f j.castSucc - f j.succ = l * sin (β j.succ.castSucc))
    (hβ : ∀ j : Fin k, sin (β j.succ.castSucc) ≠ 0 ∧ (sin (β j.succ.castSucc) < 0 →
      sin (β j.succ.castSucc + ε) < 0 ∧ sin (β j.succ.castSucc - ε) < 0))
    (hs : ∀ s : Fin (k + 1) → ℤ, (∀ i, s i = 0 ∨ s i = 1) → (∀ i j, f i ≤ f j → s j ≤ s i) →
      ∑ i, (1 - s i) * (⌊(β i.succ + ε) / (2 * π)⌋ - ⌊(β i.castSucc + ε) / (2 * π)⌋) ≤ 0 ∧
      ∑ i, s i * (⌊(β i.succ + (π - ε)) / (2 * π)⌋ - ⌊(β i.castSucc + (π - ε)) / (2 * π)⌋) ≤ 0)
    (j : Fin k) : β j.succ.castSucc ∈ Ioo 0 π := by
  set N₁ : ℝ → ℤ := fun t => ⌊(t + (π - ε)) / (2 * π)⌋ with hN₁
  set N₂ : ℝ → ℤ := fun t => ⌊(t + ε) / (2 * π)⌋ with hN₂
  have e (t : ℝ) (ht : t ∈ Icc 0 π) : N₁ t = 0 ∧ N₂ t = 0 := by
    constructor <;> refine floor_div_eq _ ?_ ?_ <;> push_cast <;>
      linarith [ht.1, ht.2, hε.1, hε.2, pi_pos]
  obtain ⟨e1, e2⟩ := e 0 ⟨le_rfl, pi_pos.le⟩
  obtain ⟨e3, e4⟩ := e π ⟨pi_pos.le, le_rfl⟩
  replace hs (s : Fin (k + 1) → ℤ) (h : ∀ i, s i = 0 ∨ s i = 1)
      (h' : ∀ i j, f i ≤ f j → s j ≤ s i) :
      0 ≤ ∑ j : Fin k, (s j.castSucc - s j.succ) * N₂ (β j.succ.castSucc) ∧
      ∑ j : Fin k, (s j.castSucc - s j.succ) * N₁ (β j.succ.castSucc) ≤ 0 := by
    have h1 := hs s h h'
    rw [sum_mul_sub (fun i => 1 - s i) fun p => N₂ (β p), sum_mul_sub s fun p => N₁ (β p), h0, hπ,
      e1, e2, e3, e4] at h1
    refine ⟨?_, by simpa using h1.2⟩
    rw [← neg_nonpos, ← Finset.sum_neg_distrib]
    simpa [← neg_mul] using h1.1
  have key (q : Fin k) :
      (sin (β q.succ.castSucc) < 0 → N₂ (β q.succ.castSucc) = N₁ (β q.succ.castSucc) - 1) ∧
      (0 < sin (β q.succ.castSucc) → N₂ (β q.succ.castSucc) = N₁ (β q.succ.castSucc) ∧
        β q.succ.castSucc - N₁ (β q.succ.castSucc) * (2 * π) ∈ Ioo 0 π) := by
    obtain ⟨h0, hneg⟩ := hβ q
    set t := β q.succ.castSucc
    set θ := t - N₁ t * (2 * π) with hθ
    have h1 : N₁ t * (2 * π) ≤ t + (π - ε) := (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
    have h2 : t + (π - ε) < (N₁ t + 1) * (2 * π) :=
      (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one _)
    have h3 : sin θ = sin t := sin_sub_int_mul_two_pi t (N₁ t)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h4 : sin (θ + ε) < 0 := by
        rw [hθ, sub_add_eq_add_sub, sin_sub_int_mul_two_pi]
        exact (hneg h).1
      have h5 : sin (θ - ε) < 0 := by
        rw [hθ, sub_right_comm, sin_sub_int_mul_two_pi]
        exact (hneg h).2
      have h6 : θ < 0 := by
        by_contra! h6
        rcases le_or_gt θ π with h7 | h7
        · exact (h3 ▸ h).not_ge (sin_nonneg_of_nonneg_of_le_pi h6 h7)
        · exact h5.not_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith [hε.2]) (by linarith))
      have h7 : θ + ε < 0 := by
        by_contra! h7
        exact h4.not_ge (sin_nonneg_of_nonneg_of_le_pi h7 (by linarith [hε.2]))
      refine floor_div_eq _ ?_ ?_ <;> push_cast <;> linarith [hε.1]
    · have h4 : 0 < θ := by
        by_contra! h4
        exact (h3 ▸ h).not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h4 (by linarith [hε.1]))
      have h5 : θ < π := by
        by_contra! h5
        have := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h5) (by linarith [hε.2])
        rw [sin_sub_pi] at this
        linarith
      exact ⟨floor_div_eq _ (by linarith [hε.1]) (by linarith [hε.2]), h4, h5⟩
  have hup (q : Fin k) : 0 < sin (β q.succ.castSucc) := by
    refine (hβ q).1.lt_or_gt.resolve_left fun hq => ?_
    have hlt (p : Fin k) (hp : sin (β p.succ.castSucc) < 0) : f p.castSucc < f p.succ := by
      obtain ⟨l, hl, h⟩ := hf p
      linarith [mul_neg_of_pos_of_neg hl hp]
    obtain ⟨h1, h2⟩ := hs (fun i => if f i < f q.succ then 1 else 0)
      (fun i => by by_cases h : f i < f q.succ <;> simp [h]) fun i j hij => by
        split_ifs with h1 h2 <;> first | omega | exact absurd (hij.trans_lt h1) h2
    have h3 := Finset.single_le_sum (f := fun p : Fin k =>
      ((if f p.castSucc < f q.succ then 1 else 0) - (if f p.succ < f q.succ then 1 else 0) : ℤ) *
        (N₁ (β p.succ.castSucc) - N₂ (β p.succ.castSucc))) (fun p _ => ?_) (Finset.mem_univ q)
    · simp only [mul_sub _ (N₁ _), Finset.sum_sub_distrib, if_pos (hlt q hq), lt_self_iff_false,
        if_false, (key q).1 hq] at h3
      linarith
    · rcases (hβ p).1.lt_or_gt with h | h
      · rw [(key p).1 h, sub_sub_cancel, mul_one]
        by_cases h4 : f p.succ < f q.succ
        · simp [h4, (hlt p h).trans h4]
        · split_ifs <;> simp
      · rw [((key p).2 h).1, sub_self, mul_zero]
  have hanti : StrictAnti f := Fin.strictAnti_iff_succ_lt.2 fun q => by
    obtain ⟨l, hl, h⟩ := hf q
    linarith [mul_pos hl (hup q)]
  obtain ⟨h1, h2⟩ := hs (fun i => if j.succ ≤ i then 1 else 0)
    (fun i => by by_cases h : j.succ ≤ i <;> simp [h]) fun i i' hi => by
      have := hanti.le_iff_ge.1 hi
      split_ifs <;> omega
  have h3 (M : Fin k → ℤ) : ∑ q : Fin k, ((if j.succ ≤ q.castSucc then 1 else 0) -
      (if j.succ ≤ q.succ then 1 else 0)) * M q = -M j := by
    rw [Finset.sum_eq_single j (fun q _ hq => ?_) (by simp)]
    · simp
    · rcases hq.lt_or_gt with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]
  rw [h3] at h1 h2
  have h4 := (key j).2 (hup j)
  have h5 : N₁ (β j.succ.castSucc) = 0 := by linarith [h4.1]
  rw [h5, Int.cast_zero, zero_mul, sub_zero] at h4
  exact h4.2

/-- Rotation of a multiple of a direction. -/
private theorem im_smul_exp (l β φ : ℝ) :
    (l * Complex.exp (β * Complex.I) * Complex.exp (-φ * Complex.I)).im = l * sin (β - φ) := by
  rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Directions that are transversal to finitely many vectors are dense. -/
private theorem exists_transversal {x : Fin n → ℂ} (hx : Function.Injective x) {a b : ℝ}
    (hab : a < b) : ∃ φ ∈ Ioo a b, sin φ ≠ 0 ∧
      ∀ i j, i ≠ j → ((x i - x j) * Complex.exp (-φ * Complex.I)).im ≠ 0 := by
  have h (θ : ℝ) : {φ | sin (θ - φ) = 0}.Countable := by
    refine (countable_range fun n : ℤ => θ - n * π).mono fun φ hφ => ?_
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hφ
    exact ⟨n, by simp [hn]⟩
  obtain ⟨φ, h1, h2⟩ := (((h 0).union (countable_iUnion fun i => countable_iUnion fun j =>
    h (x i - x j).arg)).dense_compl ℝ).exists_between hab
  simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at h1
  refine ⟨φ, h2, by simpa using h1.1, fun i j hij => ?_⟩
  rw [← Complex.norm_mul_exp_arg_mul_I (x i - x j), im_smul_exp]
  exact mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hx.ne hij))) (h1.2 i j)

/-- Paths from `0` to `π`. -/
private theorem exists_strictMono {x : Fin n → ℂ} (hx : Function.Injective fun i => (x i).im)
    (hl : ∀ i j l, i ≠ j → j ≠ l → l ≠ i → ((x j - x i) * star (x l - x i)).im ≠ 0) :
    ∃ η > 0, ∀ {k : ℕ} (c : Fin (k + 1) → Fin n) (β : Fin (k + 2) → ℝ), β 0 = 0 →
      β (Fin.last _) = π → (∀ i : Fin k, ∃ l : ℝ, 0 < l ∧
        x (c i.castSucc) - x (c i.succ) = l * Complex.exp (β i.succ.castSucc * Complex.I)) →
      (∀ φ, η ≤ |sin φ| →
        (∀ i j, i ≠ j → η ≤ |((x i - x j) * Complex.exp (-φ * Complex.I)).im|) →
        ∀ s : Fin (k + 1) → ℤ, (∀ i, s i = 0 ∨ s i = 1) →
          (∀ i j, (x (c i) * Complex.exp (-φ * Complex.I)).im ≤
            (x (c j) * Complex.exp (-φ * Complex.I)).im → s j ≤ s i) →
          (0 < sin φ → 0 ≤ ∑ i, s i *
            (⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋)) ∧
          (sin φ < 0 → ∑ i, (1 - s i) *
            (⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋) ≤ 0)) →
      StrictMono β := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, ε ∈ Ioo 0 (π / 2) ∧ ∀ i j, (x i).im < (x j).im →
      ((x i - x j) * Complex.exp (-(-ε : ℝ) * Complex.I)).im < 0 ∧
      0 < ((x i - x j) * Complex.exp (-(-(π - ε) : ℝ) * Complex.I)).im := by
    have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, (x i).im < (x j).im →
        ((x i - x j) * Complex.exp (-(-ε : ℝ) * Complex.I)).im < 0 ∧
        0 < ((x i - x j) * Complex.exp (-(-(π - ε) : ℝ) * Complex.I)).im := by
      refine eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_imp_distrib_left.2 fun h => (Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds
      · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h)
      · exact ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simpa using h)
    obtain ⟨ε, h1, h2⟩ := (h.and (Ioo_mem_nhdsGT (half_pos pi_pos))).exists
    exact ⟨ε, h2, h1⟩
  have hinj : Function.Injective x := fun i j h => hx (congrArg Complex.im h)
  have hψ (z w : Fin n × Fin n) : ∃ φ : ℝ, (sin φ ≠ 0 ∧
      ∀ i j, i ≠ j → ((x i - x j) * Complex.exp (-φ * Complex.I)).im ≠ 0) ∧
      ((x z.1 - x z.2).arg < (x w.1 - x w.2).arg →
        φ ∈ Ioo (x z.1 - x z.2).arg (x w.1 - x w.2).arg) := by
    by_cases h : (x z.1 - x z.2).arg < (x w.1 - x w.2).arg
    · obtain ⟨φ, h1, h2⟩ := exists_transversal hinj h
      exact ⟨φ, h2, fun _ => h1⟩
    · obtain ⟨φ, h1, h2⟩ := exists_transversal hinj zero_lt_one
      exact ⟨φ, h2, fun h' => absurd h' h⟩
  choose ψ hψ hψ' using hψ
  have hη (φ : ℝ) (h : sin φ ≠ 0 ∧
      ∀ i j, i ≠ j → ((x i - x j) * Complex.exp (-φ * Complex.I)).im ≠ 0) :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ |sin φ| ∧
        ∀ i j, i ≠ j → η ≤ |((x i - x j) * Complex.exp (-φ * Complex.I)).im| := by
    refine ((eventually_le_nhds (abs_pos.2 h.1)).and (eventually_all.2 fun i =>
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_)).filter_mono
        nhdsWithin_le_nhds
    exact eventually_le_nhds (abs_pos.2 (h.2 i j hij))
  have hs1 : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, pi_pos])
  have hne (i j : Fin n) (hij : i ≠ j) :
      ((x i - x j) * Complex.exp (-(-ε : ℝ) * Complex.I)).im ≠ 0 ∧
      ((x i - x j) * Complex.exp (-(-(π - ε) : ℝ) * Complex.I)).im ≠ 0 := by
    rcases (hx.ne hij).lt_or_gt with h | h
    · exact ⟨(hε' i j h).1.ne, (hε' i j h).2.ne'⟩
    · have hswap (e : ℂ) : ((x i - x j) * e).im = -((x j - x i) * e).im := by
        rw [← neg_sub, neg_mul, Complex.neg_im]
      rw [hswap, hswap, neg_ne_zero, neg_ne_zero]
      exact ⟨(hε' j i h).1.ne, (hε' j i h).2.ne'⟩
  obtain ⟨η, ⟨⟨h2, h1⟩, h3⟩, hη0⟩ := ((((hη (-ε)
    ⟨by simpa using hs1.ne', fun i j h => (hne i j h).1⟩).and (hη (-(π - ε))
    ⟨by simpa using hs1.ne', fun i j h => (hne i j h).2⟩)).and (eventually_all.2 fun z =>
      eventually_all.2 fun w => hη _ (hψ z w))).and self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun {k} c β h0 hπ hc hs => ?_⟩
  set f : Fin (k + 1) → ℝ := fun i => (x (c i)).im
  have hf (q : Fin k) : ∃ l > 0, f q.castSucc - f q.succ = l * sin (β q.succ.castSucc) := by
    obtain ⟨l, hl, h⟩ := hc q
    refine ⟨l, hl, ?_⟩
    have := im_smul_exp l (β q.succ.castSucc) 0
    rw [← h] at this
    simpa [f] using this
  have hβ (q : Fin k) : sin (β q.succ.castSucc) ≠ 0 ∧ (sin (β q.succ.castSucc) < 0 →
      sin (β q.succ.castSucc + ε) < 0 ∧ sin (β q.succ.castSucc - ε) < 0) := by
    obtain ⟨l, hl, h⟩ := hc q
    obtain ⟨l', hl', h'⟩ := hf q
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, mul_zero, sub_eq_zero] at h'
      rw [hx h', sub_self] at h
      exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') (Complex.exp_ne_zero _)) h.symm
    · have h1 := hε' _ _ (sub_neg.1 (h'.trans_lt (mul_neg_of_pos_of_neg hl' h0)))
      rw [h, im_smul_exp, im_smul_exp, sub_neg_eq_add, sub_neg_eq_add, add_sub_left_comm,
        add_comm π, sin_add_pi, mul_neg, neg_pos] at h1
      exact ⟨neg_of_mul_neg_right h1.1 hl.le, neg_of_mul_neg_right h1.2 hl.le⟩
  have hmem := mem_Ioo_of_sum_nonneg h0 hπ hε hf hβ fun s h4 h5 => by
    have h6 := (hs (-ε) h2.1 h2.2 s h4 fun i j hij => h5 _ _ <| by
      by_contra! h
      have := (hε' _ _ h).1
      rw [sub_mul, Complex.sub_im] at this
      linarith).2 (by simpa using hs1)
    have h7 := (hs (-(π - ε)) h1.1 h1.2 (fun i => 1 - s i) (fun i => by have := h4 i; omega)
      fun i j hij => sub_le_sub_left (h5 _ _ <| by
        by_contra! h
        have := (hε' _ _ h).2
        rw [sub_mul, Complex.sub_im] at this
        linarith) _).2 (by simpa using hs1)
    simp only [sub_neg_eq_add, sub_sub_cancel] at h6 h7
    exact ⟨h6, h7⟩
  have hanti : StrictAnti f := Fin.strictAnti_iff_succ_lt.2 fun q => by
    obtain ⟨l, hl, h⟩ := hf q
    linarith [mul_pos hl (sin_pos_of_mem_Ioo (hmem q))]
  have harg (q : Fin k) : (x (c q.castSucc) - x (c q.succ)).arg = β q.succ.castSucc := by
    obtain ⟨l, hl, h⟩ := hc q
    rw [h, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hl
      ⟨by linarith [(hmem q).1, pi_pos], (hmem q).2.le⟩]
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j', rfl⟩ | rfl
  · rw [Fin.succ_castSucc]
    rcases Fin.eq_zero_or_eq_succ j'.castSucc with hj | ⟨j, hj⟩
    · rw [hj, Fin.castSucc_zero, h0]
      exact (hmem j').1
    · rw [hj]
      by_contra! h
      rcases h.eq_or_lt with h | h
      · obtain ⟨l, hl0, h4⟩ := hc j
        obtain ⟨l', hl0', h5⟩ := hc j'
        have hinj' : Function.Injective c := fun i i' hi => hanti.injective (by simp [f, hi])
        refine hl (c j.succ) (c j.castSucc) (c j'.succ) (hinj'.ne j.castSucc_lt_succ.ne')
          (hinj'.ne ?_) (hinj'.ne ?_) ?_
        · exact (j.castSucc_lt_succ.trans (hj ▸ j'.castSucc_lt_succ)).ne
        · exact (hj ▸ j'.castSucc_lt_succ).ne'
        · rw [h4, ← neg_sub, ← hj, h5, hj, h, star_neg, mul_neg, Complex.neg_im, star_mul',
            Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, Complex.mul_conj,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im, neg_zero]
      · have hφ := hψ' (c j'.castSucc, c j'.succ) (c j.castSucc, c j.succ) (by simpa [harg] using h)
        have hg := h3 (c j'.castSucc, c j'.succ) (c j.castSucc, c j.succ)
        set φ := ψ (c j'.castSucc, c j'.succ) (c j.castSucc, c j.succ)
        simp only [harg] at hφ
        have hφ0 : φ ∈ Ioo 0 π := ⟨(hmem j').1.trans hφ.1, hφ.2.trans (hmem j).2⟩
        refine hφ.1.not_ge (le_of_sum_nonneg h0 hπ hmem hφ0
          (H := fun i => (x (c i) * Complex.exp (-φ * Complex.I)).im) (fun q => ?_)
          (fun h => (hs φ hg.1 hg.2 _ (fun i => (ite_eq_or_eq _ _ _).symm) fun i i' hi => ?_).1
            (sin_pos_of_mem_Ioo hφ0)) hj.symm hφ.2)
        · obtain ⟨l, hl, h⟩ := hc q
          exact ⟨l, hl, by rw [← Complex.sub_im, ← sub_mul, h, im_smul_exp]⟩
        · split_ifs with h1 h2 <;> first | omega | exact absurd (hi.trans h1) h2
  · rw [Fin.succ_last, hπ]
    rcases Fin.eq_zero_or_eq_succ (Fin.last k) with hj | ⟨j, hj⟩
    · rw [hj, Fin.castSucc_zero, h0]
      exact pi_pos
    · rw [hj]
      exact (hmem j).2

/-- Sets below a point of a finite linear order. -/
private theorem exists_lt_iff (H : Fin (k + 1) → ℝ) {s : Fin (k + 1) → ℤ}
    (hs : ∀ i, s i = 0 ∨ s i = 1) (h : ∀ i j, H i ≤ H j → s j ≤ s i) :
    ∃ t, ∀ i, s i = if H i < t then 1 else 0 := by
  rcases (Finset.univ.filter fun i => s i = 0).eq_empty_or_nonempty with h0 | h0
  · obtain ⟨m, hm⟩ := Finite.exists_max H
    refine ⟨H m + 1, fun i => ?_⟩
    rw [if_pos ((hm i).trans_lt (lt_add_one _))]
    exact (hs i).resolve_left (Finset.filter_eq_empty_iff.1 h0 (Finset.mem_univ i))
  · obtain ⟨m, hm, hm'⟩ := Finset.exists_min_image _ H h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hm'
    refine ⟨H m, fun i => ?_⟩
    split_ifs with hi
    · exact (hs i).resolve_left fun h1 => (hm' i h1).not_gt hi
    · have := h m i (not_lt.1 hi)
      have := hs i
      omega

/-- **Half turns go straight on.**  A path of directions starts at `0` and ends at `π` or `-π`.  At
its corners it jumps from one of the points `x i` to another one, in the direction of the
difference.  For each direction transversal to all differences and each line in it, the arcs at the
points on one side of the line cross the direction at least as often forwards as backwards.  Then
the path does not turn back. -/
theorem exists_strictMono_of_crossings {n : ℕ} {x : Fin n → ℂ}
    (hx : Function.Injective fun i => (x i).im)
    (hl : ∀ i j l, i ≠ j → j ≠ l → l ≠ i → ((x j - x i) * star (x l - x i)).im ≠ 0) :
    ∃ η > 0, ∀ {k : ℕ} (c : Fin (k + 1) → Fin n) (β : Fin (k + 2) → ℝ), β 0 = 0 →
      (∀ i : Fin k, ∃ l : ℝ, 0 < l ∧
        x (c i.castSucc) - x (c i.succ) = l * Complex.exp (β i.succ.castSucc * Complex.I)) →
      (∀ φ h : ℝ, η ≤ |sin φ| →
        (∀ i j, i ≠ j → η ≤ |((x i - x j) * Complex.exp (-φ * Complex.I)).im|) →
        (0 < sin φ → 0 ≤ ∑ i, if (x (c i) * Complex.exp (-φ * Complex.I)).im < h then
          ⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋ else 0) ∧
        (sin φ < 0 → (∑ i, if (x (c i) * Complex.exp (-φ * Complex.I)).im < h then 0 else
          ⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋) ≤ 0)) →
      (β (Fin.last _) = π → StrictMono β) ∧ (β (Fin.last _) = -π → StrictAnti β) := by
  obtain ⟨η, hη, h⟩ := exists_strictMono hx hl
  obtain ⟨η', hη', h'⟩ := exists_strictMono (x := fun i => star (x i))
    (fun i j hij => hx (by simpa using hij)) fun i j l h1 h2 h3 h4 => hl i j l h1 h2 h3 (by
      rw [← star_sub, ← star_sub, ← star_mul', Complex.star_def, Complex.conj_im, neg_eq_zero] at h4
      exact h4)
  refine ⟨min η η', lt_min hη hη', fun {k} c β h0 hc hs => ?_⟩
  replace hs (φ : ℝ) (h1 : min η η' ≤ |sin φ|)
      (h2 : ∀ i j, i ≠ j → min η η' ≤ |((x i - x j) * Complex.exp (-φ * Complex.I)).im|)
      (s : Fin (k + 1) → ℤ) (h3 : ∀ i, s i = 0 ∨ s i = 1)
      (h4 : ∀ i j, (x (c i) * Complex.exp (-φ * Complex.I)).im ≤
        (x (c j) * Complex.exp (-φ * Complex.I)).im → s j ≤ s i) :
      (0 < sin φ → 0 ≤ ∑ i, s i *
        (⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋)) ∧
      (sin φ < 0 → ∑ i, (1 - s i) *
        (⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋) ≤ 0) := by
    obtain ⟨t, ht⟩ := exists_lt_iff _ h3 h4
    have h5 := hs φ t h1 h2
    simpa [ht, sub_ite, ite_mul] using h5
  constructor
  · exact fun hπ => h c β h0 hπ hc fun φ h1 h2 => hs φ ((min_le_left _ _).trans h1)
      fun i j hij => (min_le_left _ _).trans (h2 i j hij)
  · intro hπ
    have hconj (z : ℂ) (φ : ℝ) : (star z * Complex.exp (-φ * Complex.I)).im =
        -(z * Complex.exp (-(-φ : ℝ) * Complex.I)).im := by
      rw [← Complex.conj_im, map_mul, ← Complex.exp_conj]
      simp
    have h1 := h' c (fun p => -β p) (by simp [h0]) (by simp [hπ]) (fun i => ?_)
      fun φ h1 h2 s h3 h4 => ?_
    · exact fun i j hij => neg_lt_neg_iff.1 (h1 hij)
    · obtain ⟨l, hl, h⟩ := hc i
      refine ⟨l, hl, ?_⟩
      rw [← star_sub, h, Complex.star_def, map_mul, ← Complex.exp_conj]
      simp
    · have h2' (i j : Fin n) (hij : i ≠ j) :
          η' ≤ |((x i - x j) * Complex.exp (-(-φ : ℝ) * Complex.I)).im| := by
        have := h2 i j hij
        rwa [← star_sub, hconj, abs_neg] at this
      have hsin (p : Fin (k + 2)) : sin (β p + φ) ≠ 0 := by
        have h0' : sin φ ≠ 0 := abs_pos.1 (hη'.trans_le h1)
        induction p using Fin.cases with
        | zero => simpa [h0] using h0'
        | succ p =>
          induction p using Fin.lastCases with
          | last => simpa [hπ, neg_add_eq_sub] using h0'
          | cast q =>
            obtain ⟨l, hl, h⟩ := hc q
            have hne : c q.castSucc ≠ c q.succ := fun h5 => by
              rw [h5, sub_self] at h
              exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') (Complex.exp_ne_zero _)) h.symm
            have := hη'.trans_le (h2' _ _ hne)
            rw [h, im_smul_exp, sub_neg_eq_add] at this
            exact right_ne_zero_of_mul (abs_pos.1 this)
      have hfl (p : Fin (k + 2)) :
          ⌊(-β p - φ) / (2 * π)⌋ = -⌊(β p - -φ) / (2 * π)⌋ - 1 := by
        have := (Int.ceil_eq_floor_add_one_iff_notMem ((β p - -φ) / (2 * π))).2 fun ⟨n, hn⟩ => by
          rw [eq_div_iff two_pi_pos.ne'] at hn
          exact hsin p (sin_eq_zero_iff.2 ⟨n * 2, by push_cast; linarith⟩)
        rw [← neg_add', neg_div, Int.floor_neg, ← sub_neg_eq_add, this]
        ring
      have h5 := hs (-φ) (by simpa using (min_le_right η η').trans h1)
        (fun i j hij => (min_le_right _ _).trans (h2' i j hij)) (fun i => 1 - s i)
        (fun i => by have := h3 i; omega)
        fun i j hij => sub_le_sub_left (h4 j i (by rw [hconj, hconj]; exact neg_le_neg hij)) _
      have e (s : Fin (k + 1) → ℤ) : ∑ i, s i *
          (⌊(-β i.succ - φ) / (2 * π)⌋ - ⌊(-β i.castSucc - φ) / (2 * π)⌋) =
          -∑ i, s i * (⌊(β i.succ - -φ) / (2 * π)⌋ - ⌊(β i.castSucc - -φ) / (2 * π)⌋) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hfl, hfl]; ring
      rw [e s, e fun i => 1 - s i, neg_nonneg, neg_nonpos]
      simp only [sin_neg, neg_pos, neg_lt_zero, sub_sub_cancel] at h5
      exact h5.symm

end KnotContact.Thin
