/-
Zigzags of seams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Nodes

/-!
# Zigzags of seams

A minimum and a maximum of a seam which follow each other are removed by an isotopy of foams: the
seam is the zero set of a cubic polynomial.

## Main results

* `FoamCat.SpaceFoam.areIsotopic_zigzagLeft`, `FoamCat.SpaceFoam.areIsotopic_zigzagRight`.
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {N : ℕ} {O : Finset ℕ} {k l : ℕ} {s t x : ℝ}

/-! ### Zeros of cubic polynomials -/

/-- A cubic polynomial with one zero. -/
theorem exists_cubic_iff {q : ℝ} (hq : 2 < |q|) :
    ∃ y : ℝ, 2 < |y| ∧ ∀ x : ℝ, x ^ 3 - 3 * x = q ↔ x = y := by
  wlog h : 0 ≤ q
  · obtain ⟨y, hy, h'⟩ := this (q := -q) (by rwa [abs_neg]) (by linarith)
    refine ⟨-y, by rwa [abs_neg], fun x => ?_⟩
    rw [← neg_eq_iff_eq_neg, ← h']
    constructor <;> intro h <;> linarith
  rw [abs_of_nonneg h] at hq
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x) (Icc 2 q) := by fun_prop
  have hq' : q ∈ Icc ((2 : ℝ) ^ 3 - 3 * 2) (q ^ 3 - 3 * q) :=
    ⟨by linarith, by nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hq)]⟩
  obtain ⟨y, hy, h : y ^ 3 - 3 * y = q⟩ := intermediate_value_Icc hq.le hc hq'
  have hy' : 2 < y := hy.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨y, hy'.trans_le (le_abs_self y), fun x => ⟨fun hx => ?_, by rintro rfl; exact h⟩⟩
  have h' : (x - y) * (x ^ 2 + x * y + y ^ 2 - 3) = 0 := by linear_combination hx - h
  refine sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right ?_)
  nlinarith [sq_nonneg (x + y / 2)]

/-- A cubic polynomial with three zeros. -/
theorem exists_cubic_iff_three {q : ℝ} (hq : |q| < 2) : ∃ a b c : ℝ, a < -1 ∧ -1 < b ∧ b < 1 ∧
    1 < c ∧ ∀ x : ℝ, x ^ 3 - 3 * x = q ↔ x = a ∨ x = b ∨ x = c := by
  have hf : ∀ I, ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x) I := fun I => by fun_prop
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hq
  obtain ⟨a, ha, h : a ^ 3 - 3 * a = q⟩ := intermediate_value_Icc (a := (-2 : ℝ)) (b := -1)
    (by norm_num) (hf _) (show q ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨b, hb, h' : b ^ 3 - 3 * b = q⟩ := intermediate_value_Icc' (a := (-1 : ℝ)) (b := 1)
    (by norm_num) (hf _) (show q ∈ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨c, hc, h'' : c ^ 3 - 3 * c = q⟩ := intermediate_value_Icc (a := (1 : ℝ)) (b := 2)
    (by norm_num) (hf _) (show q ∈ _ from ⟨by linarith, by linarith⟩)
  have ha' : a < -1 := ha.2.lt_of_ne (by rintro rfl; linarith)
  have hb₁ : -1 < b := hb.1.lt_of_ne (by rintro rfl; linarith)
  have hb₂ : b < 1 := hb.2.lt_of_ne (by rintro rfl; linarith)
  have hc₁ : 1 < c := hc.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨a, b, c, ha', hb₁, hb₂, hc₁, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have e₁ : b ^ 2 + b * a + a ^ 2 - 3 = 0 := by
      have : (b - a) * (b ^ 2 + b * a + a ^ 2 - 3) = 0 := by linear_combination h' - h
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have e₂ : a + b + c = 0 := by
      have : (c - a) * (c ^ 2 + c * a + a ^ 2 - 3) = 0 := by linear_combination h'' - h
      have h₃ := (mul_eq_zero.1 this).resolve_left (by linarith)
      have : (c - b) * (a + b + c) = 0 := by linear_combination h₃ - e₁
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have : (x - a) * ((x - b) * (x - c)) = 0 := by
      obtain rfl : c = -a - b := by linarith
      linear_combination hx - h - (x - a) * e₁
    simpa [sub_eq_zero] using this
  · rintro (rfl | rfl | rfl) <;> assumption

/-! ### The family of seams -/

/-- A zigzag of a seam of the colour `k`, which is straightened. -/
noncomputable def zigzag (k : ℕ) (s : ℝ) : SpaceFoam Empty where
  gap l z := if l = k then 32 * z.re ^ 3 - 6 * (1 - 12 * s * (z.im - z.im ^ 2)) * z.re +
    9 * (2 * z.im - 1) else 1
  dot := Empty.elim

theorem gap_zigzag : (zigzag k s).gap k ⟨x, t⟩ =
    32 * x ^ 3 - 6 * (1 - 12 * s * (t - t ^ 2)) * x + 9 * (2 * t - 1) :=
  if_pos rfl

theorem gap_zigzag_of_ne (h : l ≠ k) (z : ℂ) : (zigzag k s).gap l z = 1 :=
  if_neg h

theorem gap_zigzag_ne_zero (h : l ≠ k) (z : ℂ) : (zigzag k s).gap l z ≠ 0 :=
  (gap_zigzag_of_ne h z).trans_ne one_ne_zero

theorem contDiff_gap_zigzag (k l : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => (zigzag k q.1).gap l q.2 := by
  by_cases h : l = k
  · have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := contDiff_re.comp contDiff_snd
    have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := contDiff_im.comp contDiff_snd
    simp only [zigzag, h, if_true]
    fun_prop
  · simp only [zigzag, h, if_false]
    exact contDiff_const

theorem contDiff_zigzag : ContDiff ℝ ∞ ((zigzag k s).gap l) :=
  (contDiff_gap_zigzag k l).comp (contDiff_const.prodMk contDiff_id)

theorem dx_zigzag (z : ℂ) : dx ((zigzag k s).gap k) z =
    96 * z.re ^ 2 - 6 * (1 - 12 * s * (z.im - z.im ^ 2)) := by
  refine dx_eq_of_hasDerivAt contDiff_zigzag ?_
  simp only [gap_zigzag]
  refine (((((hasDerivAt_id z.re).fun_pow 3).const_mul 32).sub ((hasDerivAt_id z.re).const_mul
    (6 * (1 - 12 * s * (z.im - z.im ^ 2))))).add_const (9 * (2 * z.im - 1))).congr_deriv ?_
  simp
  ring

theorem dt_zigzag (z : ℂ) : dt ((zigzag k s).gap k) z =
    72 * s * (1 - 2 * z.im) * z.re + 18 := by
  refine dt_eq_of_hasDerivAt contDiff_zigzag ?_
  have h := ((((hasDerivAt_id z.im).sub ((hasDerivAt_id z.im).fun_pow 2)).const_mul
    (72 * s * z.re)).add ((hasDerivAt_id z.im).const_mul 18)).add_const
      (32 * z.re ^ 3 - 6 * z.re - 9)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · simp
    ring
  · simp [gap_zigzag]
    ring

theorem dx_dx_zigzag (z : ℂ) : dx (dx ((zigzag k s).gap k)) z = 192 * z.re := by
  refine dx_eq_of_hasDerivAt (contDiff_dx contDiff_zigzag) ?_
  simp only [dx_zigzag]
  refine ((((hasDerivAt_id z.re).fun_pow 2).const_mul 96).sub_const _).congr_deriv ?_
  simp
  ring

/-! ### Reading the foams -/

/-- Slices on which only seams of one colour are met. -/
theorem isSlice_zigzag {I : Set ℝ} (xs : List ℝ) (hxs : xs.Pairwise (· < ·))
    (h : ∀ x, x ∈ I ∧ (zigzag k s).gap k ⟨x, t⟩ = 0 ↔ x ∈ xs)
    (hd : ∀ x ∈ xs, dx ((zigzag k s).gap k) ⟨x, t⟩ ≠ 0) :
    (zigzag k s).IsSlice I t (xs.map fun _ => k) := by
  have hk : ∀ {l z}, (zigzag k s).gap l z = 0 → l = k := fun h' =>
    by_contra fun h => gap_zigzag_ne_zero h _ h'
  refine isSlice_iff.2 ⟨⟨xs.map (·, k), by simp [Function.comp_def],
    by simpa [Function.comp_def] using hxs, fun x l => ?_⟩, fun x hx l hl => ?_, fun i => i.elim⟩
  · simp only [List.mem_map, Prod.mk.injEq, ← h]
    constructor
    · rintro ⟨hx, hl⟩
      obtain rfl := hk hl
      exact ⟨x, ⟨hx, hl⟩, rfl, rfl⟩
    · rintro ⟨_, hx, rfl, rfl⟩
      exact hx
  · obtain rfl := hk hl
    exact hd x ((h x).1 ⟨hx, hl⟩)

theorem gap_zigzag_zero_eq_zero_iff :
    (zigzag k 0).gap k ⟨x, t⟩ = 0 ↔ (4 * x) ^ 3 - 3 * (4 * x) = 18 * (1 - 2 * t) := by
  rw [gap_zigzag]
  constructor <;> intro h <;> linarith

/-- Below the minimum and above the maximum. -/
theorem isSlice_zigzag_zero_one (ht : 2 < |18 * (1 - 2 * t)|) :
    (zigzag k 0).IsSlice univ t [k] := by
  obtain ⟨y, hy, h⟩ := exists_cubic_iff ht
  refine isSlice_zigzag [y / 4] (by simp) (fun x => ?_) ?_
  · rw [gap_zigzag_zero_eq_zero_iff, h]
    simp [eq_div_iff, mul_comm]
  · have := sq_lt_sq.2 (by rwa [abs_of_pos two_pos] : |(2 : ℝ)| < |y|)
    simp only [List.mem_singleton, forall_eq, dx_zigzag]
    exact fun h => by linarith

/-- Between the minimum and the maximum. -/
theorem isSlice_zigzag_zero_three (ht : |18 * (1 - 2 * t)| < 2) :
    (zigzag k 0).IsSlice univ t [k, k, k] := by
  obtain ⟨a, b, c, ha, hb, hb', hc, h⟩ := exists_cubic_iff_three ht
  refine isSlice_zigzag [a / 4, b / 4, c / 4] ?_ (fun x => ?_) ?_
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [gap_zigzag_zero_eq_zero_iff, h]
    simp [eq_div_iff, mul_comm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dx_zigzag]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith

/-- The straightened seam. -/
theorem isSlice_zigzag_one (ht : t ∈ Icc 0 1) : (zigzag k 1).IsSlice univ t [k] := by
  refine isSlice_zigzag [3 / 4 * (1 - 2 * t)] (by simp) (fun x => ?_) ?_
  · have h : 0 < 32 * x ^ 2 + 24 * (1 - 2 * t) * x + 12 := by
      nlinarith [sq_nonneg (x + 3 / 8 * (1 - 2 * t)), mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
    have : 32 * x ^ 3 - 6 * (1 - 12 * 1 * (t - t ^ 2)) * x + 9 * (2 * t - 1) =
        (x - 3 / 4 * (1 - 2 * t)) * (32 * x ^ 2 + 24 * (1 - 2 * t) * x + 12) := by ring
    rw [gap_zigzag, this, mul_eq_zero, or_iff_left h.ne', sub_eq_zero]
    simp
  · simp only [List.mem_singleton, forall_eq, dx_zigzag]
    intro h
    nlinarith [sq_nonneg (1 - 2 * t)]

/-- The minimum. -/
theorem gap_zigzag_cup : (zigzag k 0).gap k ⟨x, 4 / 9⟩ = 0 ↔ x = -1 / 4 ∨ x = 1 / 2 := by
  have : 32 * x ^ 3 - 6 * (1 - 12 * 0 * (4 / 9 - (4 / 9) ^ 2)) * x + 9 * (2 * (4 / 9) - 1) =
    2 * ((4 * x + 1) ^ 2 * (x - 1 / 2)) := by ring
  rw [gap_zigzag, this, mul_eq_zero_iff_left two_ne_zero, mul_eq_zero, sq_eq_zero_iff]
  constructor <;> rintro (h | h) <;> first | exact .inl (by linarith) | exact .inr (by linarith)

/-- The maximum. -/
theorem gap_zigzag_cap : (zigzag k 0).gap k ⟨x, 5 / 9⟩ = 0 ↔ x = 1 / 4 ∨ x = -1 / 2 := by
  have : 32 * x ^ 3 - 6 * (1 - 12 * 0 * (5 / 9 - (5 / 9) ^ 2)) * x + 9 * (2 * (5 / 9) - 1) =
    2 * ((4 * x - 1) ^ 2 * (x - -1 / 2)) := by ring
  rw [gap_zigzag, this, mul_eq_zero_iff_left two_ne_zero, mul_eq_zero, sq_eq_zero_iff]
  constructor <;> rintro (h | h) <;> first | exact .inl (by linarith) | exact .inr (by linarith)

theorem reads_zigzag (κ : Empty → ℕ × ℕ × ℕ) (k : ℕ) :
    (zigzag k 0).Reads κ 0 [k] [([], .cup k, [k]), ([k], .cap k, [])] 1 [k] := by
  refine .cons (u := []) (v := [k]) (g := .cup k) (t := 4 / 9) (t' := 1 / 2) (by norm_num)
    (by norm_num) (fun s hs => isSlice_zigzag_zero_one (lt_abs.2 (.inl (by linarith [hs.2]))))
    ⟨-1 / 4, ⟨gap_zigzag_cup.2 (.inl rfl), ?_, ?_, fun l hl => gap_zigzag_ne_zero hl _,
      fun i => i.elim⟩, ?_, ?_⟩
    (fun s hs => isSlice_zigzag_zero_three (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    (.cons (u := [k]) (v := []) (g := .cap k) (t := 5 / 9) (t' := 1) (by norm_num) (by norm_num)
      (fun s hs => isSlice_zigzag_zero_three (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      ⟨1 / 4, ⟨gap_zigzag_cap.2 (.inl rfl), ?_, ?_, fun l hl => gap_zigzag_ne_zero hl _,
        fun i => i.elim⟩, ?_, ?_⟩
      (fun s hs => isSlice_zigzag_zero_one (lt_abs.2 (.inr (by linarith [hs.1]))))
      (.nil le_rfl fun s hs => isSlice_zigzag_zero_one (lt_abs.2 (.inr (by linarith [hs.1])))))
  · norm_num [dx_zigzag]
  · norm_num [dx_dx_zigzag, dt_zigzag]
  · refine isSlice_zigzag [] .nil (fun x => ?_) (by simp)
    simp only [gap_zigzag_cup, mem_Iio, List.not_mem_nil, iff_false]
    rintro ⟨h, rfl | rfl⟩ <;> norm_num at h
  · refine isSlice_zigzag [1 / 2] (by simp) (fun x => ?_) (by norm_num [dx_zigzag])
    simp only [gap_zigzag_cup, mem_Ioi, List.mem_singleton]
    exact ⟨fun h => h.2.resolve_left h.1.ne', by rintro rfl; norm_num⟩
  · norm_num [dx_zigzag]
  · norm_num [dx_dx_zigzag, dt_zigzag]
  · refine isSlice_zigzag [-1 / 2] (by simp) (fun x => ?_) (by norm_num [dx_zigzag])
    simp only [gap_zigzag_cap, mem_Iio, List.mem_singleton]
    exact ⟨fun h => h.2.resolve_left h.1.ne, by rintro rfl; norm_num⟩
  · refine isSlice_zigzag [] .nil (fun x => ?_) (by simp)
    simp only [gap_zigzag_cap, mem_Ioi, List.not_mem_nil, iff_false]
    rintro ⟨h, rfl | rfl⟩ <;> norm_num at h

/-! ### The isotopy -/

theorem isPositiveRow_zigzag (k : ℕ) (s : ℝ) (ht : t = 0 ∨ t = 1) :
    IsPositiveRow [k] fun l a => (zigzag k s).gap l ⟨a, t⟩ := by
  refine ⟨[3 / 4 * (1 - 2 * t)], rfl, by simp, ?_, fun l => ?_⟩
  · rcases ht with rfl | rfl <;> norm_num [abs_lt]
  · by_cases h : l = k
    · subst h
      refine ⟨fun a => 32 * a ^ 2 + 24 * (1 - 2 * t) * a + 12, by fun_prop, fun a => ?_,
        fun a => ?_⟩
      · rcases ht with rfl | rfl <;> nlinarith [sq_nonneg (a + 3 / 8), sq_nonneg (a - 3 / 8)]
      · refine gap_zigzag.trans ?_
        rcases ht with rfl | rfl <;> simp [rowProd] <;> ring
    · exact ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun a => by
        simp [rowProd, gap_zigzag_of_ne h, Ne.symm h]⟩

/-- A zigzag of a seam is straightened by an isotopy. -/
theorem areIsotopic_zigzagLeft (hk : 0 < k ∧ k < N) :
    AreIsotopic N O [k] [k] [([], .cup k, [k]), ([k], .cap k, [])] [] := by
  have hk' : ∀ {s l z}, (zigzag k s).gap l z = 0 → l = k := fun hl =>
    by_contra fun h => gap_zigzag_ne_zero h _ hl
  have hl : ∀ {s l m z}, l < m → (zigzag k s).gap l z = 0 → (zigzag k s).gap m z ≠ 0 :=
    fun hlm hl hm => hlm.ne ((hk' hl).trans (hk' hm).symm)
  refine areIsotopic_of_curves (zigzag k) (contDiff_gap_zigzag k)
    (fun s l hl z => gap_zigzag_of_ne (by omega) z) (isPositiveRow_zigzag k 0 (.inl rfl))
    (fun s l a => by simp [zigzag]) (isPositiveRow_zigzag k 0 (.inr rfl))
    (fun s l a => by simp [zigzag]) (fun s hs l z h₀ h₁ hz h => ?_) (fun s hs l z h₀ h₁ hz => ?_)
    (fun s _ l m z _ _ hlm h h' => (hl hlm h h').elim)
    (fun s _ l m n z _ _ hlm _ h h' => (hl hlm h h').elim) (fun κ => reads_zigzag κ k)
    fun κ => .nil zero_le_one fun t ht => isSlice_zigzag_one ht
  · obtain rfl := hk' h
    obtain ⟨x, t⟩ := z
    rw [gap_zigzag] at h
    simp only at h₀ h₁ hz
    have h₃ : 0 ≤ s * (t - t ^ 2) := mul_nonneg hs.1 (by nlinarith)
    rcases le_abs.1 hz with hx | hx
    · have h₄ := mul_nonneg h₃ (zero_le_one.trans hx)
      linarith [le_self_pow₀ hx three_ne_zero]
    · have h₄ := mul_nonneg h₃ (zero_le_one.trans hx)
      linarith [le_self_pow₀ hx three_ne_zero]
  · obtain rfl := hk' hz
    rw [dx_zigzag, dt_zigzag]
    by_contra! h
    obtain ⟨x, t⟩ := z
    rw [gap_zigzag] at hz
    obtain ⟨h₂, h₃⟩ := h
    simp only at h₂ h₃
    have h₄ : 64 * x ^ 3 = 9 * (2 * t - 1) := by linear_combination x * h₂ - hz
    have h₅ : s * (2 * t - 1) * x = 1 / 4 := by linear_combination -h₃ / 72
    have h₆ : 2 * (16 * x ^ 2) ^ 3 - 3 * (16 * x ^ 2) ^ 2 + 81 = 0 := by
      linear_combination 18 * (2 * t - 1) * x * h₂ - 324 * (1 - (2 * t - 1) ^ 2) * h₅ +
        (12 * x * (16 * x ^ 2 - 1) - 64 * x ^ 3 - 9 * (2 * t - 1)) * h₄
    nlinarith [sq_nonneg (16 * x ^ 2 - 1), mul_nonneg (sq_nonneg x) (sq_nonneg (16 * x ^ 2 - 1))]

/-- The other zigzag of a seam is straightened by an isotopy. -/
theorem areIsotopic_zigzagRight (hk : 0 < k ∧ k < N) :
    AreIsotopic N O [k] [k] [([k], .cup k, []), ([], .cap k, [k])] [] :=
  (areIsotopic_zigzagLeft hk).flip

end FoamCat.SpaceFoam
