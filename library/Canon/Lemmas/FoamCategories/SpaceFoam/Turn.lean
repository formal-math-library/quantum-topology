/-
The turning of a crossing in pictures of seams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Curves
import Canon.Lemmas.FoamCategories.SpaceFoam.Isotopic
import Canon.Lemmas.FoamCategories.SpaceFoam.Nodes
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The turning of a crossing

A seam crosses the left or the right leg of a minimum (`FoamCat.SpaceFoam.areIsotopic_turnCup`) or
of a maximum (`FoamCat.SpaceFoam.areIsotopic_turnCap`).
-/

open Set
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {k l : ℕ} {c : ℝ}

/-- A seam of the colour `k` with a minimum, and a seam of the colour `l` which passes the minimum
on the right for `0 < c` and on the left for `c < 0`. -/
noncomputable def turn (k l : ℕ) (c : ℝ) : SpaceFoam Empty where
  gap m z := if m = k then z.re ^ 2 - (3 * z.im - 1) / 8 else
    if m = l then z.re - c * (z.im * (1 - z.im)) else 1
  dot := Empty.elim

theorem contDiff_turn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (m : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => (turn k l (a q.1)).gap m q.2 := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := contDiff_re.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := contDiff_im.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℂ => a q.1 := ha.comp contDiff_fst
  simp only [turn]
  split_ifs <;> fun_prop

theorem contDiff_gap_turn (m : ℕ) : ContDiff ℝ ∞ ((turn k l c).gap m) :=
  (contDiff_turn (a := fun _ => c) contDiff_const m).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)

theorem differentiable_turn (m : ℕ) : Differentiable ℝ ((turn k l c).gap m) :=
  (contDiff_gap_turn m).differentiable (by simp)

theorem dx_turn_left (z : ℂ) : dx ((turn k l c).gap k) z = 2 * z.re := by
  refine (hasDerivAt_dx (differentiable_turn k z)).unique ?_
  simpa [turn] using ((hasDerivAt_id z.re).pow 2).sub_const ((3 * z.im - 1) / 8)

theorem dt_turn_left (z : ℂ) : dt ((turn k l c).gap k) z = -(3 / 8) := by
  refine (hasDerivAt_dt (differentiable_turn k z)).unique ?_
  have := ((((hasDerivAt_id z.im).const_mul 3).sub_const 1).div_const 8).const_sub (z.re ^ 2)
  simpa [turn] using this

theorem dx_turn_right (h : k ≠ l) (z : ℂ) : dx ((turn k l c).gap l) z = 1 := by
  refine (hasDerivAt_dx (differentiable_turn l z)).unique ?_
  simpa [turn, h.symm] using (hasDerivAt_id z.re).sub_const (c * (z.im * (1 - z.im)))

theorem dt_turn_right (h : k ≠ l) (z : ℂ) :
    dt ((turn k l c).gap l) z = -(c * (1 - 2 * z.im)) := by
  refine (hasDerivAt_dt (differentiable_turn l z)).unique ?_
  have := ((((hasDerivAt_id z.im).mul ((hasDerivAt_id z.im).const_sub 1)).const_mul c).const_sub
    z.re)
  refine (this.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  simp [turn, h.symm]

theorem dx_dx_turn (z : ℂ) : dx (dx ((turn k l c).gap k)) z = 2 := by
  have : dx ((turn k l c).gap k) = fun z => 2 * z.re := funext dx_turn_left
  rw [this]
  refine (hasDerivAt_dx (f := fun z : ℂ => 2 * z.re)
    ((contDiff_const.mul contDiff_re).differentiable (by simp) z)).unique ?_
  simpa using (hasDerivAt_id z.re).const_mul 2

theorem gap_turn_eq_zero_iff (h : k ≠ l) {m : ℕ} {z : ℂ} : (turn k l c).gap m z = 0 ↔
    m = k ∧ z.re ^ 2 = (3 * z.im - 1) / 8 ∨ m = l ∧ z.re = c * (z.im * (1 - z.im)) := by
  rcases eq_or_ne m k with rfl | hk
  · simp [turn, h, sub_eq_zero]
  · rcases eq_or_ne m l with rfl | hl
    · simp [turn, hk, sub_eq_zero]
    · simp [turn, hk, hl]

/-- Slices of the picture. -/
theorem isSlice_turn (h : k ≠ l) {I : Set ℝ} {t : ℝ} (L : List (ℝ × ℕ))
    (h₀ : (L.map Prod.fst).Pairwise (· < ·)) (h₁ : ∀ x m, x ∈ I ∧
      (m = k ∧ x ^ 2 = (3 * t - 1) / 8 ∨ m = l ∧ x = c * (t * (1 - t))) ↔ (x, m) ∈ L)
    (h₂ : 0 ∈ I → t ≠ 1 / 3) : (turn k l c).IsSlice I t (L.map Prod.snd) := by
  refine isSlice_iff.2 ⟨⟨L, rfl, h₀, fun x m => by rw [gap_turn_eq_zero_iff h, h₁]⟩,
    fun x hx m hm => ?_, fun i => i.elim⟩
  rcases (gap_turn_eq_zero_iff h).1 hm with ⟨rfl, hx'⟩ | ⟨rfl, -⟩
  · rw [dx_turn_left]
    refine mul_ne_zero two_ne_zero fun h0 => ?_
    change x = 0 at h0
    subst h0
    exact h₂ hx (by norm_num at hx'; linarith)
  · rw [dx_turn_right h]
    exact one_ne_zero

theorem sq_eq_iff_sqrt {a x : ℝ} (ha : 0 ≤ a) : x ^ 2 = a ↔ x = -√a ∨ x = √a := by
  rw [← Real.sq_sqrt ha, sq_eq_sq_iff_eq_or_eq_neg, Real.sqrt_sq (Real.sqrt_nonneg a), or_comm]

theorem pairwise_three {a b c : ℝ} {i j m : ℕ} (h : a < b) (h' : b < c) :
    (([(a, i), (b, j), (c, m)] : List (ℝ × ℕ)).map Prod.fst).Pairwise (· < ·) := by
  simp [h, h', h.trans h']

/-- At the height `1 / 2` the seam `l` meets the right leg, and at no other height. -/
theorem exists_leg_sub_eq {t : ℝ} (h₀ : 1 / 3 ≤ t) (h₁ : t ≤ 1) :
    ∃ a > 0, (3 * t - 1) / 8 - (t * (1 - t)) ^ 2 = (t - 1 / 2) * a := by
  refine ⟨3 / 8 + (t - 1 / 2) / 2 - (t - 1 / 2) ^ 3, ?_, by ring⟩
  have := mul_nonneg (sub_nonneg.2 h₁) (show 0 ≤ 1 / 4 + (t - 1 / 2) / 2 + (t - 1 / 2) ^ 2 by
    nlinarith [sq_nonneg (t - 1 / 4)])
  linarith

/-- The seam `l` passes the minimum on the right and then crosses the right leg. -/
theorem reads_turn (h : k ≠ l) (κ : Empty → ℕ × ℕ × ℕ) : (turn k l 1).Reads κ 0 [l]
    [([], .cup k, [l]), ([k], .cross k l, [])] 1 [k, l, k] := by
  have below : ∀ s < 1 / 3, (turn k l 1).IsSlice univ s [l] := fun s hs =>
    isSlice_turn h [(1 * (s * (1 - s)), l)] (by simp) (fun x m => by
      have : ¬ x ^ 2 = (3 * s - 1) / 8 := fun h' => by nlinarith [sq_nonneg x]
      simp [this, and_comm]) fun _ => hs.ne
  have middle : ∀ s, 1 / 3 < s → s < 1 / 2 → (turn k l 1).IsSlice univ s [k, k, l] := by
    intro s h₀ h₁
    have h₂ : √((3 * s - 1) / 8) < 1 * (s * (1 - s)) := by
      obtain ⟨a, ha, h'⟩ := exists_leg_sub_eq h₀.le (by linarith)
      refine (Real.sqrt_lt' (by nlinarith)).2 ?_
      nlinarith
    have h₃ : 0 < √((3 * s - 1) / 8) := Real.sqrt_pos.2 (by linarith)
    refine isSlice_turn h
      [(-√((3 * s - 1) / 8), k), (√((3 * s - 1) / 8), k), (1 * (s * (1 - s)), l)]
      (pairwise_three (by linarith) h₂) (fun x m => ?_) fun _ => h₀.ne'
    rw [sq_eq_iff_sqrt (by linarith)]
    simp only [mem_univ, true_and, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    tauto
  have above : ∀ s, 1 / 2 < s → s ≤ 1 → (turn k l 1).IsSlice univ s [k, l, k] := fun s h₀ h₁ => by
    have h₂ : 1 * (s * (1 - s)) < √((3 * s - 1) / 8) := by
      obtain ⟨a, ha, h'⟩ := exists_leg_sub_eq (by linarith) h₁
      refine Real.lt_sqrt_of_sq_lt ?_
      nlinarith
    refine isSlice_turn h
      [(-√((3 * s - 1) / 8), k), (1 * (s * (1 - s)), l), (√((3 * s - 1) / 8), k)]
      (pairwise_three ?_ h₂) (fun x m => ?_) fun _ => by linarith
    · have h₃ : 0 < √((3 * s - 1) / 8) := Real.sqrt_pos.2 (by linarith)
      nlinarith
    rw [sq_eq_iff_sqrt (by linarith)]
    simp only [mem_univ, true_and, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    tauto
  refine .cons (u := []) (g := .cup k) (v := [l]) (t₀ := 0) (t := 1 / 3) (t' := 5 / 12)
    (by norm_num) (by norm_num) (fun s hs => below s hs.2) ⟨0, ?_, ?_, ?_⟩
    (fun s hs => middle s hs.1 (by linarith [hs.2])) ?_
  · refine ⟨(gap_turn_eq_zero_iff h).2 (.inl ⟨rfl, by norm_num⟩), by simp [dx_turn_left],
      by rw [dx_dx_turn, dt_turn_left]; norm_num, fun m hm hm' => ?_, fun i => i.elim⟩
    rcases (gap_turn_eq_zero_iff h).1 hm' with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hm h'
    · norm_num at h'
  · refine isSlice_turn h [] (by simp) (fun x m => iff_of_false ?_ (by simp)) fun h' =>
      absurd h' (lt_irrefl (0 : ℝ))
    rintro ⟨hx, ⟨rfl, h'⟩ | ⟨rfl, h'⟩⟩
    · norm_num at h'
      exact hx.ne h'
    · norm_num at h'
      linarith [mem_Iio.1 hx]
  · refine isSlice_turn h [(2 / 9, l)] (by simp) (fun x m => ?_) fun h' =>
      absurd h' (lt_irrefl (0 : ℝ))
    simp only [mem_Ioi, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, ⟨-, h'⟩ | ⟨rfl, rfl⟩⟩
      · norm_num at h'
        exact absurd h' hx.ne'
      · norm_num
    · rintro ⟨rfl, rfl⟩
      exact ⟨by norm_num, .inr ⟨rfl, by norm_num⟩⟩
  · have hq : ∀ x : ℝ, x ^ 2 = (3 * (1 / 2) - 1) / 8 ↔ x = 1 / 4 ∨ x = -(1 / 4) := fun x => by
      rw [← sq_eq_sq_iff_eq_or_eq_neg]
      norm_num
    refine .cons (u := [k]) (g := .cross k l) (v := []) (t := 1 / 2) (t' := 1)
      (by norm_num) (by norm_num) (fun s hs => middle s (by linarith [hs.1]) hs.2)
      ⟨1 / 4, ?_, ?_, ?_⟩
      (fun s hs => above s hs.1 hs.2)
      (.nil le_rfl fun s hs => above s (by linarith [hs.1]) hs.2)
    · refine ⟨(gap_turn_eq_zero_iff h).2 (.inl ⟨rfl, (hq _).2 (.inl rfl)⟩),
        (gap_turn_eq_zero_iff h).2 (.inr ⟨rfl, by norm_num⟩), by simp [dx_turn_left],
        by simp [dx_turn_right h], ?_, fun m hm hm' h' => ?_, fun i => i.elim⟩
      · rw [dt_turn_left, dt_turn_right h, dx_turn_left, dx_turn_right h]
        norm_num
      · rcases (gap_turn_eq_zero_iff h).1 h' with ⟨h', -⟩ | ⟨h', -⟩
        · exact hm h'
        · exact hm' h'
    · refine isSlice_turn h [(-(1 / 4), k)] (by simp) (fun x m => ?_) fun _ => by norm_num
      rw [hq]
      simp only [mem_Iio, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact absurd hx (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · norm_num at hx
      · rintro ⟨rfl, rfl⟩
        exact ⟨by norm_num, .inl ⟨rfl, .inr rfl⟩⟩
    · refine isSlice_turn h [] (by simp) (fun x m => iff_of_false ?_ (by simp)) fun _ => by norm_num
      rw [hq]
      rintro ⟨hx, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact absurd (mem_Ioi.1 hx) (lt_irrefl _)
      · norm_num at hx
      · norm_num at hx

/-- The seam `l` passes the minimum on the left and then crosses the left leg. -/
theorem reads_turn_neg (h : k ≠ l) (κ : Empty → ℕ × ℕ × ℕ) : (turn k l (-1)).Reads κ 0 [l]
    [([l], .cup k, []), ([], .cross l k, [k])] 1 [k, l, k] := by
  have := (reads_turn h κ).mirror.scale (a := fun m _ => if m = l then -1 else 1)
    (fun m => contDiff_const)
    (fun m => (contDiff_gap_turn m).comp Complex.conjCLE.contDiff.neg)
    (fun m _ => by split_ifs <;> norm_num)
  have he : (turn k l 1).mirror.scale (fun m _ => if m = l then -1 else 1) = turn k l (-1) := by
    have : (turn k l 1).mirror.dot = (turn k l (-1)).dot := funext fun i => i.elim
    simp only [scale, this]
    congr 1
    funext m z
    rcases eq_or_ne m k with rfl | hk
    · simp [turn, mirror, h]
    · rcases eq_or_ne m l with rfl | hl
      · simp [turn, mirror, hk]
        ring
      · simp [turn, mirror, hk, hl]
  rw [he] at this
  exact this

variable {N : ℕ} {O : Finset ℕ}

theorem areIsotopic_turnCup {k l : ℕ} (hk : 0 < k ∧ k < N) (hl : 0 < l ∧ l < N) (h : k ≠ l) :
    AreIsotopic N O [l] [k, l, k] [([], .cup k, [l]), ([k], .cross k l, [])]
      [([l], .cup k, []), ([], .cross l k, [k])] := by
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, 0 < z.im → z.im < 1 → z.re ^ 2 = (3 * z.im - 1) / 8 →
      z.re = (1 - 2 * s) * (z.im * (1 - z.im)) →
      2 * z.re * -((1 - 2 * s) * (1 - 2 * z.im)) ≠ -(3 / 8) := fun s hs z h₀ h₁ h₂ h₃ => by
    have hc : (1 - 2 * s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have ht : 1 / 3 ≤ z.im := by nlinarith [sq_nonneg z.re]
    have hq : (1 - 2 * s) ^ 2 * (z.im * (1 - z.im)) ≤ 1 / 4 := by
      refine (mul_le_of_le_one_left (by nlinarith) hc).trans ?_
      nlinarith [sq_nonneg (z.im - 1 / 2)]
    have hq' : 0 ≤ (1 - 2 * s) ^ 2 * (z.im * (1 - z.im)) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    rw [h₃]
    nlinarith [mul_nonneg hq' (show 0 ≤ 1 / 3 - (1 - 2 * z.im) by linarith)]
  refine areIsotopic_of_curves (fun s => turn k l (1 - 2 * s))
    (fun m => contDiff_turn (a := fun s => 1 - 2 * s) (by fun_prop) m) (fun s m hm z => ?_)
    ⟨[0], rfl, by simp, by simp, fun m =>
      ⟨fun a => if m = k then a ^ 2 + 1 / 8 else 1, ?_, fun a => ?_, fun a => ?_⟩⟩
    (fun s m a => ?_)
    ⟨[-(1 / 2), 0, 1 / 2], rfl, by simp, by simp [abs_lt]; norm_num, fun m =>
      ⟨fun _ => 1, contDiff_const, fun _ => one_pos, fun a => ?_⟩⟩
    (fun s m a => ?_) (fun s hs m z h₀ h₁ h₂ h₃ => ?_)
    (fun s hs m z h₀ h₁ h₂ => ?_) (fun s hs m m' z h₀ h₁ h₂ h₃ h₄ => .inr ?_)
    (fun s hs i j m z h₀ h₁ h₂ h₃ h₄ h₅ h₆ => ?_) (by simpa using reads_turn h)
    (by norm_num; exact reads_turn_neg h)
  · have : m ≠ k ∧ m ≠ l := by omega
    simp [turn, this]
  · split_ifs <;> fun_prop
  · dsimp only
    split_ifs <;> positivity
  · rcases eq_or_ne m k with rfl | hk
    · simp [turn, rowProd, h.symm]
      ring
    · rcases eq_or_ne m l with rfl | hl
      · simp [turn, rowProd, hk]
      · simp [turn, rowProd, hk, hl, hl.symm]
  · simp [turn]
  · rcases eq_or_ne m k with rfl | hk
    · simp [turn, rowProd, h.symm]
      ring
    · rcases eq_or_ne m l with rfl | hl
      · simp [turn, rowProd, hk, hk.symm]
      · simp [turn, rowProd, hk, hl, hl.symm, hk.symm]
  · simp [turn]
  · rcases (gap_turn_eq_zero_iff h).1 h₃ with ⟨-, h'⟩ | ⟨-, h'⟩
    · rw [← sq_abs] at h'
      nlinarith
    · have : |z.re| ≤ 1 / 4 := by
        rw [h', abs_mul, abs_of_nonneg (a := z.im * (1 - z.im)) (by nlinarith)]
        refine (mul_le_of_le_one_left (by nlinarith) ?_).trans
          (by nlinarith [sq_nonneg (z.im - 1 / 2)])
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      linarith
  · rcases (gap_turn_eq_zero_iff h).1 h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inr (by rw [dt_turn_left]; norm_num)
    · exact .inl (by rw [dx_turn_right h]; norm_num)
  · rcases (gap_turn_eq_zero_iff h).1 h₃ with ⟨rfl, h₅⟩ | ⟨rfl, h₅⟩ <;>
      rcases (gap_turn_eq_zero_iff h).1 h₄ with ⟨rfl, h₆⟩ | ⟨rfl, h₆⟩
    · exact absurd h₂ (lt_irrefl _)
    · rw [dx_turn_left, dt_turn_left, dx_turn_right h, dt_turn_right h, mul_one]
      exact hv s hs z h₀ h₁ h₅ h₆
    · rw [dx_turn_left, dt_turn_left, dx_turn_right h, dt_turn_right h, one_mul]
      exact fun h' => hv s hs z h₀ h₁ h₆ h₅ (by linear_combination -h')
    · exact absurd h₂ (lt_irrefl _)
  · have h' : ∀ m, (turn k l (1 - 2 * s)).gap m z = 0 → m = k ∨ m = l := fun m hm =>
      ((gap_turn_eq_zero_iff h).1 hm).imp (·.1) (·.1)
    have := h' _ h₄
    have := h' _ h₅
    have := h' _ h₆
    omega

theorem areIsotopic_turnCap {k l : ℕ} (hk : 0 < k ∧ k < N) (hl : 0 < l ∧ l < N) (h : k ≠ l) :
    AreIsotopic N O [k, l, k] [l] [([], .cross k l, [k]), ([l], .cap k, [])]
      [([k], .cross l k, []), ([], .cap k, [l])] :=
  (areIsotopic_turnCup hk hl h).flip.symm

end FoamCat.SpaceFoam
