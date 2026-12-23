import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PetalCells
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeDrawing

/-!
# The picture of a path with petals

Below a row of holes a path of vertical strips falls from column to column, joined by discs.  From
each disc a leg rises in its column to the cut just below the holes, one on each side of every hole,
and an arch over the hole joins the two.

## Main definitions

* `Published2.Links.PetalPath.archPoint`: the arch over a hole.
* `Published2.Links.PetalPath.bar`: vertical strips; `pathBar` and `legBar` are those of the path
  and of the legs.
* `Published2.Links.PetalPath.windowBox`: discs that reach their levels in three windows alone;
  `box` are those of the path.

## Main results

* `Published2.Links.PetalPath.pathBar_mem_box`, `Published2.Links.PetalPath.legBar_mem_box`,
  `Published2.Links.PetalPath.legBar_mem_arch`: the strips meet the discs in their ends.
-/

noncomputable section

open scoped ContDiff
open Set Real

namespace Published2.Links.PetalPath

open Canon.BHMVPlanar (petalCell stripSquare)

/-! ### Levels and columns -/

/-- The levels of the picture, which fall from the cut. -/
def level (n : ℕ) : ℝ := 4 / 5 / (n + 1) - 181 / 100

theorem level_lt {m n : ℕ} (h : m < n) : level n < level m := by
  have h' : (m : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ h
  have := div_lt_div_of_pos_left (show (0 : ℝ) < 4 / 5 by norm_num) (by positivity) h'
  simp only [level]
  linarith

theorem level_le {m n : ℕ} (h : m ≤ n) : level n ≤ level m :=
  h.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (level_lt h).le

theorem level_zero : level 0 = -(101 / 100) := by norm_num [level]

theorem lt_level (n : ℕ) : -(181 / 100) < level n := by
  have : (0 : ℝ) < 4 / 5 / (n + 1) := by positivity
  simp only [level]
  linarith

/-- The columns of the picture, one on each side of a hole. -/
def column (t : ℕ) : ℝ := 3 * (t / 2 : ℕ) + if t % 2 = 0 then 9 / 8 else 15 / 8

theorem column_add_le_succ (t : ℕ) : column t + 3 / 4 ≤ column (t + 1) := by
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · have h1 : 2 * j / 2 = j := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have h3 : ¬(2 * j + 1) % 2 = 0 := by omega
    have h4 : 2 * j % 2 = 0 := by omega
    simp only [column, h1, h2, if_neg h3, if_pos h4]
    linarith
  · have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h3 : ¬(2 * j + 1) % 2 = 0 := by omega
    have h4 : (2 * j + 1 + 1) % 2 = 0 := by omega
    simp only [column, h1, h2, if_neg h3, if_pos h4]
    push_cast
    linarith

theorem column_succ_le (t : ℕ) : column (t + 1) ≤ column t + 9 / 4 := by
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · have h1 : 2 * j / 2 = j := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have h3 : ¬(2 * j + 1) % 2 = 0 := by omega
    have h4 : 2 * j % 2 = 0 := by omega
    simp only [column, h1, h2, if_neg h3, if_pos h4]
    linarith
  · have h1 : (2 * j + 1) / 2 = j := by omega
    have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have h3 : ¬(2 * j + 1) % 2 = 0 := by omega
    have h4 : (2 * j + 1 + 1) % 2 = 0 := by omega
    simp only [column, h1, h2, if_neg h3, if_pos h4]
    push_cast
    linarith

theorem column_mono : Monotone column :=
  monotone_nat_of_le_succ fun t => by linarith [column_add_le_succ t]

theorem column_add_le {s t : ℕ} (h : s < t) : column s + 3 / 4 ≤ column t :=
  (column_add_le_succ s).trans (column_mono h)

/-- The columns beside a hole. -/
theorem column_leg (j : ℕ) :
    column (2 * j + 1) = 3 * (j + 1) - 9 / 8 ∧ column (2 * j + 2) = 3 * (j + 1) + 9 / 8 := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 2) / 2 = j + 1 := by omega
  have h3 : ¬(2 * j + 1) % 2 = 0 := by omega
  have h4 : (2 * j + 2) % 2 = 0 := by omega
  simp only [column, h1, h2, if_neg h3, if_pos h4]
  push_cast
  constructor <;> ring

/-! ### The arch over a hole -/

/-- The point of the arch over the hole at `c` with the position `q.1` across and `q.2` along. -/
def archPoint (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c - (9 / 8 - q.1 / 20) * cos (max 0 (min q.2 π)),
    (9 / 8 - q.1 / 20) * sin (max 0 (min q.2 π)) + min q.2 0 + min (π - q.2) 0)

/-- The parameters of an arch. -/
def archSquare : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-(101 / 100)) (π + 101 / 100)

theorem continuous_archPoint (c : ℝ) : Continuous (archPoint c) := by
  unfold archPoint
  fun_prop

/-- The three parts of an arch. -/
theorem archPoint_cases (c : ℝ) (q : ℝ × ℝ) :
    (q.2 < 0 ∧ archPoint c q = (c - (9 / 8 - q.1 / 20), q.2)) ∨
    (q.2 ∈ Icc 0 π ∧ archPoint c q =
      (c - (9 / 8 - q.1 / 20) * cos q.2, (9 / 8 - q.1 / 20) * sin q.2)) ∨
    (π < q.2 ∧ archPoint c q = (c + (9 / 8 - q.1 / 20), π - q.2)) := by
  rcases lt_or_ge q.2 0 with h | h
  · left
    refine ⟨h, ?_⟩
    rw [archPoint, min_eq_left (h.le.trans pi_pos.le), max_eq_left h.le, min_eq_left h.le,
      min_eq_right (by linarith [pi_pos]), cos_zero, sin_zero]
    simp
  rcases le_or_gt q.2 π with h' | h'
  · right; left
    refine ⟨⟨h, h'⟩, ?_⟩
    rw [archPoint, min_eq_left h', max_eq_right h, min_eq_right h, min_eq_right (by linarith)]
    simp
  · right; right
    refine ⟨h', ?_⟩
    rw [archPoint, min_eq_right h'.le, max_eq_right pi_pos.le, min_eq_right h,
      min_eq_left (by linarith), cos_pi, sin_pi]
    exact Prod.ext (by simp only; ring) (by simp only; ring)

theorem archPoint_injOn (c : ℝ) : InjOn (archPoint c) archSquare := by
  rintro ⟨s, θ⟩ ⟨⟨hs1, hs2⟩, -⟩ ⟨s', θ'⟩ ⟨⟨hs1', hs2'⟩, -⟩ e
  simp only at hs1 hs2 hs1' hs2'
  have hr : 0 < 9 / 8 - s / 20 := by linarith
  have hr' : 0 < 9 / 8 - s' / 20 := by linarith
  rcases archPoint_cases c (s, θ) with ⟨h, e1⟩ | ⟨⟨h, h0⟩, e1⟩ | ⟨h, e1⟩ <;>
    rcases archPoint_cases c (s', θ') with ⟨h', e2⟩ | ⟨⟨h', h0'⟩, e2⟩ | ⟨h', e2⟩ <;>
    rw [e1, e2] at e <;> obtain ⟨ex, ey⟩ := Prod.ext_iff.1 e <;> simp only at ex ey h h'
  · exact Prod.ext (by simp only; linarith) ey
  · have := mul_nonneg hr'.le (sin_nonneg_of_nonneg_of_le_pi h' h0')
    linarith
  · linarith
  · have := mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi h h0)
    linarith
  · have ec : (9 / 8 - s / 20) * cos θ = (9 / 8 - s' / 20) * cos θ' := by linarith
    have er : (9 / 8 - s / 20) ^ 2 = (9 / 8 - s' / 20) ^ 2 := by
      have h1 := sin_sq_add_cos_sq θ
      have h2 := sin_sq_add_cos_sq θ'
      calc (9 / 8 - s / 20) ^ 2
          = ((9 / 8 - s / 20) * cos θ) ^ 2 + ((9 / 8 - s / 20) * sin θ) ^ 2 := by
            linear_combination -(9 / 8 - s / 20) ^ 2 * h1
        _ = ((9 / 8 - s' / 20) * cos θ') ^ 2 + ((9 / 8 - s' / 20) * sin θ') ^ 2 := by rw [ec, ey]
        _ = _ := by linear_combination (9 / 8 - s' / 20) ^ 2 * h2
    have er' : 9 / 8 - s / 20 = 9 / 8 - s' / 20 := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 er
    rw [er'] at ec
    exact Prod.ext (by simp only; linarith) (injOn_cos ⟨h, h0⟩ ⟨h', h0'⟩
      (mul_left_cancel₀ hr'.ne' ec))
  · have := mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi h h0)
    linarith
  · linarith
  · have := mul_nonneg hr'.le (sin_nonneg_of_nonneg_of_le_pi h' h0')
    linarith
  · exact Prod.ext (by simp only; linarith) (by simp only; linarith)

/-- An arch lies in the cell over its hole and reaches the cut in its two ends. -/
theorem archPoint_mem (c : ℝ) {q : ℝ × ℝ} (hq : q ∈ archSquare) :
    archPoint c q ∈ petalCell c ∧ ((archPoint c q).2 = -(101 / 100) →
      q.2 = -(101 / 100) ∨ q.2 = π + 101 / 100) := by
  obtain ⟨⟨hs1, hs2⟩, ht1, ht2⟩ := hq
  have hr : 1 < 9 / 8 - q.1 / 20 := by linarith
  have hr' : 9 / 8 - q.1 / 20 ≤ 5 / 4 := by linarith
  rcases archPoint_cases c q with ⟨h, e⟩ | ⟨⟨h, h0⟩, e⟩ | ⟨h, e⟩ <;> rw [e]
  · refine ⟨⟨?_, ⟨ht1, by simp only; linarith⟩, ?_⟩, .inl⟩
    · simp only
      rw [abs_le]
      constructor <;> linarith
    · simp only
      nlinarith [sq_nonneg (max q.2 0)]
  · have h1 := sin_nonneg_of_nonneg_of_le_pi h h0
    have h2 := mul_nonneg (by linarith : 0 ≤ 9 / 8 - q.1 / 20) h1
    have h3 := mul_le_of_le_one_right (by linarith : 0 ≤ 9 / 8 - q.1 / 20) (sin_le_one q.2)
    refine ⟨⟨?_, ⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩, fun e' => ?_⟩
    · simp only
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 9 / 8 - q.1 / 20)]
      exact (mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)).trans hr'
    · simp only
      rw [max_eq_left h2]
      have := sin_sq_add_cos_sq q.2
      have e3 : (c - (9 / 8 - q.1 / 20) * cos q.2 - c) ^ 2 + ((9 / 8 - q.1 / 20) * sin q.2) ^ 2 =
          (9 / 8 - q.1 / 20) ^ 2 := by linear_combination (9 / 8 - q.1 / 20) ^ 2 * this
      rw [e3]
      nlinarith
    · simp only at e'
      linarith
  · refine ⟨⟨?_, ⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩,
      fun e' => .inr (by simp only at e'; linarith)⟩
    · simp only
      rw [abs_le]
      constructor <;> linarith
    · simp only
      nlinarith [sq_nonneg (max (π - q.2) 0)]

theorem archPoint_left (c s : ℝ) :
    archPoint c (s, -(101 / 100)) = (c - 9 / 8 + s / 20, -(101 / 100)) := by
  rcases archPoint_cases c (s, -(101 / 100)) with ⟨-, e⟩ | ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩
  · rw [e]
    exact Prod.ext (by simp only; ring) rfl
  · norm_num at h
  · simp only at h
    linarith [pi_pos]

theorem archPoint_right (c s : ℝ) :
    archPoint c (s, π + 101 / 100) = (c + 9 / 8 - s / 20, -(101 / 100)) := by
  rcases archPoint_cases c (s, π + 101 / 100) with ⟨h, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨-, e⟩
  · simp only at h
    linarith [pi_pos]
  · simp only at h
    linarith
  · rw [e]
    exact Prod.ext (by simp only; ring) (by simp only; ring)

/-! ### Strips -/

/-- The vertical strip in the column `x` from the level `lo` to the level `hi`. -/
def bar (x lo hi : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (x + q.2 / 20, lo + q.1 * (hi - lo))

theorem contDiff_bar (x lo hi : ℝ) : ContDiff ℝ ∞ (bar x lo hi) := by
  unfold bar
  fun_prop

/-- A strip has a left inverse. -/
theorem bar_inverse {x lo hi : ℝ} (h : lo < hi) (q : ℝ × ℝ) :
    ((fun p : ℝ × ℝ => ((p.2 - lo) * (hi - lo)⁻¹, 20 * (p.1 - x))) (bar x lo hi q)) = q := by
  have : hi - lo ≠ 0 := (sub_pos.2 h).ne'
  refine Prod.ext ?_ ?_ <;> simp only [bar]
  · rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ this, mul_one]
  · ring

theorem bar_mem {x lo hi : ℝ} (h : lo < hi) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    |(bar x lo hi q).1 - x| ≤ 1 / 20 ∧ (bar x lo hi q).2 ∈ Icc lo hi ∧
      ((bar x lo hi q).2 = lo → q.1 = 0) ∧ ((bar x lo hi q).2 = hi → q.1 = 1) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
  have hp := sub_pos.2 h
  simp only [bar]
  refine ⟨?_, ⟨by nlinarith, by nlinarith⟩, fun e => ?_, fun e => ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · exact (mul_eq_zero.1 (by linarith : q.1 * (hi - lo) = 0)).resolve_right hp.ne'
  · exact mul_right_cancel₀ hp.ne' (by linarith)

theorem bar_zero (x lo hi s : ℝ) : bar x lo hi (0, s) = (x + s / 20, lo) := by simp [bar]

theorem bar_one (x lo hi s : ℝ) : bar x lo hi (1, s) = (x + s / 20, hi) := by simp [bar]

/-! ### The disc of a vertex -/

/-- How far the floor of a box with its lower window at `R` rises, as a part of its height. -/
def rise (R x : ℝ) : ℝ := max 0 (R - 1 / 20 - x) / 6

/-- How far the roof of a box with upper windows at `L` and `R` falls, as a part of its height. -/
def fall (L R x : ℝ) : ℝ := max 0 (min (x - L - 1 / 20) (R - 1 / 20 - x)) / 6

/-- The disc of a vertex with two windows above, at `L` and `R`, and one below, at `R`.  It reaches
its lowest and highest levels in the windows alone. -/
def windowBox (L R lo hi : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (L - 1 / 20) (R + 1 / 20) ∧
    q.2 ∈ Icc (lo + (hi - lo) * rise R q.1) (hi - (hi - lo) * fall L R q.1)}

variable {L R lo hi : ℝ}

theorem rise_eq_zero_iff {x : ℝ} : rise R x = 0 ↔ R - 1 / 20 ≤ x := by
  rw [rise, div_eq_zero_iff, or_iff_left (by norm_num), max_eq_left_iff, sub_nonpos]

theorem fall_eq_zero_iff {x : ℝ} : fall L R x = 0 ↔ x ≤ L + 1 / 20 ∨ R - 1 / 20 ≤ x := by
  rw [fall, div_eq_zero_iff, or_iff_left (by norm_num), max_eq_left_iff, min_le_iff]
  exact or_congr (by constructor <;> intro h <;> linarith) sub_nonpos

theorem rise_nonneg (R x : ℝ) : 0 ≤ rise R x := div_nonneg (le_max_left _ _) (by norm_num)

theorem fall_nonneg (L R x : ℝ) : 0 ≤ fall L R x := div_nonneg (le_max_left _ _) (by norm_num)

/-- The floor stays below the roof. -/
theorem rise_add_fall_lt {x : ℝ} (h : R ≤ L + 9 / 4) (hx : L - 1 / 20 ≤ x) :
    rise R x + fall L R x < 1 := by
  have h1 : max 0 (R - 1 / 20 - x) ≤ 9 / 4 := max_le (by norm_num) (by linarith)
  have h2 : max 0 (min (x - L - 1 / 20) (R - 1 / 20 - x)) ≤ 9 / 4 :=
    max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
  simp only [rise, fall]
  linarith

/-- The disc lies between its lowest and its highest level and reaches them in the windows. -/
theorem mem_windowBox (hlo : lo < hi) {q : ℝ × ℝ} (hq : q ∈ windowBox L R lo hi) :
    q.1 ∈ Icc (L - 1 / 20) (R + 1 / 20) ∧ q.2 ∈ Icc lo hi ∧ (q.2 = lo → |q.1 - R| ≤ 1 / 20) ∧
      (q.2 = hi → |q.1 - L| ≤ 1 / 20 ∨ |q.1 - R| ≤ 1 / 20) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have h5 := mul_nonneg (sub_nonneg.2 hlo.le) (rise_nonneg R q.1)
  have h6 := mul_nonneg (sub_nonneg.2 hlo.le) (fall_nonneg L R q.1)
  have h7 := (sub_pos.2 hlo).ne'
  refine ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩, fun e => ?_, fun e => ?_⟩
  · have := rise_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith : (hi - lo) * rise R q.1 = 0)
      ).resolve_left h7)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact (fall_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith : (hi - lo) * fall L R q.1 = 0)
      ).resolve_left h7)).imp (fun h => abs_le.2 ⟨by linarith, by linarith⟩)
        fun h => abs_le.2 ⟨by linarith, by linarith⟩

/-- The disc is an embedded rectangle. -/
theorem exists_windowBox_eq_image (h : R ≤ L + 9 / 4) (hlo : lo < hi) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, Continuous f ∧ InjOn f (Icc (L - 1 / 20) (R + 1 / 20) ×ˢ Icc 0 1) ∧
      f '' (Icc (L - 1 / 20) (R + 1 / 20) ×ˢ Icc 0 1) = windowBox L R lo hi := by
  refine ⟨fun q => (q.1, lo + (hi - lo) * rise R q.1 +
    q.2 * ((hi - lo) * (1 - rise R q.1 - fall L R q.1))), by unfold rise fall; fun_prop,
    fun q hq q' hq' e => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    rw [← e1] at e2
    have := mul_pos (sub_pos.2 hlo) (by linarith [rise_add_fall_lt h hq.1.1] :
      0 < 1 - rise R q.1 - fall L R q.1)
    exact Prod.ext e1 (mul_right_cancel₀ this.ne' (add_left_cancel e2))
  · ext q
    constructor
    · rintro ⟨p, ⟨hp, h0, h1⟩, rfl⟩
      have := mul_pos (sub_pos.2 hlo) (by linarith [rise_add_fall_lt h hp.1] :
        0 < 1 - rise R p.1 - fall L R p.1)
      exact ⟨hp, by simp only; nlinarith, by simp only; nlinarith⟩
    · rintro ⟨hp, h0, h1⟩
      have := mul_pos (sub_pos.2 hlo) (by linarith [rise_add_fall_lt h hp.1] :
        0 < 1 - rise R q.1 - fall L R q.1)
      refine ⟨(q.1, (q.2 - lo - (hi - lo) * rise R q.1) /
        ((hi - lo) * (1 - rise R q.1 - fall L R q.1))), ⟨hp, div_nonneg (by linarith) this.le,
          (div_le_one this).2 (by linarith)⟩, Prod.ext rfl ?_⟩
      simp only
      rw [div_mul_cancel₀ _ this.ne']
      ring

/-- The windows lie in the disc. -/
theorem window_mem_windowBox (hLR : L ≤ R) (h : R ≤ L + 9 / 4) (hlo : lo < hi) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (L + s / 20, hi) ∈ windowBox L R lo hi ∧ (R + s / 20, hi) ∈ windowBox L R lo hi ∧
      (R + s / 20, lo) ∈ windowBox L R lo hi := by
  obtain ⟨h1, h2⟩ := hs
  have key : ∀ x, L - 1 / 20 ≤ x → x ≤ R + 1 / 20 → (x ≤ L + 1 / 20 ∨ R - 1 / 20 ≤ x) →
      (x, hi) ∈ windowBox L R lo hi ∧ (R - 1 / 20 ≤ x → (x, lo) ∈ windowBox L R lo hi) := by
    intro x h3 h4 h5
    have h6 := rise_add_fall_lt h h3
    have h7 := fall_nonneg L R x
    refine ⟨⟨⟨h3, h4⟩, ?_, ?_⟩, fun h8 => ⟨⟨h3, h4⟩, ?_, ?_⟩⟩
    · simp only
      nlinarith
    · simp only [fall_eq_zero_iff.2 h5]
      linarith
    · simp only [rise_eq_zero_iff.2 h8]
      linarith
    · simp only [fall_eq_zero_iff.2 h5]
      linarith
  exact ⟨(key _ (by linarith) (by linarith) (.inl (by linarith))).1,
    (key _ (by linarith) (by linarith) (.inr (by linarith))).1,
    (key _ (by linarith) (by linarith) (.inr (by linarith))).2 (by linarith)⟩

/-! ### The picture -/

/-- The disc of a vertex of the path. -/
def box (g t : ℕ) : Set (ℝ × ℝ) :=
  windowBox (column (t - 1)) (column (min t (2 * g))) (level (2 * t + 2)) (level (2 * t + 1))

/-- The strip of an edge of the path. -/
def pathBar (t : ℕ) : ℝ × ℝ → ℝ × ℝ := bar (column t) (level (2 * t + 3)) (level (2 * t + 2))

/-- The strip of a leg. -/
def legBar (t : ℕ) : ℝ × ℝ → ℝ × ℝ := bar (column (t + 1)) (level (2 * t + 3)) (level 0)

/-- The windows of a disc are at most two columns apart. -/
theorem column_le_column_min {g t : ℕ} (ht : t ≤ 2 * g + 1) :
    column (t - 1) ≤ column (min t (2 * g)) ∧ column (min t (2 * g)) ≤ column (t - 1) + 9 / 4 :=
  ⟨column_mono (by omega), (column_mono (by omega)).trans (column_succ_le _)⟩

theorem pathBar_mem_box {g t s : ℕ} (ht : t ≤ 2 * g) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    pathBar t q ∈ box g s ↔ s = t ∧ q.1 = 1 ∨ s = t + 1 ∧ q.1 = 0 := by
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ :=
    bar_mem (x := column t) (level_lt (show 2 * t + 2 < 2 * t + 3 by omega)) hq
  constructor
  · intro h
    obtain ⟨-, ⟨h6, h7⟩, -⟩ := mem_windowBox (level_lt (by omega)) h
    have hs : s = t ∨ s = t + 1 := by
      by_contra! hs
      rcases lt_or_ge s t with h | h
      · have := level_lt (show 2 * s + 2 < 2 * t + 2 by omega)
        exact absurd (h6.trans h3) (not_le.2 this)
      · have := level_lt (show 2 * t + 3 < 2 * s + 1 by omega)
        exact absurd (h2.trans h7) (not_le.2 this)
    rcases hs with rfl | rfl
    · exact .inl ⟨rfl, h5 (h3.antisymm h6)⟩
    · exact .inr ⟨rfl, h4 (h7.antisymm h2)⟩
  · obtain ⟨q1, q2⟩ := q
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨h6, h7⟩ := column_le_column_min (g := g) (show s ≤ 2 * g + 1 by omega)
      rw [min_eq_left ht] at h6 h7
      rw [pathBar, bar_one, box, min_eq_left ht]
      exact (window_mem_windowBox h6 h7 (level_lt (by omega)) hq.2).2.2
    · obtain ⟨h6, h7⟩ := column_le_column_min (g := g) (show t + 1 ≤ 2 * g + 1 by omega)
      rw [pathBar, bar_zero]
      exact (window_mem_windowBox h6 h7 (level_lt (by omega)) hq.2).1

theorem legBar_mem_box {g t s : ℕ} (ht : t < 2 * g) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    legBar t q ∈ box g s ↔ s = t + 1 ∧ q.1 = 0 := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ :=
    bar_mem (x := column (t + 1)) (level_lt (show 0 < 2 * t + 3 by omega)) hq
  obtain ⟨h8, h9⟩ := abs_le.1 h1
  constructor
  · intro h
    obtain ⟨⟨-, h10⟩, ⟨h6, h7⟩, -⟩ := mem_windowBox (level_lt (by omega)) h
    obtain rfl : s = t + 1 := by
      by_contra! hs
      rcases lt_or_ge s (t + 1) with h | h
      · have := column_add_le (show min s (2 * g) < t + 1 by omega)
        simp only [legBar] at h10
        linarith
      · have := level_lt (show 2 * t + 3 < 2 * s + 1 by omega)
        exact absurd (h2.trans h7) (not_le.2 this)
    exact ⟨rfl, h4 (h7.antisymm h2)⟩
  · obtain ⟨q1, q2⟩ := q
    rintro ⟨rfl, rfl⟩
    obtain ⟨h6, h7⟩ := column_le_column_min (g := g) (show t + 1 ≤ 2 * g + 1 by omega)
    rw [min_eq_left (show t + 1 ≤ 2 * g from ht)] at h6 h7
    rw [legBar, bar_zero, box, min_eq_left (show t + 1 ≤ 2 * g from ht)]
    exact (window_mem_windowBox h6 h7 (level_lt (by omega)) hq.2).2.1

theorem legBar_mem_arch {t j : ℕ} {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    legBar t q ∈ archPoint (3 * (j + 1)) '' archSquare ↔ j = t / 2 ∧ q.1 = 1 := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ :=
    bar_mem (x := column (t + 1)) (level_lt (show 0 < 2 * t + 3 by omega)) hq
  obtain ⟨h8, h9⟩ := abs_le.1 h1
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨⟨h6, ⟨h7, -⟩, -⟩, -⟩ := archPoint_mem (3 * (j + 1)) hp
    rw [e] at h6 h7
    refine ⟨?_, h5 (h3.antisymm (level_zero.le.trans h7))⟩
    obtain ⟨h10, h11⟩ := abs_le.1 h6
    simp only [legBar] at h10 h11
    by_contra! hj
    rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
    · have hc := (column_leg i).1
      rw [Nat.mul_div_cancel_left i two_pos] at hj
      rcases lt_or_gt_of_ne hj with h | h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith
    · have hc : column (2 * i + 1 + 1) = _ := (column_leg i).2
      rw [show (2 * i + 1) / 2 = i by omega] at hj
      rcases lt_or_gt_of_ne hj with h | h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith
  · obtain ⟨q1, q2⟩ := q
    rintro ⟨rfl, rfl⟩
    rw [legBar, bar_one, level_zero]
    obtain ⟨h12, h13⟩ := hq.2
    rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
    · refine ⟨(q2, -(101 / 100)), ⟨⟨h12, h13⟩, le_rfl, by linarith [pi_pos]⟩, ?_⟩
      rw [archPoint_left, (column_leg i).1, Nat.mul_div_cancel_left i two_pos]
    · refine ⟨(-q2, π + 101 / 100), ⟨⟨by simp only at *; linarith, by simp only at *; linarith⟩,
        by linarith [pi_pos], le_rfl⟩, ?_⟩
      rw [archPoint_right, (column_leg i).2, show (2 * i + 1) / 2 = i by omega]
      exact Prod.ext (by simp only; ring) rfl

end Published2.Links.PetalPath
