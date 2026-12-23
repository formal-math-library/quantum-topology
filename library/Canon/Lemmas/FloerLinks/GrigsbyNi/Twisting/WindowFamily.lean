/-
Pushing the strands turned in the window.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowCurve
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.LoopPush

/-!
# Pushed strands turned in the window

The strands turned in the window in the planes through `x = μ a` are disjoint immersed curves off
the line `x = a`, `y = 0`, for every `μ`.  At `μ = 0` they are the straightened loop with turns,
which has the pattern of the loop along the paths.  So their images under the push are annularly
isotopic to the pushed loop.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.windowCurve_zero`: for `μ = 0` they are the straightened loop.
* `FloerLinks.GrigsbyNi.Twisting.exists_straightPush`: straightening keeps the annular class.
* `FloerLinks.GrigsbyNi.Twisting.exists_windowFamily`: turned strands and turned loops.
-/

open Braid Braid.ClosedBraid Knot Set Real
open FloerLinks.GrigsbyNi.Braiding
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m n l : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- The line lies to the right of the axis. -/
theorem pushLine_pos (hn : n ≤ m) : 0 < pushLine m n := by
  have : (n : ℝ) ≤ m := by exact_mod_cast hn
  unfold pushLine
  linarith

/-- No slot lies on the line. -/
theorem sub_ne_pushLine (k : Fin m) : (m : ℝ) - k.val ≠ pushLine m n := fun h => by
  have h2 : ((2 * n : ℕ) : ℝ) = ((2 * k.val + 1 : ℕ) : ℝ) := by
    unfold pushLine at h
    push_cast
    linarith
  have := Nat.cast_injective h2
  omega

/-- The configuration at the angle zero. -/
theorem pathLoop_window_zero (hn : n ≤ m) (N : ℤ) (k : Fin m) :
    pathLoopR (strandPerm w) (windowPath w n N) (windowDepth w) k 0 = (m : ℝ) - k.val ∧
      straightR w n N k 0 = (m : ℝ) - k.val := by
  have hp := isBraidPath_windowPath w hn N
  have h : pathLoopR (strandPerm w) (windowPath w n N) (windowDepth w) k 0 = (m : ℝ) - k.val := by
    rw [pathLoopR_of_mem_Icc hp k ⟨le_rfl, two_pi_pos.le⟩, hp.of_nonpos _ _ (by simp),
      Complex.natCast_re]
  exact ⟨h, by rw [straightR, h, straighten_zero (Fin.pos k), one_mul]⟩

/-- The straightened loop misses the line at the angle zero. -/
theorem baseOff_straight (hn : n ≤ m) (N : ℤ) (k : Fin m) :
    BaseOff (pushLine m n) 0 (straightR w n N k 0) (straightZ w n N k 0) := by
  rw [BaseOff, zero_mul, (pathLoop_window_zero hn N k).2, sub_ne_zero]
  exact sub_ne_pushLine k

/-- Straightened strands pass through a point once in the first turn. -/
theorem straightPoint_eq_imp (hm : 0 < m) (hn : n ≤ m) {k j : Fin m} {θ θ' : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) (hθ' : θ' ∈ Ico 0 (2 * π))
    (h : straightPoint w n k θ = straightPoint w n j θ') : k = j ∧ θ = θ' := by
  have hc := isConfLoop_straight (w := w) (n := n) hm hn 0
  obtain ⟨hp, q, hq⟩ := cyl_eq_cyl (hc.pos k θ) (hc.pos j θ') h
  have hlt : |(q : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, two_pi_pos]
  have hq0 : q = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  have he : θ = θ' := by
    rw [hq0, Int.cast_zero, zero_mul] at hq
    linarith
  subst he
  exact ⟨hc.inj θ k j (congrArg Prod.fst hp) (congrArg Prod.snd hp), rfl⟩

/-- **For `μ = 0` the turned strands are the straightened loop with turns.** -/
theorem windowCurve_zero (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) (θ : ℝ) :
    windowCurve w n N 0 k θ = cyl (straightR w n N k θ, straightZ w n N k θ) θ := by
  have hc := isConfLoop_straight (w := w) (n := n) hm hn N
  have hl : ∀ k θ, windowCurve w n N 0 k (θ + 2 * π) = windowCurve w n N 0 (strandPerm w k) θ :=
    windowCurve_add_two_pi hm hn N 0
  have hr : ∀ k θ, cyl (straightR w n N k (θ + 2 * π), straightZ w n N k (θ + 2 * π)) (θ + 2 * π) =
      cyl (straightR w n N (strandPerm w k) θ, straightZ w n N (strandPerm w k) θ) θ :=
    fun k θ => by
    rw [hc.shift_r, hc.shift_z]
    simpa using cyl_add_int_mul_two_pi
      (straightR w n N (strandPerm w k) θ, straightZ w n N (strandPerm w k) θ) θ 1
  obtain ⟨e1, hI⟩ := swept_eq_first_turn hl k θ
  obtain ⟨e2, -⟩ := swept_eq_first_turn
    (P := fun k θ => cyl (straightR w n N k θ, straightZ w n N k θ) θ) hr k θ
  refine e1.trans (Eq.trans ?_ e2.symm)
  generalize (strandPerm w ^ turns θ) k = k' at *
  generalize θ - turns θ * (2 * π) = x at *
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  obtain ⟨he1, -, -⟩ := windowEnd_bounds hm w
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  obtain ⟨-, -, -, hval⟩ := straightExcess_spec hm w
  obtain ⟨φ, rfl⟩ : ∃ φ, x = φ + 2 * π := ⟨x - 2 * π, by ring⟩
  rcases windowCurve_cases hm hn N 0 k' hI with ⟨⟨hp, hW⟩, h⟩ | ⟨hW, h⟩ <;> rw [h] <;>
    rw [add_sub_cancel_right] at *
  · have hφ : φ ∈ Ioo (-(π / 2)) 0 := ⟨by linarith [hW.1], by linarith [hW.2]⟩
    obtain ⟨h1, h2⟩ := straight_quarter (w := w) hn N k' hφ hp
    have hcos : cos φ ≠ 0 := (cos_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, pi_pos]⟩).ne'
    have hr0 : (0 : ℝ) < (m : ℝ) - (strandPerm w k').val := by
      have : ((strandPerm w k').val : ℝ) < m := by exact_mod_cast (strandPerm w k').2
      linarith
    rw [h1, h2, hval φ ⟨by linarith [hW.1], by linarith [hW.2]⟩, smoothTransition.zero_of_nonpos
      le_rfl]
    have hs : windowSlope (pushLine m n) 0 ((m : ℝ) - (strandPerm w k').val) φ = tan φ := by
      rw [windowSlope, zero_mul, sub_zero, mul_div_cancel_left₀ _ hr0.ne']
    ext i
    fin_cases i <;> simp [cyl, windowPoint, hs, cos_add_two_pi, sin_add_two_pi,
      tan_eq_sin_div_cos] <;> field_simp
  · -- off the window the turns change nothing
    have hp0 := isBraidPath_windowPath w hn 0
    have hpN := isBraidPath_windowPath w hn N
    have hI' : φ + 2 * π ∈ Icc 0 (2 * π) := ⟨hI.1, hI.2.le⟩
    have hsame : windowPath w n N k' (windowDepth w * ((φ + 2 * π) / (2 * π))) =
        windowPath w n 0 k' (windowDepth w * ((φ + 2 * π) / (2 * π))) := by
      rcases le_or_gt φ (windowLo w) with h1 | h1
      · have ht : windowDepth w * ((φ + 2 * π) / (2 * π)) ≤ windowStart w := by
          have e : windowLo w + 2 * π = 2 * π * (windowStart w / windowDepth w) := by
            unfold windowLo
            ring
          have hD : 0 < windowDepth w := by
            have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
            unfold windowDepth windowStart
            linarith
          calc windowDepth w * ((φ + 2 * π) / (2 * π))
              ≤ windowDepth w * ((windowLo w + 2 * π) / (2 * π)) := by gcongr
            _ = windowStart w := by rw [e]; field_simp
        rw [windowPath_of_le w n N k' ht, windowPath_of_le w n 0 k' ht]
      · have hq : φ + 2 * π ∈ Icc (3 * π / 2) (2 * π) := ⟨by linarith, hI.2.le⟩
        rw [windowPath_quarter N k' hq, windowPath_quarter 0 k' hq]
        by_cases hp : (strandPerm w k').val < n
        swap
        · simp [turnSlot, hp]
        have hend : windowEnd w < φ := not_le.1 fun h2 => hW ⟨hp, h1.le, h2⟩
        have hφ : -(π / 2) < φ ∧ φ < π / 2 := ⟨by linarith, by linarith [hI.2, pi_pos]⟩
        obtain ⟨j, hj⟩ := slopeTurns_eq_of_notMem w N (s := tan φ)
          (Or.inr (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hφ.2 (by linarith)).le)
        rw [slopeTurns, arctan_tan hφ.1 hφ.2, add_comm (2 * π) φ] at hj
        rw [hj, show windowTurns w 0 (windowDepth w * ((φ + 2 * π) / (2 * π))) = ((0 : ℤ) : ℝ) by
          simp [windowTurns], turnSlot_int, turnSlot_int]
    simp only [straightPoint, straightR, straightZ, pathLoopR_of_mem_Icc hp0 k' hI',
      pathLoopR_of_mem_Icc hpN k' hI', pathLoopZ_of_mem_Icc hp0 k' hI',
      pathLoopZ_of_mem_Icc hpN k' hI', hsame]

/-- In the window the turned strands move off the vertical plane. -/
theorem windowPoint_one_neg (hn : n ≤ m) (N : ℤ) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {p : Fin m}
    (hp : p.val < n) {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) 0) :
    windowPoint w n N μ p φ 1 < 0 ∧ 1 / 2 ≤ windowPoint w n N μ p φ 0 - μ * pushLine m n ∧
      windowPoint w n N μ p φ 1 = windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ *
        (windowPoint w n N μ p φ 0 - μ * pushLine m n) := by
  have hs := (windowSlope_bounds hp hn hμ (φ := φ)
    (tan_neg_of_neg_of_pi_div_two_lt hφ.2 hφ.1).le).2.trans_lt
      (tan_neg_of_neg_of_pi_div_two_lt hφ.2 hφ.1)
  have hX := (turnedRadius_mem hp
    (slopeTurns w N (windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ))).1
  have hμa := mul_le_of_le_one_left (pushLine_pos (m := m) hn).le hμ.2
  have ha : pushLine m n = (m : ℝ) - n + 1 / 2 := rfl
  have h0 : (1 / 2 : ℝ) ≤ windowPoint w n N μ p φ 0 - μ * pushLine m n := by
    simp only [windowPoint, Matrix.cons_val_zero]
    linarith
  have h1 : windowPoint w n N μ p φ 1 = windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ *
      (windowPoint w n N μ p φ 0 - μ * pushLine m n) := by
    simp [windowPoint]
  refine ⟨?_, h0, h1⟩
  rw [h1]
  exact mul_neg_of_neg_of_pos hs (by linarith)

/-- Two turned points agree only for one slot and one angle. -/
theorem windowPoint_eq_imp (hn : n ≤ m) (N : ℤ) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {p q : Fin m}
    (hp : p.val < n) (hq : q.val < n) {φ φ' : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) 0)
    (hφ' : φ' ∈ Ioo (-(π / 2)) 0) (h : windowPoint w n N μ p φ = windowPoint w n N μ q φ') :
    p = q ∧ φ = φ' := by
  obtain ⟨-, hX, h1⟩ := windowPoint_one_neg (w := w) hn N hμ hp hφ
  obtain ⟨-, -, h1'⟩ := windowPoint_one_neg (w := w) hn N hμ hq hφ'
  rw [← h, h1] at h1'
  have hs := mul_right_cancel₀ (by linarith) h1'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [windowPoint, Matrix.cons_val_zero, Matrix.cons_val, hs, turnedRadius, turnedHeight,
    add_right_inj, neg_inj] at h0 h2
  set T := 2 * π * slopeTurns w N (windowSlope (pushLine m n) μ ((m : ℝ) - q.val) φ')
  have hd : (m : ℝ) - p.val - centreRadius m n = (m : ℝ) - q.val - centreRadius m n := by
    linear_combination cos T * h0 + sin T * h2 -
      (((m : ℝ) - p.val - centreRadius m n) - ((m : ℝ) - q.val - centreRadius m n)) *
        sin_sq_add_cos_sq T
  have hpq : p = q := Fin.ext (by exact_mod_cast (show (p.val : ℝ) = q.val by linarith))
  subst hpq
  refine ⟨rfl, ?_⟩
  have hr : (0 : ℝ) < (m : ℝ) - p.val := by
    have : (p.val : ℝ) < m := by exact_mod_cast p.2
    linarith
  have hden := half_le_sub hp hμ hn
  unfold windowSlope at hs
  rw [div_left_inj' (by linarith), mul_right_inj' hr.ne'] at hs
  rw [← arctan_tan hφ.1 (by linarith [hφ.2, pi_pos]), hs,
    arctan_tan hφ'.1 (by linarith [hφ'.2, pi_pos])]

/-- A turned point is a point of the straightened strands only as that point. -/
theorem windowPoint_eq_straight (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {k j : Fin m} {θ θ' : ℝ} (hθ : θ ∈ Ico 0 (2 * π))
    (hθ' : θ' ∈ Ico 0 (2 * π))
    (hW : (strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w))
    (hW' : ¬((strandPerm w j).val < n ∧ θ' - 2 * π ∈ Icc (windowLo w) (windowEnd w)))
    (h : windowPoint w n N μ (strandPerm w k) (θ - 2 * π) = straightPoint w n j θ') :
    k = j ∧ θ = θ' := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  set φ := θ - 2 * π with hφdef
  have hφ : φ ∈ Ioo (-(π / 2)) 0 := ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩
  obtain ⟨-, hX, h1⟩ := windowPoint_one_neg (w := w) hn N hμ hW.1 hφ
  set s := windowSlope (pushLine m n) μ ((m : ℝ) - (strandPerm w k).val) φ with hsdef
  by_cases hs : s ∈ Ioo (tan (windowLo w)) (tan (windowHi w))
  · refine absurd (mem_window_of_slope hm hn j hθ' (b := μ * pushLine m n)
      ⟨mul_nonneg hμ.1 (pushLine_pos hn).le,
        mul_le_of_le_one_left (pushLine_pos hn).le hμ.2⟩ hs (Or.inl ?_) ?_) hW'
    · rw [← h]
      simpa [windowPoint] using (turnedRadius_mem hW.1 (slopeTurns w N s)).1
    · rw [← h]
      exact h1
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    obtain ⟨i, hi⟩ := slopeTurns_eq_of_notMem w N hs
    rw [windowPoint_eq_line hμ hn hW.1 hi, ← straightPoint_eq_line hm hn k
      ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩, hφdef, sub_add_cancel] at h
    exact straightPoint_eq_imp hm hn hθ hθ' h

/-- **Turned strands meet only as the permutation prescribes.** -/
theorem windowCurve_eq_imp (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k j : Fin m) (θ θ' : ℝ)
    (h : windowCurve w n N u k θ = windowCurve w n N u j θ') :
    ∃ i : ℤ, θ = θ' + i * (2 * π) ∧ (strandPerm w ^ i) k = j := by
  refine swept_eq_imp (windowCurve_add_two_pi hm hn N u)
    (fun k j θ hθ θ' hθ' h => ?_) k j θ θ' h
  have hμ : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  rcases windowCurve_cases hm hn N u k hθ with ⟨hW, e⟩ | ⟨hW, e⟩ <;>
    rcases windowCurve_cases hm hn N u j hθ' with ⟨hW', e'⟩ | ⟨hW', e'⟩ <;> rw [e, e'] at h
  · obtain ⟨h1, h2⟩ := windowPoint_eq_imp hn N hμ hW.1 hW'.1
      ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩ ⟨by linarith [hW'.2.1], by linarith [hW'.2.2]⟩ h
    exact ⟨(strandPerm w).injective h1, by linarith⟩
  · exact windowPoint_eq_straight hm hn N hμ hθ hθ' hW hW' h
  · obtain ⟨h1, h2⟩ := windowPoint_eq_straight hm hn N hμ hθ' hθ hW' hW h.symm
    exact ⟨h1.symm, h2.symm⟩
  · exact straightPoint_eq_imp hm hn hθ hθ' h

/-- Away from the straight angles the turned strands are the straightened ones nearby. -/
theorem windowCurve_eventuallyEq (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π))
    (h : ¬((strandPerm w k).val < n ∧ θ - 2 * π ∈ Ioo (straightLo w) (straightHi w))) :
    ∀ᶠ x in nhds θ, windowCurve w n N u k x = straightPoint w n k x := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  set ε := min (windowLo w - straightLo w) (straightHi w - windowEnd w)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ windowLo w - straightLo w := min_le_left _ _
  have hε2 : ε ≤ straightHi w - windowEnd w := min_le_right _ _
  filter_upwards [Ioo_mem_nhds (show θ - ε < θ by linarith) (show θ < θ + ε by linarith)]
    with x hx
  have hμ : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  suffices h0 : turnPatch (strandPerm w) (windowShift w n N (smoothTransition u)) k x = 0 by
    rw [windowCurve, h0, add_zero]
  unfold turnPatch
  set φ := x - turns x * (2 * π) - 2 * π with hφ
  by_cases hlo : φ ≤ windowLo w
  · exact windowShift_eq_zero hμ hn (Or.inl hlo)
  by_cases hhi : windowEnd w ≤ φ
  · exact windowShift_eq_zero hμ hn (Or.inr hhi)
  push Not at hlo hhi
  have hlt : |(turns x : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hθ.1, hθ.2, hx.1, hx.2, pi_pos]
  have ht : turns x = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  have hp : ¬(strandPerm w k).val < n := fun hp => h ⟨hp, by
    rw [hφ, ht, Int.cast_zero, zero_mul, sub_zero] at hlo hhi
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  rw [ht, zero_add, zpow_one, windowShift, if_neg fun h => hp h.1]

/-- **The turned strands are immersed.** -/
theorem deriv_windowCurve_ne_zero (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k : Fin m) (θ : ℝ) :
    deriv (windowCurve w n N u k) θ ≠ 0 := by
  refine swept_deriv_ne_zero (windowCurve_add_two_pi hm hn N u) (fun k θ hθ => ?_) k θ
  have hc := isConfLoop_straight (w := w) (n := n) hm hn 0
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  have hμ : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  by_cases h : (strandPerm w k).val < n ∧ θ - 2 * π ∈ Ioo (straightLo w) (straightHi w)
  · intro h0
    set μ := smoothTransition u with hμdef
    set b := μ * pushLine m n with hb
    set r := (m : ℝ) - (strandPerm w k).val with hr
    have hev : ∀ᶠ x in nhds θ, windowCurve w n N u k x =
        windowPoint w n N μ (strandPerm w k) (x - 2 * π) := by
      filter_upwards [Ioo_mem_nhds (show straightLo w + 2 * π < θ by linarith [h.2.1])
        (show θ < straightHi w + 2 * π by linarith [h.2.2])] with x hx
      have := windowCurve_eq_point (w := w) hm hn N u k
        (φ := x - 2 * π) ⟨by linarith [hx.1], by linarith [hx.2]⟩ h.1
      rwa [sub_add_cancel] at this
    have hd : HasDerivAt (windowCurve w n N u k) 0 θ := h0 ▸
      ((ContDiff.comp (g := fun y : ℝ × ℝ => windowCurve w n N y.1 k y.2)
        (f := fun x : ℝ => (u, x)) (contDiff_windowCurve hm hn N k)
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt
    have hd' : HasDerivAt (fun x => windowPoint w n N μ (strandPerm w k) (x - 2 * π)) 0 θ :=
      hd.congr_of_eventuallyEq (hev.mono fun x hx => hx.symm)
    have hcoord : ∀ i : Fin 3, HasDerivAt
        (fun x => windowPoint w n N μ (strandPerm w k) (x - 2 * π) i) 0 θ := fun i => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ hd'
      rwa [map_zero] at this
    have hφ : θ - 2 * π ∈ Ioo (-(π / 2)) 0 := ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    have hcos := cos_pos_of_mem_Ioo
      (show θ - 2 * π ∈ Ioo (-(π / 2)) (π / 2) from ⟨hφ.1, by linarith [hφ.2, pi_pos]⟩)
    have hs : HasDerivAt (fun x => windowSlope (pushLine m n) μ r (x - 2 * π))
        (r * (1 / cos (θ - 2 * π) ^ 2) / (r - b)) θ :=
      (((hasDerivAt_tan hcos.ne').comp_sub_const θ (2 * π)).const_mul r).div_const _
    have hy : HasDerivAt (fun x => windowSlope (pushLine m n) μ r (x - 2 * π) *
        (windowPoint w n N μ (strandPerm w k) (x - 2 * π) 0 - b))
        (r * (1 / cos (θ - 2 * π) ^ 2) / (r - b) *
          (windowPoint w n N μ (strandPerm w k) (θ - 2 * π) 0 - b)) θ := by
      simpa using hs.fun_mul ((hcoord 0).sub_const b)
    have hy0 : HasDerivAt (fun x => windowSlope (pushLine m n) μ r (x - 2 * π) *
        (windowPoint w n N μ (strandPerm w k) (x - 2 * π) 0 - b)) 0 θ := by
      simpa [windowPoint, hb, hr] using hcoord 1
    obtain ⟨-, hX, -⟩ := windowPoint_one_neg (w := w) hn N hμ h.1 hφ
    have hden := half_le_sub h.1 hμ hn
    have hr0 : 0 < r := by
      have : ((strandPerm w k).val : ℝ) < m := by exact_mod_cast (strandPerm w k).2
      rw [hr]
      linarith
    refine (?_ : (0 : ℝ) < _).ne' (hy.unique hy0)
    exact mul_pos (div_pos (by positivity) (by rw [hr, hb]; linarith)) (by rw [hb]; linarith)
  · rw [Filter.EventuallyEq.deriv_eq (windowCurve_eventuallyEq hm hn N u k hθ h)]
    have := deriv_cyl_ne_zero (P := fun x => (straightR w n 0 k x, straightZ w n 0 k x))
      ((hc.contDiff_r k).prodMk (hc.contDiff_z k)) (hc.pos k) one_pos θ
    simp only [one_mul] at this
    exact this

/-- **The turned strands miss the line.** -/
theorem windowCurve_notMem (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k : Fin m) (θ : ℝ) :
    windowCurve w n N u k θ ∉ obstacle (pushLine m n) 0 := by
  obtain ⟨h1, hI⟩ := swept_eq_first_turn (windowCurve_add_two_pi hm hn N u) k θ
  rw [h1]
  generalize (strandPerm w ^ turns θ) k = k' at *
  generalize θ - turns θ * (2 * π) = x at *
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  rcases windowCurve_cases hm hn N u k' hI with ⟨⟨hp, hW⟩, h⟩ | ⟨-, h⟩ <;> rw [h]
  · have := (windowPoint_one_neg (w := w) hn N
      ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ hp
      (φ := x - 2 * π) ⟨by linarith [hW.1], by linarith [hW.2]⟩).1
    exact fun h0 => this.ne h0.1
  · exact cyl_notMem_obstacle (pushLine_pos hn) le_rfl (isConfLoop_straight hm hn 0)
      (baseOff_straight hn 0) _ _

/-- **Straightening keeps the annular class.** -/
theorem exists_straightPush (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {f : Fin l → Fin m}
    (hf : ∀ k, ∃! c, (strandPerm w).SameCycle (f c) k)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hK : IsLoopPush (pushLine m n) 0 (strandPerm w)
      (pathLoopR (strandPerm w) (windowPath w n N) (windowDepth w))
      (pathLoopZ (strandPerm w) (windowPath w n N) (windowDepth w)) f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsLoopPush (pushLine m n) 0 (strandPerm w) (straightR w n N) (straightZ w n N) f K' ∧
        K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  have hc := isConfLoop_pathLoop (isBraidPath_windowPath w hn N) (injective_windowPath w n N)
  obtain ⟨-, -, hpos, -⟩ := straightExcess_spec hm w
  refine exists_segment_move hc (isConfLoop_straight hm hn N) (fun θ k j hkj => ?_)
    (pushLine_pos hn) le_rfl (pushLine_pos hn) le_rfl (fun u _ k => ?_) hf hK
  · refine (hc.ne_or_ne θ hkj).imp (fun h => ?_) fun h => mul_self_pos.2 (sub_ne_zero.2 h)
    have hκ : 0 < straighten w (strandPerm w) k θ := hpos _
    rw [straightR, straightR, show straighten w (strandPerm w) j θ =
      straighten w (strandPerm w) k θ from rfl, ← mul_sub, mul_left_comm]
    exact mul_pos hκ (mul_self_pos.2 (sub_ne_zero.2 h))
  · rw [BaseOff, (pathLoop_window_zero hn N k).1, (pathLoop_window_zero hn N k).2]
    have := sub_ne_zero.2 (sub_ne_pushLine (n := n) k)
    ring_nf at this ⊢
    exact this

/-- **The pushed turned strands and the pushed loop with turns.** -/
theorem exists_windowFamily (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {f : Fin l → Fin m}
    (hf : ∀ k, ∃! c, (strandPerm w).SameCycle (f c) k)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hK : IsLoopPush (pushLine m n) 0 (strandPerm w)
      (pathLoopR (strandPerm w) (windowPath w n N) (windowDepth w))
      (pathLoopZ (strandPerm w) (windowPath w n N) (windowDepth w)) f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ i t, K' i t = pushMap (pushLine m n) 0
        (windowCurve w n N 1 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t))) ∧
      K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  obtain ⟨K₀, hK₀, -, hiso⟩ := exists_straightPush hm hn N hf hK
  set σ := strandPerm w
  have hder : ∀ u c t, deriv (fun t => windowCurve w n N u (f c)
      (Function.minimalPeriod σ (f c) * t)) t ≠ 0 := fun u c =>
    deriv_sweptCurve_ne_zero σ (windowCurve w n N u) (f c)
      (deriv_windowCurve_ne_zero hm hn N u (f c))
  have hper : ∀ u c, Function.Periodic (fun t => windowCurve w n N u (f c)
      (Function.minimalPeriod σ (f c) * t)) (2 * π) := fun u c =>
    periodic_sweptCurve σ _ (windowCurve_add_two_pi hm hn N u) (f c)
  have hinj : ∀ u (i j : Fin l) (s t : ℝ),
      windowCurve w n N u (f i) (Function.minimalPeriod σ (f i) * s) =
        windowCurve w n N u (f j) (Function.minimalPeriod σ (f j) * t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun u i j s t =>
    sweptCurve_eq_imp σ (windowCurve w n N u) (windowCurve_eq_imp hm hn N u) hf
  have hjoint : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      windowCurve w n N p.1 (f c) (Function.minimalPeriod σ (f c) * p.2) := fun c =>
    ContDiff.comp (g := fun y : ℝ × ℝ => windowCurve w n N y.1 (f c) y.2)
      (f := fun p : ℝ × ℝ => (p.1, (Function.minimalPeriod σ (f c) : ℝ) * p.2))
      (contDiff_windowCurve hm hn N (f c)) (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  obtain ⟨M, hM⟩ : ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l, ∀ c t,
      M c t = windowCurve w n N 1 (f c) (Function.minimalPeriod σ (f c) * t) :=
    ⟨Link.ofContDiff _ (fun c => ContDiff.comp
        (g := fun p : ℝ × ℝ => windowCurve w n N p.1 (f c) (Function.minimalPeriod σ (f c) * p.2))
        (f := fun t : ℝ => ((1 : ℝ), t)) (hjoint c) (contDiff_const.prodMk contDiff_id))
      (hper 1) (hder 1) (hinj 1), fun _ _ => rfl⟩
  obtain ⟨K', hK', hann⟩ := exists_push (a := pushLine m n) (ε := 0) M
    fun c t => hM c t ▸ windowCurve_notMem hm hn N 1 _ _
  refine ⟨K', fun c t => by rw [hK', hM], hann, hiso.trans ?_⟩
  exact annularIsotopic_of_pushFamily
    (fun u c t => windowCurve w n N u (f c) (Function.minimalPeriod σ (f c) * t)) hjoint
    (fun u _ => hper u) (fun u _ => hder u) (fun u _ => hinj u)
    (a := fun _ => pushLine m n) (ε := fun _ => 0) contDiff_const contDiff_const
    (fun u _ c t => windowCurve_notMem hm hn N u _ _)
    (fun c t => by rw [hK₀ c t, windowCurve_zero hm hn]) (fun c t => by rw [hK', hM])

end FloerLinks.GrigsbyNi.Twisting
