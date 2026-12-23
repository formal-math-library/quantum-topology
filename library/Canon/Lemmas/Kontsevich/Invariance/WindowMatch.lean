/-
Knots that differ inside a window: lemmas on windows and zigzag patterns, and the step between
two knots with the same zigzag pattern.
-/
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Kontsevich.Invariance.Segment
import Canon.Lemmas.Knot.Morse

/-!
# Matching two knots in a window

Two Morse knots that are modifications of one knot inside a window, near enough to it, and whose
heights have the same zigzag pattern on the window, are the two ends of one step
(`Kontsevich.Invariance.morseStep_of_same_pattern`): the segment between them is a family of
Morse knots with pairwise different critical values.  The file also has the small facts on
windows and on zigzag patterns that the geometry of a birth uses.

## Main results

* `IsWindowModif.height_eq_of_out`, `IsWindowBase.of_modif`, `IsWindowModif.trans`: knots that
  differ inside a window.
* `HasZigzagPattern.sign_deriv_eq`, `HasZigzagPattern.eq_or_eq`, `HasZigzagPattern.mul_sub_pos`,
  `HasZigzagPattern.of_eq_inner`: zigzag patterns.
* `morseStep_of_same_pattern`: the matching step.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Knots that differ in a window -/

/-- Near a parameter that is outside a window, up to the period, a modification of a knot
inside the window has the height of the knot and the same derivative of the height. -/
theorem IsWindowModif.height_eq_of_out {K₀ K : Knot3} {s₀ r ν₀ ν₁ κ c₀ η : ℝ} (hr : 0 < r)
    (h : IsWindowModif K₀ K s₀ r ν₀ ν₁ κ c₀ η) {t : ℝ}
    (ht : ∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀|) :
    K.height 0 t = K₀.height 0 t ∧ deriv (K.height 0) t = deriv (K₀.height 0) t := by
  have hev : K.height 0 =ᶠ[nhds t] K₀.height 0 := by
    have hball : Metric.ball t (r / 4) ∈ nhds t := Metric.ball_mem_nhds t (by positivity)
    filter_upwards [hball] with t' ht'
    have h1 : K 0 t' = K₀ 0 t' := by
      refine h.eq_out t' fun k => ?_
      have h2 := ht k
      rw [Metric.mem_ball, Real.dist_eq] at ht'
      have h3 : |t + k * (2 * Real.pi) - s₀| ≤
          |t' + k * (2 * Real.pi) - s₀| + |t' - t| := by
        have h4 : t + k * (2 * Real.pi) - s₀ = (t' + k * (2 * Real.pi) - s₀) - (t' - t) := by
          ring
        rw [h4]
        exact abs_sub _ _
      linarith
    change K 0 t' 2 = K₀ 0 t' 2
    rw [h1]
  exact ⟨hev.eq_of_nhds, hev.deriv_eq⟩

/-- A modification of a knot inside a window that stays nearer to the knot than the window is
separated from the rest has the same window, with a smaller distance. -/
theorem IsWindowBase.of_modif {K₀ K : Knot3} {s₀ r d c₀ η ν₀ ν₁ κ : ℝ}
    (hB : IsWindowBase K₀ s₀ r d c₀ η) (h : IsWindowModif K₀ K s₀ r ν₀ ν₁ κ c₀ η)
    (hκ : κ < d) : IsWindowBase K s₀ r (d - κ) c₀ η where
  r_pos := hB.r_pos
  r_lt := hB.r_lt
  d_pos := by linarith
  sep := by
    intro s hs t ht
    have h1 : K 0 t = K₀ 0 t :=
      h.eq_out t fun k => le_trans (by linarith [hB.r_pos]) (ht k)
    have h2 := hB.sep s hs t ht
    have h3 := h.close s
    have h4 : dist (K₀ 0 s) (K₀ 0 t) ≤ dist (K₀ 0 s) (K 0 s) + dist (K 0 s) (K₀ 0 t) :=
      dist_triangle _ _ _
    rw [dist_comm (K₀ 0 s) (K 0 s)] at h4
    rw [h1]
    linarith
  level := by
    intro t ht h0
    obtain ⟨h1, h2⟩ := h.height_eq_of_out hB.r_pos (t := t) fun k => (ht k).le
    rw [h1]
    exact hB.level t ht (h2 ▸ h0)

/-! ### Zigzag patterns -/

/-- Two numbers whose products with one number are positive have the same sign. -/
theorem sign_eq_of_mul_pos {β a a' : ℝ} (h : 0 < β * a) (h' : 0 < β * a') :
    SignType.sign a = SignType.sign a' := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [sign_pos h2, sign_pos h4]
  · exact absurd h1 (not_lt.2 h3.le)
  · exact absurd h3 (not_lt.2 h1.le)
  · rw [sign_neg h2, sign_neg h4]

/-- Two knots whose heights have the same zigzag pattern on a window have derivatives of the
height of the same sign at every parameter of the window. -/
theorem HasZigzagPattern.sign_deriv_eq {K K' : Knot3} {s₀ r β x₁ x₂ : ℝ}
    (h : HasZigzagPattern K s₀ r β x₁ x₂) (h' : HasZigzagPattern K' s₀ r β x₁ x₂) {s : ℝ}
    (hs1 : s₀ - r ≤ s) (hs2 : s ≤ s₀ + r) :
    SignType.sign (deriv (K'.height 0) s) = SignType.sign (deriv (K.height 0) s) := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨-, -, -, h4', h5', h6', h7', h8'⟩ := h'
  rcases lt_trichotomy s x₁ with hlt | rfl | hgt
  · exact sign_eq_of_mul_pos (h6' s hs1 hlt) (h6 s hs1 hlt)
  · rw [h4, h4']
  · rcases lt_trichotomy s x₂ with hlt | rfl | hgt'
    · have a1 := h7 s hgt hlt
      have a2 := h7' s hgt hlt
      exact sign_eq_of_mul_pos (β := -β) (by linarith) (by linarith)
    · rw [h5, h5']
    · exact sign_eq_of_mul_pos (h8' s hgt' hs2) (h8 s hgt' hs2)

/-- The critical points of the height in a window with a zigzag pattern are the two critical
points of the pattern. -/
theorem HasZigzagPattern.eq_or_eq {K : Knot3} {s₀ r β x₁ x₂ : ℝ}
    (h : HasZigzagPattern K s₀ r β x₁ x₂) {s : ℝ} (hs1 : s₀ - r ≤ s) (hs2 : s ≤ s₀ + r)
    (h0 : deriv (K.height 0) s = 0) : s = x₁ ∨ s = x₂ := by
  obtain ⟨-, -, -, -, -, h6, h7, h8⟩ := h
  rcases lt_trichotomy s x₁ with hlt | rfl | hgt
  · have := h6 s hs1 hlt
    rw [h0, mul_zero] at this
    exact absurd this (lt_irrefl _)
  · exact Or.inl rfl
  · rcases lt_trichotomy s x₂ with hlt | rfl | hgt'
    · have := h7 s hgt hlt
      rw [h0, mul_zero] at this
      exact absurd this (lt_irrefl _)
    · exact Or.inr rfl
    · have := h8 s hgt' hs2
      rw [h0, mul_zero] at this
      exact absurd this (lt_irrefl _)

/-- In a zigzag pattern the two critical values differ, in the direction given by `β`. -/
theorem HasZigzagPattern.mul_sub_pos {K : Knot3} {s₀ r β x₁ x₂ : ℝ}
    (h : HasZigzagPattern K s₀ r β x₁ x₂) : 0 < β * (K.height 0 x₁ - K.height 0 x₂) := by
  obtain ⟨-, h2, -, -, -, -, h7, -⟩ := h
  have hd : Differentiable ℝ (K.height 0) := (K.contDiff_height 0).differentiable (by simp)
  have hanti : StrictAntiOn (fun s => β * K.height 0 s) (Icc x₁ x₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuous_const.mul hd.continuous).continuousOn) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [deriv_const_mul _ (hd x)]
    exact h7 x hx.1 hx.2
  have := hanti (left_mem_Icc.2 h2.le) (right_mem_Icc.2 h2.le) h2
  simp only at this
  linarith

/-- A knot that coincides on the inner half of a window with a knot whose height has a zigzag
pattern with critical points in the open inner half, and whose height has derivative of the
sign of `β` on the collar, has the same zigzag pattern. -/
theorem HasZigzagPattern.of_eq_inner {K K₁ : Knot3} {s₀ r β x₁ x₂ : ℝ}
    (h : HasZigzagPattern K s₀ r β x₁ x₂) (hin : ∀ s, |s - s₀| ≤ r / 2 → K₁ 0 s = K 0 s)
    (hcol : ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r → 0 < β * deriv (K₁.height 0) s)
    (hx₁ : |x₁ - s₀| < r / 2) (hx₂ : |x₂ - s₀| < r / 2) : HasZigzagPattern K₁ s₀ r β x₁ x₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have key : ∀ s, |s - s₀| < r / 2 → deriv (K₁.height 0) s = deriv (K.height 0) s := by
    intro s hs
    have hev : K₁.height 0 =ᶠ[nhds s] K.height 0 := by
      have hball : Metric.ball s (r / 2 - |s - s₀|) ∈ nhds s :=
        Metric.ball_mem_nhds s (by linarith)
      filter_upwards [hball] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h9 : |t - s₀| ≤ |t - s| + |s - s₀| := by
        have : t - s₀ = (t - s) + (s - s₀) := by ring
        rw [this]
        exact abs_add_le _ _
      change K₁ 0 t 2 = K 0 t 2
      rw [hin t (by linarith)]
    exact hev.deriv_eq
  rw [abs_lt] at hx₁ hx₂
  refine ⟨h1, h2, h3, (key x₁ (abs_lt.2 hx₁)).trans h4, (key x₂ (abs_lt.2 hx₂)).trans h5,
    ?_, ?_, ?_⟩
  · intro s hs1 hs2
    rcases lt_or_ge (|s - s₀|) (r / 2) with hlt | hge
    · rw [key s hlt]
      exact h6 s hs1 hs2
    · exact hcol s hge (abs_le.2 ⟨by linarith, by linarith⟩)
  · intro s hs1 hs2
    rw [key s (abs_lt.2 ⟨by linarith, by linarith⟩)]
    exact h7 s hs1 hs2
  · intro s hs1 hs2
    rcases lt_or_ge (|s - s₀|) (r / 2) with hlt | hge
    · rw [key s hlt]
      exact h8 s hs1 hs2
    · exact hcol s hge (abs_le.2 ⟨by linarith, by linarith⟩)

/-! ### The matching step -/

/-- A real number outside a closed interval around `s₀` is at a distance larger than the radius
from `s₀`. -/
theorem lt_abs_sub_of_notMem_Icc {x s₀ a : ℝ} (h : x ∉ Icc (s₀ - a) (s₀ + a)) :
    a < |x - s₀| := by
  by_contra hle
  rw [not_lt, abs_le] at hle
  exact h ⟨by linarith [hle.1], by linarith [hle.2]⟩

/-- A real number outside an open interval around `s₀` is at a distance at least the radius
from `s₀`. -/
theorem le_abs_sub_of_notMem_Ioo {x s₀ a : ℝ} (h : x ∉ Ioo (s₀ - a) (s₀ + a)) :
    a ≤ |x - s₀| := by
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact h ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-- A modification of a modification of a knot inside a window is a modification of the knot;
the distances add. -/
theorem IsWindowModif.trans {K₀ K K' : Knot3} {s₀ r ν₀ ν₁ κ κ' c₀ η : ℝ}
    (h : IsWindowModif K₀ K s₀ r ν₀ ν₁ κ c₀ η) (h' : IsWindowModif K K' s₀ r ν₀ ν₁ κ' c₀ η) :
    IsWindowModif K₀ K' s₀ r ν₀ ν₁ (κ' + κ) c₀ η where
  eq_out s hs := (h'.eq_out s hs).trans (h.eq_out s hs)
  graph := h'.graph
  close s := lt_of_le_of_lt (dist_triangle _ (K 0 s) _) (add_lt_add (h'.close s) (h.close s))
  level := h'.level

/-- **Matching.**  Two Morse knots that are modifications of one knot inside a window, near
enough to it, and whose heights have the same zigzag pattern on the window, are the two ends of
one step, if the first has pairwise different critical values. -/
theorem morseStep_of_same_pattern {K₀ K₁ K₂ : Knot3} {s₀ r d c₀ η ν₀ ν₁ β x₁ x₂ κ₁ κ₂ : ℝ}
    (hB : IsWindowBase K₀ s₀ r d c₀ η) (h₁ : IsWindowModif K₀ K₁ s₀ r ν₀ ν₁ κ₁ c₀ η)
    (h₂ : IsWindowModif K₀ K₂ s₀ r ν₀ ν₁ κ₂ c₀ η) (hκ : 2 * κ₁ + κ₂ ≤ d) (hM₁ : K₁.IsMorse)
    (hM₂ : K₂.IsMorse) (hS₁ : HasDistinctCriticalValues K₁)
    (hp₁ : HasZigzagPattern K₁ s₀ r β x₁ x₂) (hp₂ : HasZigzagPattern K₂ s₀ r β x₁ x₂) :
    MorseStep K₁ K₂ := by
  have hr := hB.r_pos
  have hr1 := hB.r_lt
  have hpi := Real.two_le_pi
  have hin : ∀ s ∈ Icc (s₀ - r) (s₀ + r), |s - s₀| ≤ r :=
    fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hin' : ∀ s ∈ Icc (s₀ - 3 * r / 4) (s₀ + 3 * r / 4), |s - s₀| ≤ 3 * r / 4 :=
    fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine morseStep_of_eq_off_window (A := s₀ - r) (A' := s₀ - 3 * r / 4)
    (B' := s₀ + 3 * r / 4) (B := s₀ + r) (by linarith) (by linarith) (by linarith)
    (by linarith) hM₁ hM₂ hS₁ ?_ (ν₀ := ν₀) (ν₁ := ν₁) (fun s hs => h₁.graph s (hin s hs))
    (fun s hs => h₂.graph s (hin s hs)) (d := d - κ₁) ?_ ?_
    (fun s hs => hp₁.sign_deriv_eq hp₂ hs.1 hs.2) (c₀ := c₀) (η := η)
    (fun s hs => h₁.level s (hin s hs)) (fun s hs => h₂.level s (hin s hs)) ?_ ?_
  · intro s hs
    have hk : ∀ k : ℤ, 3 * r / 4 ≤ |s + k * (2 * Real.pi) - s₀| :=
      fun k => (lt_abs_sub_of_notMem_Icc (hs k)).le
    rw [h₂.eq_out s hk, h₁.eq_out s hk]
  · intro s hs t ht
    have htk : ∀ k : ℤ, r ≤ |t + k * (2 * Real.pi) - s₀| :=
      fun k => le_abs_sub_of_notMem_Ioo (ht k)
    have e1 : K₁ 0 t = K₀ 0 t := h₁.eq_out t fun k => le_trans (by linarith) (htk k)
    have e2 := hB.sep s (hin' s hs) t htk
    have e3 := h₁.close s
    have e4 : dist (K₀ 0 s) (K₀ 0 t) ≤ dist (K₀ 0 s) (K₁ 0 s) + dist (K₁ 0 s) (K₀ 0 t) :=
      dist_triangle _ _ _
    rw [dist_comm (K₀ 0 s) (K₁ 0 s)] at e4
    rw [e1]
    linarith
  · intro s _
    have e1 := h₂.close s
    have e2 := h₁.close s
    have e3 : dist (K₂ 0 s) (K₁ 0 s) ≤ dist (K₂ 0 s) (K₀ 0 s) + dist (K₀ 0 s) (K₁ 0 s) :=
      dist_triangle _ _ _
    rw [dist_comm (K₀ 0 s) (K₁ 0 s)] at e3
    linarith
  · intro s hs h0
    have hk : ∀ k : ℤ, r < |s + k * (2 * Real.pi) - s₀| :=
      fun k => lt_abs_sub_of_notMem_Icc (hs k)
    obtain ⟨e1, e2⟩ := h₁.height_eq_of_out hr (t := s) fun k => (hk k).le
    rw [e1]
    exact hB.level s hk (e2 ▸ h0)
  · intro x hx x' hx' hlt h0 h0'
    have a := hp₁.mul_sub_pos
    have b := hp₂.mul_sub_pos
    rcases hp₁.eq_or_eq hx.1 hx.2 h0 with e1 | e1 <;>
      rcases hp₁.eq_or_eq hx'.1 hx'.2 h0' with e2 | e2
    · rw [e1, e2] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [e1, e2]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos a with ⟨hβ, ha⟩ | ⟨hβ, ha⟩ <;>
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos b with ⟨hβ', hb⟩ | ⟨hβ', hb⟩
      · exact mul_pos ha hb
      · exact absurd hβ (not_lt.2 hβ'.le)
      · exact absurd hβ' (not_lt.2 hβ.le)
      · exact mul_pos_of_neg_of_neg ha hb
    · rw [e1, e2] at hlt
      exact absurd hlt (not_lt.2 hp₁.2.1.le)
    · rw [e1, e2] at hlt
      exact absurd hlt (lt_irrefl _)

end Invariance

end Kontsevich

end
