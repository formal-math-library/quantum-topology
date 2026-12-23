/-
The loop which results from smoothing a crossing of two straight strands.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Raised

/-!
# The smoothing of a crossing of a loop

After the crossing the two strands have exchanged their continuations, and near it they are the
two rounded corners, at one height.  This is a loop with the monodromy `π * swap a b`.

## Main results

* `Homfly.TorusLoop.CrossingScale.isLoop_smooth`,
  `Homfly.TorusLoop.CrossingScale.isWidth_smooth`.
* `Homfly.TorusLoop.CrossingScale.smooth_left`, `Homfly.TorusLoop.CrossingScale.smooth_right`,
  `Homfly.TorusLoop.CrossingScale.smooth_mid`: the strands of the smoothing.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein Set
open scoped ContDiff Topology

variable {n : ℕ}

namespace CrossingScale

variable {π : Equiv.Perm (Fin n)} {m : Fin n → ℤ} {y h : Fin n → ℝ → ℝ}
  (C : CrossingScale π m y h)

/-- The exchange of the two strands. -/
def sw : Equiv.Perm (Fin n) := Equiv.swap C.a C.b

/-- The angles of the smoothing near the crossing. -/
def midY (k : Fin n) (θ : ℝ) : ℝ :=
  y k θ + C.sgn k * C.sgn k * (C.Y₀ + (C.p + C.q) / 2 * (θ - C.θ₀) +
    C.sgn k * ((C.q - C.p) / 2) * C.c * smoothAbs (C.coord θ) - y k θ)

/-- The heights of the smoothing near the crossing. -/
def midH (k : Fin n) (θ : ℝ) : ℝ :=
  C.heightFun 1 k θ + C.sgn k * C.sgn k * (C.H₀ - C.heightFun 1 k θ)

/-- The angles of the smoothing over the turn about the crossing. -/
def smoothYFun (k : Fin n) (θ : ℝ) : ℝ :=
  if C.coord θ < -2 then y k θ else if 2 < C.coord θ then y (C.sw k) θ else C.midY k θ

/-- The heights of the smoothing over the turn about the crossing. -/
def smoothHFun (k : Fin n) (θ : ℝ) : ℝ :=
  if C.coord θ < -2 then C.heightFun 1 k θ
  else if 2 < C.coord θ then C.heightFun 1 (C.sw k) θ else C.midH k θ

/-- The angles of the smoothing. -/
def smoothY (k : Fin n) (θ : ℝ) : ℝ :=
  extend (π * C.sw) (fun l => m (C.sw l)) C.σ C.smoothYFun k θ

/-- The heights of the smoothing. -/
def smoothH (k : Fin n) (θ : ℝ) : ℝ := extend (π * C.sw) 0 C.σ C.smoothHFun k θ

theorem sw_a : C.sw C.a = C.b := Equiv.swap_apply_left _ _

theorem sw_b : C.sw C.b = C.a := Equiv.swap_apply_right _ _

theorem sw_sw (k : Fin n) : C.sw (C.sw k) = k := Equiv.swap_apply_self _ _ _

theorem sw_other {k : Fin n} (ha : k ≠ C.a) (hb : k ≠ C.b) : C.sw k = k :=
  Equiv.swap_apply_of_ne_of_ne ha hb

/-- An angle in units of the scale. -/
theorem eq_coord (θ : ℝ) : θ = C.θ₀ + C.c * C.coord θ := by
  rw [coord, mul_div_cancel₀ _ C.pos.ne']
  ring

/-- On the two sides of the middle the middle formulas continue the strands. -/
theorem mid_eq (k : Fin n) {θ : ℝ} (h₁ : 3 / 2 ≤ |C.coord θ|)
    (h₂ : |C.coord θ| ≤ 2 * C.R) :
    (C.coord θ < 0 → C.midY k θ = y k θ ∧ C.midH k θ = C.heightFun 1 k θ) ∧
      (0 < C.coord θ → C.midY k θ = y (C.sw k) θ ∧ C.midH k θ = C.heightFun 1 (C.sw k) θ) := by
  have hθ : |θ - C.θ₀| ≤ 5 * C.R * C.c := by
    have e := C.abs_coord θ
    rw [e, div_le_iff₀ C.pos] at h₂
    nlinarith [C.R_pos, C.pos]
  have hS : smoothAbs (C.coord θ) = |C.coord θ| := smoothAbs_eq_abs_of_le h₁
  have hg : ∀ j, j = C.a ∨ j = C.b → C.heightFun 1 j θ = C.H₀ := fun j hj => by
    rw [heightFun, plateau_eq_one h₂, hill_of_one_le (by linarith)]
    rcases hj with rfl | rfl
    · rw [C.sgn_a]; ring
    · rw [C.sgn_b]; ring
  have ht : θ - C.θ₀ = C.c * C.coord θ := by linarith [C.eq_coord θ]
  rcases C.sgn_cases k with rfl | rfl | e
  · simp only [midY, midH, C.sgn_a, C.sw_a, hS, C.line_a θ hθ, C.line_b θ hθ,
      hg C.a (Or.inl rfl), hg C.b (Or.inr rfl), ht]
    constructor <;> intro hu
    · rw [abs_of_neg hu]; constructor <;> ring
    · rw [abs_of_pos hu]; constructor <;> ring
  · simp only [midY, midH, C.sgn_b, C.sw_b, hS, C.line_a θ hθ, C.line_b θ hθ,
      hg C.a (Or.inl rfl), hg C.b (Or.inr rfl), ht]
    constructor <;> intro hu
    · rw [abs_of_neg hu]; constructor <;> ring
    · rw [abs_of_pos hu]; constructor <;> ring
  · have hsw : C.sw k = k := C.sw_other
      (fun h' => by rw [h', C.sgn_a] at e; exact one_ne_zero e)
      (fun h' => by rw [h', C.sgn_b] at e; exact absurd (neg_eq_zero.1 e) one_ne_zero)
    simp [midY, midH, e, hsw]

/-- A piecewise formula with overlapping pieces is smooth. -/
theorem contDiff_pieces {f₁ f₂ f₀ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₀ : ContDiff ℝ ∞ f₀)
    (hl : ∀ θ, C.coord θ ∈ Ioo (-4 : ℝ) (-(3 / 2)) → f₀ θ = f₁ θ)
    (hr : ∀ θ, C.coord θ ∈ Ioo (3 / 2 : ℝ) 4 → f₀ θ = f₂ θ) :
    ContDiff ℝ ∞ fun θ => if C.coord θ < -2 then f₁ θ else if 2 <
        C.coord θ then f₂ θ else f₀ θ := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hu : Continuous C.coord := (continuous_id.sub continuous_const).div_const _
  rcases lt_or_ge (C.coord x) (-2) with hx | hx
  · refine h₁.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually (Iio_mem_nhds hx)] with θ hθ
    exact if_pos hθ
  rcases lt_or_ge 2 (C.coord x) with hx' | hx'
  · refine h₂.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hu.continuousAt.eventually (Ioi_mem_nhds hx')] with θ hθ
    rw [if_neg (not_lt.2 (by linarith [show 2 < C.coord θ from hθ])), if_pos hθ]
  refine h₀.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.eventually
    (Ioo_mem_nhds (show -4 < C.coord x by linarith) (show C.coord x < 4 by linarith))] with θ hθ
  have hθ' : -4 < C.coord θ ∧ C.coord θ < 4 := hθ
  split_ifs with e₁ e₂
  · exact (hl θ ⟨hθ'.1, by linarith⟩).symm
  · exact (hr θ ⟨by linarith, hθ'.2⟩).symm
  · rfl

/-- Far to the left in the turn. -/
theorem coord_lt {θ : ℝ} (hθ : θ < C.θ₀ - 2 * C.c) : C.coord θ < -2 := by
  rw [coord, div_lt_iff₀ C.pos]
  linarith

/-- Far to the right in the turn. -/
theorem lt_coord {θ : ℝ} (hθ : C.θ₀ + 2 * C.c < θ) : 2 < C.coord θ := by
  rw [coord, lt_div_iff₀ C.pos]
  linarith

/-- The formulas over the turn, on its two sides. -/
theorem fun_left {θ : ℝ} (hθ : θ < C.θ₀ - 2 * C.c) (k : Fin n) :
    C.smoothYFun k θ = y k θ ∧ C.smoothHFun k θ = C.heightFun 1 k θ :=
  ⟨if_pos (C.coord_lt hθ), if_pos (C.coord_lt hθ)⟩

/-- The formulas over the turn, on its two sides. -/
theorem fun_right {θ : ℝ} (hθ : C.θ₀ + 2 * C.c < θ) (k : Fin n) :
    C.smoothYFun k θ = y (C.sw k) θ ∧ C.smoothHFun k θ = C.heightFun 1 (C.sw k) θ := by
  have e := C.lt_coord hθ
  simp [smoothYFun, smoothHFun, e, show ¬ C.coord θ < -2 by linarith]

/-- The junction of two turns. -/
theorem eventually_fun (k : Fin n) :
    ∀ᶠ θ in 𝓝 C.σ,
      C.smoothYFun k (θ + 2 * Real.pi) =
          C.smoothYFun ((π * C.sw) k) θ + 2 * Real.pi * (fun l => m (C.sw l)) k ∧
        C.smoothHFun k (θ + 2 * Real.pi) =
          C.smoothHFun ((π * C.sw) k) θ + 2 * Real.pi * ((0 : Fin n → ℤ) k : ℝ) := by
  filter_upwards [Metric.ball_mem_nhds C.σ one_pos] with θ hθ
  rw [Metric.mem_ball, Real.dist_eq, abs_lt, σ] at hθ
  have hπ := Real.two_le_pi
  have hw := C.window_lt
  have hc : C.c ≤ C.R * C.c := le_mul_of_one_le_left C.pos.le (by linarith [C.radius])
  have hc0 := C.pos
  rw [(C.fun_right (θ := θ + 2 * Real.pi) (by linarith) k).1,
    (C.fun_right (θ := θ + 2 * Real.pi) (by linarith) k).2, (C.fun_left (θ := θ) (by linarith) _).1,
    (C.fun_left (θ := θ) (by linarith) _).2,
    (C.fun_eq_of_far 1 (C.sw k) (θ := θ + 2 * Real.pi)
      (le_trans (by linarith) (le_abs_self _))).2,
    (C.fun_eq_of_far 1 ((π * C.sw) k) (θ := θ) (le_trans (by linarith) (neg_le_abs _))).2,
    C.lift, C.loop.shift_h]
  simp [Equiv.Perm.mul_apply]

/-- The smoothing is smooth. -/
theorem contDiff_smooth (k : Fin n) :
    ContDiff ℝ ∞ (C.smoothY k) ∧ ContDiff ℝ ∞ (C.smoothH k) := by
  have hu : ContDiff ℝ ∞ C.coord := (contDiff_id.sub contDiff_const).div_const _
  have hg : ∀ j, ContDiff ℝ ∞ (C.heightFun 1 j) := fun j =>
    (C.loop.contDiff_h j).add ((contDiff_const.mul ((contDiff_plateau _).comp hu)).mul
      ((contDiff_const.add (contDiff_const.mul (contDiff_hill.comp hu))).sub
        (C.loop.contDiff_h j)))
  have hY₀ : ∀ j, ContDiff ℝ ∞ (C.midY j) := fun j =>
    (C.loop.contDiff_y j).add (contDiff_const.mul (((contDiff_const.add
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul (contDiff_smoothAbs.comp hu))).sub (C.loop.contDiff_y j)))
  have hH₀ : ∀ j, ContDiff ℝ ∞ (C.midH j) := fun j =>
    (hg j).add (contDiff_const.mul (contDiff_const.sub (hg j)))
  have hR := C.radius
  have hl : ∀ j θ, C.coord θ ∈ Ioo (-4 : ℝ) (-(3 / 2)) →
      C.midY j θ = y j θ ∧ C.midH j θ = C.heightFun 1 j θ := fun j θ hθ => by
    have e := abs_of_neg (show C.coord θ < 0 by linarith [hθ.2])
    exact (C.mid_eq j (by linarith [hθ.2]) (by linarith [hθ.1])).1 (by linarith [hθ.2])
  have hr : ∀ j θ, C.coord θ ∈ Ioo (3 / 2 : ℝ) 4 →
      C.midY j θ = y (C.sw j) θ ∧ C.midH j θ = C.heightFun 1 (C.sw j) θ := fun j θ hθ => by
    have e := abs_of_pos (show 0 < C.coord θ by linarith [hθ.1])
    exact (C.mid_eq j (by linarith [hθ.1]) (by linarith [hθ.2])).2 (by linarith [hθ.1])
  exact ⟨contDiff_extend (f := C.smoothYFun) (fun j => C.contDiff_pieces (C.loop.contDiff_y j)
      (C.loop.contDiff_y _) (hY₀ j) (fun θ hθ => (hl j θ hθ).1) (fun θ hθ => (hr j θ hθ).1))
      (fun j => (C.eventually_fun j).mono fun _ e => e.1) k,
    contDiff_extend (f := C.smoothHFun) (fun j => C.contDiff_pieces (hg j) (hg _) (hH₀ j)
      (fun θ hθ => (hl j θ hθ).2) (fun θ hθ => (hr j θ hθ).2))
      (fun j => (C.eventually_fun j).mono fun _ e => e.2) k⟩

/-- The angles go on by turns with the windings of the smoothing. -/
theorem smoothY_add_two_pi (k : Fin n) (θ : ℝ) :
    C.smoothY k (θ + 2 * Real.pi) = C.smoothY ((π * C.sw) k) θ + 2 * Real.pi * m (C.sw k) :=
  extend_add_two_pi _ _ _ _ k θ

/-- The heights go on by turns. -/
theorem smoothH_add_two_pi (k : Fin n) (θ : ℝ) :
    C.smoothH k (θ + 2 * Real.pi) = C.smoothH ((π * C.sw) k) θ :=
  extend_zero_add_two_pi _ _ _ k θ

/-- **Left of the crossing** the smoothing runs along the strands of the same slots. -/
theorem smooth_left (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Ioo (C.θ₀ + 2 * C.c - 2 * Real.pi) (C.θ₀ - 2 * C.c)) :
    C.smoothY k θ = y k θ ∧ C.smoothH k θ = C.height 1 k θ := by
  have hπ := Real.two_le_pi
  have hc0 := C.pos
  rcases le_or_gt C.σ θ with hle | hlt
  · have ht : θ ∈ Ico C.σ (C.σ + 2 * Real.pi) := ⟨hle, by unfold σ; linarith [hθ.2]⟩
    rw [(C.turn_eq 1 k ht).2, smoothY, smoothH, extend_eq _ _ _ _ ht, extend_eq _ _ _ _ ht]
    exact C.fun_left hθ.2 k
  · unfold σ at hlt
    have ht : θ + 2 * Real.pi ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
      constructor <;> unfold σ <;> linarith [hθ.1]
    obtain ⟨k', rfl⟩ := (π * C.sw).surjective k
    have eY := C.smoothY_add_two_pi k' θ
    have eH := C.smoothH_add_two_pi k' θ
    rw [smoothY, extend_eq _ _ _ _ ht] at eY
    rw [smoothH, extend_eq _ _ _ _ ht] at eH
    obtain ⟨f1, f2⟩ := C.fun_right (θ := θ + 2 * Real.pi) (by linarith [hθ.1]) k'
    constructor
    · rw [f1, C.lift] at eY
      simp only [Equiv.Perm.mul_apply] at eY ⊢
      linarith
    · rw [f2, ← (C.turn_eq 1 (C.sw k') ht).2, C.height_add_two_pi] at eH
      exact eH.symm

/-- **Right of the crossing** the two strands have exchanged their continuations. -/
theorem smooth_right (k : Fin n) {θ : ℝ}
    (hθ : θ ∈ Ioo (C.θ₀ + 2 * C.c) (C.θ₀ - 2 * C.c + 2 * Real.pi)) :
    C.smoothY k θ = y (C.sw k) θ ∧ C.smoothH k θ = C.height 1 (C.sw k) θ := by
  obtain ⟨e1, e2⟩ := C.smooth_left ((π * C.sw) k) (θ := θ - 2 * Real.pi)
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have f1 := C.smoothY_add_two_pi k (θ - 2 * Real.pi)
  have f2 := C.smoothH_add_two_pi k (θ - 2 * Real.pi)
  have f3 := C.lift (C.sw k) (θ - 2 * Real.pi)
  have f4 := C.height_add_two_pi 1 (C.sw k) (θ - 2 * Real.pi)
  rw [sub_add_cancel] at f1 f2 f3 f4
  rw [e1] at f1
  rw [e2] at f2
  simp only [Equiv.Perm.mul_apply] at f1 f2
  exact ⟨by linarith, f2.trans f4.symm⟩

/-- **At the crossing** the two strands are the rounded corners at one height, the strand `a`
above the strand `b` on the second circle. -/
theorem smooth_mid {θ : ℝ} (hθ : |C.coord θ| ≤ 2 * C.R) (k : Fin n) :
    C.smoothY k θ = C.midY k θ ∧ C.smoothH k θ = C.midH k θ := by
  have ht : θ ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
    refine C.mem_turn ?_
    rw [C.abs_coord, div_le_iff₀ C.pos] at hθ
    have := C.window_lt
    have : 0 ≤ C.R * C.c := mul_nonneg C.R_pos.le C.pos.le
    linarith
  rw [smoothY, smoothH, extend_eq _ _ _ _ ht, extend_eq _ _ _ _ ht, smoothYFun, smoothHFun]
  split_ifs with e₁ e₂
  · obtain ⟨f1, f2⟩ := (C.mid_eq k
      (by rw [abs_of_neg (show C.coord θ < 0 by linarith)]; linarith) hθ).1 (by linarith)
    exact ⟨f1.symm, f2.symm⟩
  · obtain ⟨f1, f2⟩ := (C.mid_eq k
      (by rw [abs_of_pos (show 0 < C.coord θ by linarith)]; linarith) hθ).2 (by linarith)
    exact ⟨f1.symm, f2.symm⟩
  · exact ⟨rfl, rfl⟩

/-- The slot of a strand on the side of the angle `θ`. -/
def side (θ : ℝ) (k : Fin n) : Fin n := if C.coord θ < 0 then k else C.sw k

/-- In the turn and off the middle the smoothing runs along the strands of one side. -/
theorem smooth_side (k : Fin n) {θ : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi))
    (hu : 2 < |C.coord θ|) :
    C.smoothY k θ = y (C.side θ k) θ ∧ C.smoothH k θ = C.height 1 (C.side θ k) θ := by
  have hπ := Real.two_le_pi
  have hc : C.c ≤ C.R * C.c := le_mul_of_one_le_left C.pos.le (by linarith [C.radius])
  have hc0 := C.pos
  have hw := C.window_lt
  have e := C.eq_coord θ
  obtain ⟨h1, h2⟩ := hθ
  rw [σ] at h1 h2
  rcases lt_abs.1 hu with hp | hn
  · rw [side, if_neg (not_lt.2 (by linarith))]
    obtain ⟨f1, f2⟩ := C.smooth_right k (θ := θ) ⟨by nlinarith, by linarith⟩
    exact ⟨f1, f2⟩
  · rw [side, if_pos (by linarith)]
    exact C.smooth_left k ⟨by linarith, by nlinarith⟩

/-- The half-width is good for the smoothing, over the turn about the crossing. -/
theorem width_smooth_turn {θ : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) {k k' : Fin n} {τ : ℝ}
    (hz : C.smoothH k θ = C.smoothH k' θ) (hτ : |τ| ≤ 2 * C.ε)
    (he : Circle.exp (C.smoothY k θ + τ) = Circle.exp (C.smoothY k' θ)) : k = k' := by
  have hW := (C.isWidth (κ := 1) abs_one).2.2
  rcases lt_or_ge 2 |C.coord θ| with hu | hu
  · obtain ⟨a1, a2⟩ := C.smooth_side k hθ hu
    obtain ⟨b1, b2⟩ := C.smooth_side k' hθ hu
    rw [a1, b1] at he
    rw [a2, b2] at hz
    have e := hW θ _ _ τ hz hτ he
    rcases lt_or_ge (C.coord θ) 0 with h' | h'
    · simpa [side, h'] using e
    · exact C.sw.injective (by simpa [side, not_lt.2 h'] using e)
  have hR := C.radius
  have hc := C.pos
  have hε := C.ε_le
  have hpq := C.slope
  have hθw : |θ - C.θ₀| ≤ 2 * C.c := by
    rw [C.abs_coord, div_le_iff₀ hc] at hu
    linarith
  obtain ⟨a1, a2⟩ := C.smooth_mid (θ := θ) (by linarith) k
  obtain ⟨b1, b2⟩ := C.smooth_mid (θ := θ) (by linarith) k'
  rw [a1, b1] at he
  rw [a2, b2] at hz
  have hS : smoothAbs (C.coord θ) ≤ 3 := (smoothAbs_le _).trans (by linarith)
  have hS1 := one_le_smoothAbs (C.coord θ)
  have hbase : ∀ j, j = C.a ∨ j = C.b →
      |C.midY j θ - C.Y₀| ≤ (|C.p| + |C.q|) * (3 * C.c) ∧ C.midH j θ = C.H₀ := by
    intro j hj
    have hs : C.sgn j * C.sgn j = 1 ∧ |C.sgn j| = 1 := by
      rcases hj with rfl | rfl
      · simp [C.sgn_a]
      · simp [C.sgn_b]
    refine ⟨?_, by rw [midH, hs.1]; ring⟩
    rw [midY, hs.1, show y j θ + 1 * (C.Y₀ + (C.p + C.q) / 2 * (θ - C.θ₀) +
      C.sgn j * ((C.q - C.p) / 2) * C.c * smoothAbs (C.coord θ) - y j θ) - C.Y₀ =
      (C.p + C.q) / 2 * (θ - C.θ₀) + C.sgn j * ((C.q - C.p) / 2) * C.c * smoothAbs (C.coord θ) by
        ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hs.2, one_mul, abs_of_pos hc,
      abs_of_pos (show 0 < smoothAbs (C.coord θ) by linarith)]
    have g1 : |(C.p + C.q) / 2| ≤ (|C.p| + |C.q|) / 2 := by
      rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
    have g2 : |(C.q - C.p) / 2| ≤ (|C.p| + |C.q|) / 2 := by
      rw [abs_div, abs_two]; gcongr; linarith [abs_sub C.q C.p]
    have k1 := mul_le_mul g1 hθw (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul g2 (mul_le_mul_of_nonneg_left hS hc.le) (by positivity) (by positivity)
    nlinarith [abs_nonneg C.p, abs_nonneg C.q]
  have hfar : ∀ j j' τ', (j = C.a ∨ j = C.b) → j' ≠ C.a → j' ≠ C.b → |τ'| ≤ 2 * C.ε →
      Circle.exp (C.midY j θ + τ') = Circle.exp (C.midY j' θ) →
      C.midH j θ = C.midH j' θ → False := by
    intro j j' τ' hj ha hb hτ' he' hz'
    obtain ⟨f1, f2⟩ := hbase j hj
    have o1 : C.midY j' θ = y j' θ := by simp [midY, C.sgn_other ha hb]
    have o2 : C.midH j' θ = h j' θ := by simp [midH, heightFun, C.sgn_other ha hb]
    rw [o1] at he'
    rw [f2, o2] at hz'
    have := C.clear j' ha hb θ (C.midY j θ + τ' - C.Y₀) (by nlinarith) ?_
      (by rw [← he']; congr 1; ring)
    · rw [← hz', sub_self, abs_zero] at this
      linarith [C.bound_height, C.pos_height]
    · rw [show C.midY j θ + τ' - C.Y₀ = C.midY j θ - C.Y₀ + τ' by ring]
      refine (abs_add_le _ _).trans ?_
      nlinarith [mul_nonneg (add_nonneg (abs_nonneg C.p) (abs_nonneg C.q))
        (mul_nonneg hc.le (show 0 ≤ 5 * C.R - 4 by linarith)), mul_pos C.R_pos hc]
  by_contra hkk
  by_cases hk : k = C.a ∨ k = C.b
  · by_cases hk' : k' = C.a ∨ k' = C.b
    · have f := hbase k hk
      have f' := hbase k' hk'
      have hsmall : (|C.p| + |C.q| + 1) * (5 * C.R * C.c) < 1 / 4 := C.small
      have hε0 := C.ε_pos
      have hb1 : (|C.p| + |C.q|) * (4 * C.c) < 1 / 4 := by
        nlinarith [abs_nonneg C.p, abs_nonneg C.q, mul_pos C.R_pos hc]
      have hreal := eq_of_exp_eq he (by
        rw [abs_lt]
        have := abs_le.1 f.1
        have := abs_le.1 f'.1
        have := abs_le.1 hτ
        constructor <;> nlinarith [Real.two_le_pi])
      have hgap : 4 * C.ε ≤ (C.q - C.p) * C.c * smoothAbs (C.coord θ) := by
        rw [ε]
        nlinarith [mul_pos (sub_pos.2 hpq) hc]
      have hτ2 := abs_le.1 hτ
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
      · exact hkk rfl
      · simp only [midY, C.sgn_a, C.sgn_b] at hreal
        linarith
      · simp only [midY, C.sgn_a, C.sgn_b] at hreal
        linarith
      · exact hkk rfl
    · rw [not_or] at hk'
      exact hfar k k' τ hk hk'.1 hk'.2 hτ he hz
  · rw [not_or] at hk
    by_cases hk' : k' = C.a ∨ k' = C.b
    · refine hfar k' k (-τ) hk' hk.1 hk.2 (by rwa [abs_neg]) ?_ hz.symm
      rw [Circle.exp_add, ← he, ← Circle.exp_add, add_neg_cancel_right]
    · rw [not_or] at hk'
      simp only [midY, midH, C.sgn_other hk.1 hk.2, C.sgn_other hk'.1 hk'.2, mul_zero, zero_mul,
        add_zero] at he hz
      rw [← (C.turn_eq 1 k hθ).2, ← (C.turn_eq 1 k' hθ).2] at hz
      exact hkk (hW θ k k' τ hz hτ he)

/-- The half-width is good for the smoothing. -/
theorem isWidth_smooth : IsWidth C.smoothY C.smoothH C.ε := by
  refine ⟨C.ε_pos, C.width.2.1, fun θ k k' τ hz hτ he => ?_⟩
  obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn C.σ θ
  have hy : ∀ i x, Circle.exp (C.smoothY i (x + 2 * Real.pi)) =
      Circle.exp (C.smoothY ((π * C.sw) i) x) := fun i x => by
    refine Circle.exp_eq_exp.2 ⟨m (C.sw i), ?_⟩
    rw [C.smoothY_add_two_pi]
    ring
  have e := shift_zpow (f := fun i x => Circle.exp (C.smoothY i x)) hy j
  have e' := shift_zpow (f := C.smoothH) C.smoothH_add_two_pi j
  rw [e', e'] at hz
  rw [Circle.exp_add, e, e, ← Circle.exp_add] at he
  exact ((π * C.sw) ^ j).injective (C.width_smooth_turn hθ₁ hz hτ he)

/-- **The smoothing is a loop.** -/
theorem isLoop_smooth : IsLoop (π * C.sw) C.smoothY C.smoothH where
  contDiff_y k := (C.contDiff_smooth k).1
  contDiff_h k := (C.contDiff_smooth k).2
  inj θ k k' he hz := C.isWidth_smooth.2.2 θ k k' 0 hz
    (by rw [abs_zero]; linarith [C.ε_pos]) (by rwa [add_zero])
  shift_y k θ := by
    refine Circle.exp_eq_exp.2 ⟨m (C.sw k), ?_⟩
    rw [C.smoothY_add_two_pi]
    ring
  shift_h := C.smoothH_add_two_pi

end CrossingScale

end Homfly.TorusLoop
