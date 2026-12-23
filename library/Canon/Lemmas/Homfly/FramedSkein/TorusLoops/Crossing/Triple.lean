/-
The skein triple of a crossing of two straight strands on the torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Smoothed

/-!
# The skein relation at a crossing of two straight strands

The two loops with hills up and down and the smoothing form a skein triple, the strand of smaller
slope above in the positive one.

## Main results

* `Homfly.TorusLoop.runsAlong_tilted`: centre lines which are locally those of another loop.
* `Homfly.TorusLoop.CrossingScale.isFramedSkeinTriple`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein Set Braid Braid.ClosedBraid
open scoped ContDiff Topology

variable {n : ℕ}

/-- The centre lines of one family of tilted bands run along those of another if outside the set
every piece of the first loop is, over one turn, a piece of the second. -/
theorem runsAlong_tilted {π π' : Equiv.Perm (Fin n)} {y g s y' g' s' : Fin n → ℝ → ℝ} {ε ε' σ : ℝ}
    (H : IsLoop π y g) (H' : IsLoop π' y' g')
    (hs : ∀ k θ, s k (θ + 2 * Real.pi) = s (π k) θ)
    (hs' : ∀ k θ, s' k (θ + 2 * Real.pi) = s' (π' k) θ) {N N' : ℕ} {f : Fin N → Fin n}
    {f' : Fin N' → Fin n} (hf' : IsBase π' f') (U : Set ((Circle × Circle) × ℝ))
    (hloc : ∀ k θ₁, θ₁ ∈ Ico σ (σ + 2 * Real.pi) → tiltPoint y g s ε k θ₁ 0 ∉ U →
      ∃ k', ∀ᶠ θ in 𝓝 θ₁, tiltPoint y' g' s' ε' k' θ 0 = tiltPoint y g s ε k θ 0) :
    RunsAlong U (fun c => tilted π y g s ε (f c)) fun c => tilted π' y' g' s' ε' (f' c) := by
  intro i x hx
  obtain ⟨j, θ₁, hθ₁, he⟩ := exists_turn σ (angle π (f i) x)
  have hshift : ∀ v, tilted π y g s ε (f i) (v, 0) =
      tiltPoint y g s ε ((π ^ j) (f i)) (angle π (f i) v - j * (2 * Real.pi)) 0 := fun v => by
    rw [← tiltPoint_add_turns H hs, sub_add_cancel]
    rfl
  change tilted π y g s ε (f i) (x, 0) ∉ U at hx
  rw [hshift, he, add_sub_cancel_right] at hx
  obtain ⟨k', hev⟩ := hloc _ θ₁ hθ₁ hx
  obtain ⟨c', ⟨j', hj'⟩, -⟩ := hf' k'
  set P := 2 * Real.pi * (Function.minimalPeriod π (f i) : ℝ) with hP
  set P' := 2 * Real.pi * (Function.minimalPeriod π' (f' c') : ℝ) with hP'
  have hP0 : 0 < P := mul_pos Real.two_pi_pos (by exact_mod_cast period_pos π (f i))
  have hP'0 : 0 < P' := mul_pos Real.two_pi_pos (by exact_mod_cast period_pos π' (f' c'))
  have ht : Filter.Tendsto (fun v => angle π (f i) v - j * (2 * Real.pi)) (𝓝 x) (𝓝 θ₁) :=
    ((continuous_const.mul continuous_id).sub continuous_const).tendsto' _ _
      (by show angle π (f i) x - _ = _; rw [he]; ring)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (ht.eventually hev)
  refine ⟨c', δ, fun v => (P * v - j * (2 * Real.pi) + j' * (2 * Real.pi)) / P', hδ,
    fun v _ w _ hvw => ?_, fun v hv => ?_⟩
  · dsimp only
    gcongr
  · have hv' : dist v x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
    show tilted π' y' g' s' ε' (f' c') _ = tilted π y g s ε (f i) (v, 0)
    rw [hshift, ← hball hv', tilted]
    rw [show angle π' (f' c') ((P * v - j * (2 * Real.pi) + j' * (2 * Real.pi)) / P') =
        angle π (f i) v - j * (2 * Real.pi) + j' * (2 * Real.pi) by
      show P' * _ = P * v - _ + _
      field_simp]
    rw [tiltPoint_add_turns H' hs', hj']

namespace CrossingScale

variable {π : Equiv.Perm (Fin n)} {m : Fin n → ℤ} {y h : Fin n → ℝ → ℝ}
  (C : CrossingScale π m y h) {κ : ℝ}

/-- The coordinate ball of the crossing. -/
def ball : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ :=
  TorusLoop.crossingBall C.θ₀ C.Y₀ C.H₀ C.c C.p C.q C.μ

/-- The raised bands, with hills of height `κ μ`. -/
def bands (κ : ℝ) (i : Fin (numCycles π)) : ℝ × ℝ → (Circle × Circle) × ℝ :=
  tilted π y (C.height κ) C.tilt C.ε (cycleMin π i)

/-- The bands of the smoothing. -/
def smoothBands (i : Fin (numCycles (π * C.sw))) : ℝ × ℝ → (Circle × Circle) × ℝ :=
  tilted (π * C.sw) C.smoothY C.smoothH (fun _ _ => 0) C.ε (cycleMin (π * C.sw) i)

/-- The tilts at full growth. -/
theorem isTilt_one (hκ : |κ| = 1) : IsTilt π y (C.height κ) C.tilt C.ε := by
  simpa using C.isTilt hκ (u := 1) (right_mem_Icc.2 zero_le_one)

/-- The raised bands form a family of bands. -/
theorem isBandFamily_bands (hκ : |κ| = 1) : IsBandFamily Model (C.bands κ) :=
  isBandFamily_tilted (C.isTilt_one hκ) (existsUnique_sameCycle_cycleMin π)

/-- The smoothed bands form a family of bands. -/
theorem isBandFamily_smoothBands : IsBandFamily Model C.smoothBands :=
  isBandFamily_tilted (isTilt_zero C.isLoop_smooth C.isWidth_smooth)
    (existsUnique_sameCycle_cycleMin _)

/-- The ball is an oriented coordinate ball. -/
theorem isOrientedBall_ball :
    IsOrientedBall (thickenedOrientation Surface.torusOrientation) C.ball := by
  have hs := C.small
  have hc := C.pos
  have hP : 0 ≤ |C.p| + |C.q| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h2 : 0 ≤ (|C.p| + |C.q|) * C.c * (5 * C.R - 6) :=
    mul_nonneg (mul_nonneg hP hc.le) (by linarith [C.radius])
  refine isOrientedBall_crossingBall hc C.pos_height C.slope ?_ ?_
  · nlinarith [C.window_lt, C.radius]
  · nlinarith [mul_pos C.R_pos hc]

/-- A crossing strand near the middle: its tilt, its height and its angle. -/
theorem raised_eq (κ : ℝ) {θ : ℝ} (hu : |C.coord θ| ≤ C.R) :
    (C.tilt C.a θ = C.c / 4 ∧ C.height κ C.a θ = C.H₀ + κ * C.μ * hill (C.coord θ)) ∧
      C.tilt C.b θ = -(C.c / 4) ∧ C.height κ C.b θ = C.H₀ - κ * C.μ * hill (C.coord θ) := by
  have hR := C.R_pos
  have ht : θ ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
    refine C.mem_turn ?_
    rw [C.abs_coord, div_le_iff₀ C.pos] at hu
    nlinarith [C.window_lt, C.pos]
  rw [(C.turn_eq κ C.a ht).1, (C.turn_eq κ C.a ht).2, (C.turn_eq κ C.b ht).1,
    (C.turn_eq κ C.b ht).2, tiltFun, tiltFun, heightFun, heightFun, plateau_eq_one hu,
    plateau_eq_one (show |C.coord θ| ≤ 2 * C.R by linarith), C.sgn_a, C.sgn_b]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- **The strips in the ball.** -/
theorem tiltPoint_strip (κ : ℝ) {x r : ℝ} (hx : |x| ≤ 6) (hr : |r| ≤ 1) :
    tiltPoint y (C.height κ) C.tilt C.ε C.a (C.θ₀ + C.c * x) r =
        C.ball !₂[x, r / 4, κ * hill x] ∧
      tiltPoint y (C.height κ) C.tilt C.ε C.b (C.θ₀ + C.c * x) r =
        C.ball !₂[-r / 4, x, -(κ * hill x)] := by
  have hu : C.coord (C.θ₀ + C.c * x) = x := by
    rw [coord, add_sub_cancel_left, mul_div_cancel_left₀ _ C.pos.ne']
  have hR := C.radius
  have hc := C.pos
  obtain ⟨⟨s1, g1⟩, s2, g2⟩ := C.raised_eq κ (θ := C.θ₀ + C.c * x) (by rw [hu]; linarith)
  rw [hu] at g1 g2
  have hx' := abs_le.1 hx
  have hr' := abs_le.1 hr
  have hw : ∀ e, |e| ≤ (1 : ℝ) / 4 →
      |C.θ₀ + C.c * x + C.c * e - C.θ₀| ≤ 5 * C.R * C.c := fun e he => by
    rw [show C.θ₀ + C.c * x + C.c * e - C.θ₀ = C.c * (x + e) by ring, abs_mul, abs_of_pos hc]
    nlinarith [abs_add_le x e]
  have e1 : |r / 4| ≤ (1 : ℝ) / 4 := by rw [abs_le]; constructor <;> linarith
  have e2 : |(-r) / 4| ≤ (1 : ℝ) / 4 := by rw [abs_le]; constructor <;> linarith
  simp only [tiltPoint, ball, TorusLoop.crossingBall, s1, g1, s2, g2]
  rw [show C.θ₀ + C.c * x + C.c / 4 * r = C.θ₀ + C.c * x + C.c * (r / 4) by ring,
    show C.θ₀ + C.c * x + -(C.c / 4) * r = C.θ₀ + C.c * x + C.c * (-r / 4) by ring,
    C.line_a _ (hw _ e1), C.line_b _ (hw _ e2), ε]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_⟩ <;>
    · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp only
      all_goals (congr 1; ring1)

/-- A point near the crossing on the first circle. -/
theorem angle_of_mem_ball {θ r : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) (hr : |r| ≤ C.c / 4)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardBall)
    (he : Circle.exp (θ + r) = Circle.exp (C.θ₀ + C.c * (x 0 + x 1))) :
    θ + r - C.θ₀ = C.c * (x 0 + x 1) ∧ |C.coord θ| ≤ 25 / 4 := by
  obtain ⟨b1, -⟩ := abs_coord_le (p := C.p) (q := C.q) C.pos.le hx
  have b1' := abs_le.1 b1
  have hr' := abs_le.1 hr
  obtain ⟨h1, h2⟩ := hθ
  rw [σ] at h1 h2
  have hw := C.window_lt
  have hR := C.radius
  have hc := C.pos
  have hcR : 12 * C.c ≤ C.R * C.c := mul_le_mul_of_nonneg_right hR hc.le
  have e := eq_of_exp_eq he (by rw [abs_lt]; constructor <;> linarith [Real.two_le_pi])
  refine ⟨by linarith, ?_⟩
  rw [C.abs_coord, div_le_iff₀ hc, abs_le]
  constructor <;> linarith

/-- Points on the second circle near the crossing, compared as real numbers. -/
theorem second_eq {Y : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ standardBall)
    (hY : |Y - C.Y₀| ≤ (|C.p| + |C.q|) * (12 * C.c))
    (he : Circle.exp Y = Circle.exp (C.Y₀ + C.c * (C.p * x 0 + C.q * x 1))) :
    Y = C.Y₀ + C.c * (C.p * x 0 + C.q * x 1) := by
  obtain ⟨-, b2⟩ := abs_coord_le (p := C.p) (q := C.q) C.pos.le hx
  have hs := C.small
  have hc := C.pos
  have hP : 0 ≤ |C.p| + |C.q| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : (|C.p| + |C.q|) * (15 * C.c) ≤ 1 / 4 := by
    nlinarith [mul_nonneg (mul_nonneg hP hc.le) (show 0 ≤ C.R - 3 by linarith [C.radius]),
      mul_pos C.R_pos hc]
  have := abs_le.1 b2
  have := abs_le.1 hY
  exact eq_of_exp_eq he (by rw [abs_lt]; constructor <;> nlinarith [Real.two_le_pi])

/-- Another strand does not enter the ball. -/
theorem other_notMem {k : Fin n} (ha : k ≠ C.a) (hb : k ≠ C.b) {θ t : ℝ}
    (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) (ht : |t| ≤ 1) :
    ((Circle.exp θ, Circle.exp (y k θ + C.ε * t)), h k θ) ∉ C.ball '' standardBall := by
  rintro ⟨x, hx, he⟩
  simp only [ball, TorusLoop.crossingBall, Prod.mk.injEq] at he
  obtain ⟨⟨e1, e2⟩, e3⟩ := he
  have hc := C.pos
  obtain ⟨hψ, hu⟩ := C.angle_of_mem_ball hθ (r := 0) (by rw [abs_zero]; linarith) hx
    (by rw [add_zero]; exact e1.symm)
  obtain ⟨b1, b2⟩ := abs_coord_le (p := C.p) (q := C.q) hc.le hx
  have hR := C.radius
  have hε := C.ε_le
  have hε0 := C.ε_pos
  have hθ' : |θ - C.θ₀| ≤ 5 * C.R * C.c := by
    rw [C.abs_coord, div_le_iff₀ hc] at hu
    nlinarith
  have hτ : |C.c * (C.p * x 0 + C.q * x 1) - C.ε * t| ≤
      (|C.p| + |C.q| + 1) * (5 * C.R * C.c) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul C.ε, abs_of_pos hε0]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg C.p) (abs_nonneg C.q)) hc.le)
      (show 0 ≤ C.R - 1 by linarith), mul_pos C.R_pos hc, abs_nonneg t]
  have := C.clear k ha hb θ _ hθ' hτ (by
    rw [← add_sub_assoc, Circle.exp_sub, e2, ← Circle.exp_sub, add_sub_cancel_right])
  rw [← e3, add_sub_cancel_left, abs_mul, abs_of_pos C.pos_height] at this
  nlinarith [hx 2, C.bound_height, C.pos_height]

/-- The raised bands at a cross-section of another strand. -/
theorem tiltPoint_other {k : Fin n} (ha : k ≠ C.a) (hb : k ≠ C.b) {θ : ℝ}
    (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) (t : ℝ) :
    tiltPoint y (C.height κ) C.tilt C.ε k θ t =
      ((Circle.exp θ, Circle.exp (y k θ + C.ε * t)), h k θ) := by
  rw [tiltPoint, (C.turn_eq κ k hθ).1, (C.turn_eq κ k hθ).2, (C.other_eq (κ := κ) ha hb θ).1,
    (C.other_eq (κ := κ) ha hb θ).2, zero_mul, add_zero]

/-- **The raised bands in the ball** are the standard crossing. -/
theorem bandSet_inter_ball :
    bandSet (C.bands 1) ∩ C.ball '' standardBall = C.ball '' (crossingTangle ∩ standardBall) := by
  have hset : bandSet (C.bands 1) = _ := bandSet_tilted (C.isTilt_one (κ := 1) abs_one)
    (existsUnique_sameCycle_cycleMin π) C.σ
  have hc := C.pos
  have hR := C.radius
  have hw := C.window_lt
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, x, hx, rfl⟩
    rw [hset] at hz
    obtain ⟨k, θ, hθ, t, ht, e⟩ := hz
    refine mem_image_of_mem _ ⟨?_, hx⟩
    by_cases hk : k = C.a ∨ k = C.b
    · simp only [tiltPoint, ball, TorusLoop.crossingBall, Prod.mk.injEq] at e
      obtain ⟨⟨e1, e2⟩, e3⟩ := e
      obtain ⟨hψ, hu⟩ := C.angle_of_mem_ball hθ (r := C.tilt k θ * t)
        (by rw [abs_mul]; nlinarith [C.abs_tilt_le k θ, abs_nonneg (C.tilt k θ),
            abs_nonneg t]) hx e1
      obtain ⟨⟨s1, g1⟩, s2, g2⟩ := C.raised_eq 1 (θ := θ) (by linarith)
      obtain ⟨b1, -⟩ := abs_coord_le (p := C.p) (q := C.q) hc.le hx
      have hψ5 : |θ + C.tilt k θ * t - C.θ₀| ≤ 5 * C.R * C.c := by rw [hψ]; nlinarith
      have hl := C.line _ hψ5 hk
      rw [hψ] at hl
      have hpq : 0 ≤ |C.p| + |C.q| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hY : |y k (θ + C.tilt k θ * t) + C.ε * t - C.Y₀| ≤ (|C.p| + |C.q|) * (12 * C.c) := by
        rw [add_sub_right_comm]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul C.ε, abs_of_pos C.ε_pos]
        nlinarith [mul_le_mul_of_nonneg_left b1 hpq, C.ε_le, abs_nonneg t, C.ε_pos]
      have hreal := C.second_eq hx hY e2
      have hcq : 0 < C.c * (C.q - C.p) := mul_pos hc (sub_pos.2 C.slope)
      have hcoord := C.eq_coord θ
      rcases hk with rfl | rfl
      · rw [C.line_a _ hψ5, hψ, ε] at hreal
        have hx1 : x 1 = t / 4 := mul_left_cancel₀ hcq.ne' (by linarith)
        rw [s1, hx1] at hψ
        have hx0 : x 0 = C.coord θ := mul_left_cancel₀ hc.ne' (by linarith)
        rw [g1, one_mul] at e3
        refine Or.inl ⟨?_, ?_⟩
        · rw [hx1, abs_div, abs_of_pos (four_pos (α := ℝ))]; linarith
        · rw [hx0]; exact mul_left_cancel₀ C.pos_height.ne' (by linarith)
      · rw [C.line_b _ hψ5, hψ, ε] at hreal
        have hx0 : x 0 = -t / 4 := mul_left_cancel₀ hcq.ne' (by linarith)
        rw [s2, hx0] at hψ
        have hx1 : x 1 = C.coord θ := mul_left_cancel₀ hc.ne' (by linarith)
        rw [g2, one_mul] at e3
        refine Or.inr ⟨?_, ?_⟩
        · rw [hx0, abs_div, abs_neg, abs_of_pos (four_pos (α := ℝ))]; linarith
        · rw [hx1]; exact mul_left_cancel₀ C.pos_height.ne' (by linarith)
    · rw [not_or] at hk
      rw [C.tiltPoint_other hk.1 hk.2 hθ] at e
      exact absurd (e ▸ mem_image_of_mem _ hx) (C.other_notMem hk.1 hk.2 hθ ht)
  · rintro z ⟨x, ⟨hx, hxb⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hxb⟩
    rw [hset]
    have hturn : ∀ v, |v| ≤ (3 : ℝ) → C.θ₀ + C.c * v ∈ Ico C.σ (C.σ + 2 * Real.pi) := fun v hv => by
      refine C.mem_turn ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hc]
      nlinarith
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨C.a, _, hturn _ (hxb 0), 4 * x 1,
          by rw [abs_mul, abs_of_pos (four_pos (α := ℝ))]; linarith, ?_⟩
      rw [(C.tiltPoint_strip 1 (le_trans (hxb 0) (by norm_num))
        (by rw [abs_mul, abs_of_pos (four_pos (α := ℝ))]; linarith)).1]
      congr 1
      ext l
      fin_cases l <;> simp [h2]
    · refine ⟨C.b, _, hturn _ (hxb 1), -(4 * x 0),
        by rw [abs_neg, abs_mul, abs_of_pos (four_pos (α := ℝ))]; linarith, ?_⟩
      rw [(C.tiltPoint_strip 1 (le_trans (hxb 1) (by norm_num))
        (by rw [abs_neg, abs_mul, abs_of_pos (four_pos (α := ℝ))]; linarith)).2]
      congr 1
      ext l
      fin_cases l <;> simp [h2]

/-- Middle points of the crossing strands lie in the ball. -/
theorem mem_ball_of_middle {k : Fin n} (hk : k = C.a ∨ k = C.b) {θ t : ℝ}
    (hu : |C.coord θ| ≤ 11 / 4) (ht : |t| ≤ 1) :
    tiltPoint y (C.height 1) C.tilt C.ε k θ t ∈ C.ball '' standardBall := by
  have hh : |hill (C.coord θ)| ≤ 3 := by
    rw [abs_of_nonneg (hill_nonneg _)]; linarith [hill_le_one (C.coord θ)]
  have ht' : |t / 4| ≤ 3 ∧ |(-t) / 4| ≤ 3 := by
    constructor <;> rw [abs_div, abs_of_pos (four_pos (α := ℝ))]
    · linarith
    · rw [abs_neg]; linarith
  obtain ⟨f1, f2⟩ := C.tiltPoint_strip 1 (x := C.coord θ) (by linarith) ht
  rw [← C.eq_coord θ, one_mul] at f1 f2
  rcases hk with rfl | rfl
  · rw [f1]
    refine mem_image_of_mem _ fun l => ?_
    fin_cases l
    · simp; linarith
    · simpa using ht'.1
    · simpa using hh
  · rw [f2]
    refine mem_image_of_mem _ fun l => ?_
    fin_cases l
    · simpa using ht'.2
    · simp; linarith
    · simpa [abs_neg] using hh

/-- Outside the ball the heights of the raised bands do not depend on the hills. -/
theorem height_neg_eq {k : Fin n} {θ t : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) (ht : |t| ≤ 1)
    (hout : tiltPoint y (C.height 1) C.tilt C.ε k θ t ∉ C.ball '' standardBall) :
    C.height (-1) k θ = C.height 1 k θ := by
  rw [(C.turn_eq 1 k hθ).2, (C.turn_eq (-1) k hθ).2, heightFun, heightFun]
  by_cases hk : k = C.a ∨ k = C.b
  · have hu : (11 : ℝ) / 4 < |C.coord θ| :=
      lt_of_not_ge fun hu => hout (C.mem_ball_of_middle hk hu ht)
    rw [hill_of_one_le (by linarith)]
    ring
  · rw [not_or] at hk
    simp [C.sgn_other hk.1 hk.2]

/-- Off the middle the height does not change along a tilted cross-section. -/
theorem height_tilt_eq {k : Fin n} {θ t : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) (ht : |t| ≤ 1)
    (hu : 2 < |C.coord (θ + C.tilt k θ * t)|) :
    C.height 1 k θ = C.height 1 k (θ + C.tilt k θ * t) ∧
      θ + C.tilt k θ * t ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
  by_cases hs : C.tilt k θ = 0
  · simp [hs, hθ]
  have hc := C.pos
  have hR := C.radius
  have hlt : |C.coord θ| < 3 / 2 * C.R := by
    by_contra hle
    refine hs ?_
    rw [(C.turn_eq 1 k hθ).1, tiltFun, plateau_eq_zero C.R_pos (not_lt.1 hle), mul_zero, mul_zero]
  have hd : |C.coord (θ + C.tilt k θ * t) - C.coord θ| ≤ 1 / 4 := by
    have e : C.coord (θ + C.tilt k θ * t) - C.coord θ = C.tilt k θ * t / C.c := by
      simp only [coord]; ring
    rw [e, abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_mul]
    nlinarith [C.abs_tilt_le k θ, abs_nonneg (C.tilt k θ), abs_nonneg t]
  have h3 := abs_sub_abs_le_abs_sub (C.coord (θ + C.tilt k θ * t)) (C.coord θ)
  have h4 : |C.coord (θ + C.tilt k θ * t)| ≤ |C.coord θ| + 1 / 4 := by linarith
  have hin : θ + C.tilt k θ * t ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
    refine C.mem_turn ?_
    have e := C.abs_coord (θ + C.tilt k θ * t)
    rw [e, div_le_iff₀ hc] at h4
    nlinarith [C.window_lt, hlt]
  refine ⟨?_, hin⟩
  rw [(C.turn_eq 1 k hθ).2, (C.turn_eq 1 k hin).2, heightFun, heightFun,
    plateau_eq_one (show |C.coord θ| ≤ 2 * C.R by linarith),
    plateau_eq_one (show |C.coord (θ + C.tilt k θ * t)| ≤ 2 * C.R by linarith),
    hill_of_one_le (show 1 ≤ |C.coord θ| by linarith),
    hill_of_one_le (show 1 ≤ |C.coord (θ + C.tilt k θ * t)| by linarith)]
  rcases C.sgn_cases k with rfl | rfl | e
  · rw [C.sgn_a]; ring
  · rw [C.sgn_b]; ring
  · exact absurd (by rw [(C.turn_eq 1 k hθ).1, tiltFun, e, zero_mul]) hs

/-- A cross-section of the smoothing in the middle. -/
theorem smoothPoint_mid {θ : ℝ} (hu : |C.coord θ| ≤ 2 * C.R) (t : ℝ) {k : Fin n}
    (hk : k = C.a ∨ k = C.b) :
    tiltPoint C.smoothY C.smoothH (fun _ _ => 0) C.ε k θ t =
      C.ball !₂[(C.coord θ - (C.sgn k * smoothAbs (C.coord θ) + t / 2)) / 2,
        (C.coord θ + (C.sgn k * smoothAbs (C.coord θ) + t / 2)) / 2, 0] := by
  obtain ⟨f1, f2⟩ := C.smooth_mid hu k
  have hs : C.sgn k * C.sgn k = 1 := by
    rcases hk with rfl | rfl
    · rw [C.sgn_a, one_mul]
    · rw [C.sgn_b]; ring
  simp only [tiltPoint, zero_mul, add_zero, f1, f2, midY, midH, hs, ball, TorusLoop.crossingBall,
    ε]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e := C.eq_coord θ
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show Circle.exp θ = _
    congr 1
    linarith
  · show Circle.exp _ = _
    congr 1
    linear_combination ((C.p + C.q) / 2) * e
  · show _ = C.H₀ + C.μ * 0
    ring

/-- Middle points of the smoothed strands lie in the ball. -/
theorem mem_ball_of_smooth_middle {k : Fin n} (hk : k = C.a ∨ k = C.b) {θ t : ℝ}
    (hu : |C.coord θ| ≤ 2) (ht : |t| ≤ 1) :
    tiltPoint C.smoothY C.smoothH (fun _ _ => 0) C.ε k θ t ∈ C.ball '' standardBall := by
  rw [C.smoothPoint_mid (by linarith [C.radius]) t hk]
  refine mem_image_of_mem _ fun l => ?_
  have h1 : |C.sgn k * smoothAbs (C.coord θ)| ≤ 3 := by
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos (one_le_smoothAbs _))]
    nlinarith [C.abs_sgn_le k, smoothAbs_le (C.coord θ), one_le_smoothAbs (C.coord θ)]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 hu
  have a3 := abs_le.1 ht
  fin_cases l <;> simp <;> rw [abs_le] <;> constructor <;> linarith

/-- **The smoothed bands in the ball** are the standard smoothing. -/
theorem bandSet_smooth_inter_ball :
    bandSet C.smoothBands ∩ C.ball '' standardBall = C.ball '' (zeroSmoothing ∩ standardBall) := by
  have hset : bandSet C.smoothBands = _ :=
      bandSet_tilted (isTilt_zero C.isLoop_smooth C.isWidth_smooth)
    (existsUnique_sameCycle_cycleMin (π * C.sw)) C.σ
  have hc := C.pos
  have hR := C.radius
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, x, hx, rfl⟩
    rw [hset] at hz
    obtain ⟨k, θ, hθ, t, ht, e⟩ := hz
    refine mem_image_of_mem _ ⟨?_, hx⟩
    have e' := e
    simp only [tiltPoint, zero_mul, add_zero, ball, TorusLoop.crossingBall, Prod.mk.injEq] at e'
    obtain ⟨⟨e1, e2⟩, e3⟩ := e'
    obtain ⟨hψ, hu⟩ := C.angle_of_mem_ball hθ (r := 0) (by rw [abs_zero]; linarith) hx
      (by rwa [add_zero])
    rw [add_zero] at hψ
    have hu2 : |C.coord θ| ≤ 2 * C.R := by linarith
    by_cases hk : k = C.a ∨ k = C.b
    · obtain ⟨f1, f2⟩ := C.smooth_mid hu2 k
      have hsgn : (C.sgn k = 1 ∨ C.sgn k = -1) := by
        rcases hk with rfl | rfl
        · exact Or.inl C.sgn_a
        · exact Or.inr C.sgn_b
      have hs : C.sgn k * C.sgn k = 1 := by rcases hsgn with e | e <;> rw [e] <;> ring
      rw [f2, midH, hs] at e3
      rw [f1, midY, hs] at e2
      have hS := smoothAbs_le (C.coord θ)
      have hS1 := one_le_smoothAbs (C.coord θ)
      have hcoord := C.eq_coord θ
      have hY : |y k θ + 1 * (C.Y₀ + (C.p + C.q) / 2 * (θ - C.θ₀) +
          C.sgn k * ((C.q - C.p) / 2) * C.c * smoothAbs (C.coord θ) - y k θ) + C.ε * t - C.Y₀| ≤
          (|C.p| + |C.q|) * (12 * C.c) := by
        have t1 : |(C.p + C.q) / 2 * (θ - C.θ₀)| ≤ (|C.p| + |C.q|) / 2 * (25 / 4 * C.c) := by
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
          · rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
          · rw [C.abs_coord, div_le_iff₀ hc] at hu; linarith
        have t2 : |C.sgn k * ((C.q - C.p) / 2) * C.c * smoothAbs (C.coord θ)| ≤
            (|C.p| + |C.q|) / 2 * (29 / 4 * C.c) := by
          rw [mul_assoc _ C.c, abs_mul, abs_mul, abs_mul, abs_of_pos hc,
            abs_of_pos (show 0 < smoothAbs (C.coord θ) by linarith)]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · have : |(C.q - C.p) / 2| ≤ (|C.p| + |C.q|) / 2 := by
              rw [abs_div, abs_two]; gcongr; linarith [abs_sub C.q C.p]
            nlinarith [C.abs_sgn_le k, abs_nonneg ((C.q - C.p) / 2)]
          · nlinarith
        have t3 : |C.ε * t| ≤ (|C.p| + |C.q|) / 4 * C.c := by
          rw [abs_mul, abs_of_pos C.ε_pos]
          nlinarith [C.ε_le, C.ε_pos, abs_nonneg t]
        have hP : 0 ≤ (|C.p| + |C.q|) * C.c :=
          mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hc.le
        have := abs_le.1 t1
        have := abs_le.1 t2
        have := abs_le.1 t3
        rw [abs_le]
        constructor <;> nlinarith
      have hreal := C.second_eq hx hY e2
      rw [ε] at hreal
      have hsum : x 0 + x 1 = C.coord θ := mul_left_cancel₀ hc.ne' (by linarith)
      have hcq : 0 < C.c * (C.q - C.p) := mul_pos hc (sub_pos.2 C.slope)
      have hdiff : x 1 - x 0 = C.sgn k * smoothAbs (C.coord θ) + t / 2 :=
        mul_left_cancel₀ hcq.ne'
          (by linear_combination -2 * hreal + (C.p + C.q) * hψ)
      refine ⟨?_, ?_⟩
      · exact mul_left_cancel₀ C.pos_height.ne' (by rw [mul_zero]; linarith)
      · rw [hdiff, hsum]
        have ht' := abs_le.1 ht
        rcases hsgn with e | e <;> rw [e]
        · rw [abs_of_nonneg (show 0 ≤ 1 * smoothAbs (C.coord θ) + t / 2 by linarith), abs_le]
          constructor <;> linarith
        · rw [abs_of_nonpos (show -1 * smoothAbs (C.coord θ) + t / 2 ≤ 0 by linarith), abs_le]
          constructor <;> linarith
    · rw [not_or] at hk
      obtain ⟨f1, f2⟩ := C.smooth_mid hu2 k
      simp only [tiltPoint, zero_mul, add_zero, f1, f2, midY, midH, C.sgn_other hk.1 hk.2,
        (C.other_eq (κ := 1) hk.1 hk.2 θ).2] at e
      exact absurd (e ▸ mem_image_of_mem _ hx) (C.other_notMem hk.1 hk.2 hθ ht)
  · rintro z ⟨x, ⟨⟨hz0, hw⟩, hxb⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hxb⟩
    rw [hset]
    have hu : C.coord (C.θ₀ + C.c * (x 0 + x 1)) = x 0 + x 1 := by
      rw [coord, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']
    have hu6 : |x 0 + x 1| ≤ 6 := (abs_add_le _ _).trans (by linarith [hxb 0, hxb 1])
    have hθ : C.θ₀ + C.c * (x 0 + x 1) ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
      refine C.mem_turn ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hc]
      nlinarith [C.window_lt]
    have hw' := abs_le.1 hw
    rcases le_total 0 (x 1 - x 0) with hp | hn
    · rw [abs_of_nonneg hp] at hw'
      refine ⟨C.a, _, hθ, 2 * (x 1 - x 0 - smoothAbs (x 0 + x 1)),
        by rw [abs_le]; constructor <;> linarith, ?_⟩
      rw [C.smoothPoint_mid (by rw [hu]; linarith) _ (Or.inl rfl), hu, C.sgn_a]
      congr 1
      ext l
      fin_cases l <;> simp [hz0] <;> ring
    · rw [abs_of_nonpos hn] at hw'
      refine ⟨C.b, _, hθ, 2 * (x 1 - x 0 + smoothAbs (x 0 + x 1)),
        by rw [abs_le]; constructor <;> linarith, ?_⟩
      rw [C.smoothPoint_mid (by rw [hu]; linarith) _ (Or.inr rfl), hu, C.sgn_b]
      congr 1
      ext l
      fin_cases l <;> simp [hz0] <;> ring

/-- On another strand the smoothing agrees with the raised bands in the middle. -/
theorem smoothPoint_other {k : Fin n} (ha : k ≠ C.a) (hb : k ≠ C.b) {θ : ℝ}
    (hu : |C.coord θ| ≤ 2 * C.R) (t : ℝ) :
    tiltPoint C.smoothY C.smoothH (fun _ _ => 0) C.ε k θ t =
      tiltPoint y (C.height 1) C.tilt C.ε k θ t := by
  obtain ⟨f1, f2⟩ := C.smooth_mid hu k
  have hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
    refine C.mem_turn ?_
    rw [C.abs_coord, div_le_iff₀ C.pos] at hu
    nlinarith [C.window_lt, C.R_pos, C.pos]
  rw [C.tiltPoint_other ha hb hθ]
  simp [tiltPoint, f1, f2, midY, midH, C.sgn_other ha hb, (C.other_eq (κ := 1) ha hb θ).2]

/-- Outside the ball the smoothing sweeps out what the raised bands do. -/
theorem bandSet_diff_ball :
    bandSet C.smoothBands \ C.ball '' standardBall =
      bandSet (C.bands 1) \ C.ball '' standardBall := by
  have hset : bandSet (C.bands 1) = _ := bandSet_tilted (C.isTilt_one (κ := 1) abs_one)
    (existsUnique_sameCycle_cycleMin π) C.σ
  have hset₀ : bandSet C.smoothBands = _ :=
    bandSet_tilted (isTilt_zero C.isLoop_smooth C.isWidth_smooth)
    (existsUnique_sameCycle_cycleMin (π * C.sw)) C.σ
  have hc := C.pos
  have hR := C.radius
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hout⟩
    refine ⟨?_, hout⟩
    rw [hset₀] at hz
    rw [hset]
    obtain ⟨k, θ, hθ, t, ht, rfl⟩ := hz
    rcases le_or_gt |C.coord θ| 2 with hu | hu
    · by_cases hk : k = C.a ∨ k = C.b
      · exact absurd (C.mem_ball_of_smooth_middle hk hu ht) hout
      · rw [not_or] at hk
        exact ⟨k, θ, hθ, t, ht, (C.smoothPoint_other hk.1 hk.2 (by linarith) t).symm⟩
    obtain ⟨f1, f2⟩ := C.smooth_side k hθ hu
    set k' := C.side θ k
    obtain ⟨θ', hθ', e⟩ : ∃ θ' ∈ Ico C.σ (C.σ + 2 * Real.pi), θ' + C.tilt k' θ' * t = θ := by
      by_cases hs : C.tilt k' θ = 0
      · exact ⟨θ, hθ, by rw [hs, zero_mul, add_zero]⟩
      have hlt : |C.coord θ| < 3 / 2 * C.R := by
        by_contra hle
        refine hs ?_
        rw [(C.turn_eq 1 k' hθ).1, tiltFun, plateau_eq_zero C.R_pos (not_lt.1 hle), mul_zero,
          mul_zero]
      have hb : ∀ v, |C.tilt k' v * t| ≤ C.c / 4 := fun v => by
        rw [abs_mul]
        nlinarith [C.abs_tilt_le k' v, abs_nonneg (C.tilt k' v), abs_nonneg t]
      obtain ⟨θ', hθ', e⟩ := intermediate_value_Icc (show θ - C.c / 4 ≤ θ + C.c / 4 by linarith)
        (f := fun v => v + C.tilt k' v * t)
        (continuous_id.add ((C.contDiff_tilt k').continuous.mul continuous_const)).continuousOn
        (show θ ∈ Icc (θ - C.c / 4 + C.tilt k' (θ - C.c / 4) * t)
          (θ + C.c / 4 + C.tilt k' (θ + C.c / 4) * t) from
          ⟨by linarith [(abs_le.1 (hb (θ - C.c / 4))).2],
            by linarith [(abs_le.1 (hb (θ + C.c / 4))).1]⟩)
      refine ⟨θ', C.mem_turn ?_, e⟩
      rw [C.abs_coord, div_lt_iff₀ hc] at hlt
      have := abs_lt.1 hlt
      rw [abs_le]
      constructor <;> nlinarith [hθ'.1, hθ'.2, C.window_lt]
    refine ⟨k', θ', hθ', t, ht, ?_⟩
    obtain ⟨g1, -⟩ := C.height_tilt_eq (k := k') hθ' ht (by rw [e]; exact hu)
    rw [e] at g1
    simp [tiltPoint, e, f1, f2, g1]
  · rintro z ⟨hz, hout⟩
    refine ⟨?_, hout⟩
    rw [hset] at hz
    rw [hset₀]
    obtain ⟨k, θ, hθ, t, ht, rfl⟩ := hz
    rcases le_or_gt |C.coord (θ + C.tilt k θ * t)| 2 with hu | hu
    · have hd : |C.coord θ| ≤ 11 / 4 := by
        have hb : |C.tilt k θ * t| ≤ C.c / 4 := by
          rw [abs_mul]
          nlinarith [C.abs_tilt_le k θ, abs_nonneg (C.tilt k θ), abs_nonneg t]
        rw [C.abs_coord, div_le_iff₀ hc] at hu ⊢
        have := abs_le.1 hu
        have := abs_le.1 hb
        rw [abs_le]
        constructor <;> linarith
      by_cases hk : k = C.a ∨ k = C.b
      · exact absurd (C.mem_ball_of_middle hk hd ht) hout
      · rw [not_or] at hk
        exact ⟨k, θ, hθ, t, ht, C.smoothPoint_other hk.1 hk.2 (by linarith) t⟩
    obtain ⟨g1, hin⟩ := C.height_tilt_eq hθ ht hu
    set ψ := θ + C.tilt k θ * t with hψ
    obtain ⟨f1, f2⟩ := C.smooth_side (C.side ψ k) hin hu
    have hside : C.side ψ (C.side ψ k) = k := by
      simp only [side]
      split_ifs
      · rfl
      · exact C.sw_sw k
    rw [hside] at f1 f2
    refine ⟨C.side ψ k, ψ, hin, t, ht, ?_⟩
    simp [tiltPoint, f1, f2, g1, ← hψ]

/-- A piece of a loop over an interval is a piece of another with the same strand there. -/
theorem centre_eventually {y' g' s' : Fin n → ℝ → ℝ} {g s y : Fin n → ℝ → ℝ} {ε ε' : ℝ}
    {k k' : Fin n} {S : Set ℝ} (hS : IsOpen S) {θ₁ : ℝ} (h₁ : θ₁ ∈ S)
    (hf : ∀ θ ∈ S, y' k' θ = y k θ ∧ g' k' θ = g k θ) :
    ∀ᶠ θ in 𝓝 θ₁, tiltPoint y' g' s' ε' k' θ 0 = tiltPoint y g s ε k θ 0 := by
  filter_upwards [hS.mem_nhds h₁] with θ hθ
  simp [tiltPoint, hf θ hθ]

/-- **The skein triple of the crossing.** -/
theorem isFramedSkeinTriple :
    IsFramedSkeinTriple (thickenedOrientation Surface.torusOrientation) (C.bands 1) (C.bands (-1))
      C.smoothBands := by
  have hc := C.pos
  have hπ := Real.two_le_pi
  have hR := C.radius
  have hcR : 12 * C.c ≤ C.R * C.c := mul_le_mul_of_nonneg_right hR hc.le
  have hw := C.window_lt
  have hneg : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hsh : ∀ κ : ℝ, |κ| = 1 → ∀ (k : Fin n) (θ t : ℝ) (j : ℤ),
      tiltPoint y (C.height κ) C.tilt C.ε k (θ + j * (2 * Real.pi)) t =
        tiltPoint y (C.height κ) C.tilt C.ε ((π ^ j) k) θ t := fun κ hκ k θ t j =>
    tiltPoint_add_turns (C.isLoop hκ) C.tilt_add_two_pi k θ t j
  have hbase : ∀ k, ∃ i t₀ P, 0 < P ∧ ∀ κ : ℝ, |κ| = 1 → ∀ θ t,
      C.bands κ i (t₀ + θ / P, t) = tiltPoint y (C.height κ) C.tilt C.ε k θ t := by
    intro k
    obtain ⟨i, ⟨j, hj⟩, -⟩ := existsUnique_sameCycle_cycleMin π k
    have hd : (0 : ℝ) < Function.minimalPeriod π (cycleMin π i) := by
      exact_mod_cast period_pos π (cycleMin π i)
    refine ⟨i, j / Function.minimalPeriod π (cycleMin π i),
      2 * Real.pi * Function.minimalPeriod π (cycleMin π i), by positivity, fun κ hκ θ t => ?_⟩
    show tiltPoint _ _ _ _ _ (angle π _ _) _ = _
    rw [show angle π (cycleMin π i) ((j : ℝ) / Function.minimalPeriod π (cycleMin π i) +
        θ / (2 * Real.pi * Function.minimalPeriod π (cycleMin π i))) =
        θ + j * (2 * Real.pi) by simp only [angle]; field_simp; ring, hsh κ hκ, hj]
  refine ⟨C.ball, C.isOrientedBall_ball, C.isBandFamily_bands abs_one, C.isBandFamily_bands hneg,
    C.isBandFamily_smoothBands, ?_, ?_, C.bandSet_inter_ball, ?_, C.bandSet_smooth_inter_ball,
    C.bandSet_diff_ball, ?_, ?_⟩
  · obtain ⟨i, t₀, P, hP, hi⟩ := hbase C.a
    refine ⟨i, t₀ + C.θ₀ / P, C.c / P, 1, div_pos hc hP, abs_one, fun x hx r hr => ?_⟩
    have e : t₀ + C.θ₀ / P + C.c / P * x = t₀ + (C.θ₀ + C.c * x) / P := by ring
    have hx6 : |x| ≤ 6 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [one_mul, e, hi 1 abs_one, hi (-1) hneg, (C.tiltPoint_strip 1 hx6 (abs_le.2 hr)).1,
      (C.tiltPoint_strip (-1) hx6 (abs_le.2 hr)).1, one_mul, neg_one_mul]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, t₀, P, hP, hi⟩ := hbase C.b
    refine ⟨i, t₀ + C.θ₀ / P, C.c / P, -1, div_pos hc hP, hneg, fun x hx r hr => ?_⟩
    have e : t₀ + C.θ₀ / P + C.c / P * x = t₀ + (C.θ₀ + C.c * x) / P := by ring
    have hx6 : |x| ≤ 6 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hr' : |(-1 : ℝ) * r| ≤ 1 := by rw [neg_one_mul, abs_neg]; exact abs_le.2 hr
    rw [e, hi 1 abs_one, hi (-1) hneg, (C.tiltPoint_strip 1 hx6 hr').2,
      (C.tiltPoint_strip (-1) hx6 hr').2]
    constructor <;>
      · congr 1
        ext l
        fin_cases l <;> simp [underStrip, oppositeOverStrip]
  · intro i v t ht hout
    obtain ⟨j, θ₁, hθ₁, e⟩ := exists_turn C.σ (angle π (cycleMin π i) v)
    have hb : ∀ κ : ℝ, |κ| = 1 → C.bands κ i (v, t) =
        tiltPoint y (C.height κ) C.tilt C.ε ((π ^ j) (cycleMin π i)) θ₁ t := fun κ hκ => by
      show tiltPoint _ _ _ _ _ (angle π _ v) _ = _
      rw [e, hsh κ hκ]
    rw [hb 1 abs_one] at hout
    rw [hb 1 abs_one, hb _ hneg]
    simp only [tiltPoint, C.height_neg_eq hθ₁ ht hout]
  · refine runsAlong_tilted (σ := C.σ) (C.isLoop abs_one) C.isLoop_smooth C.tilt_add_two_pi
      (fun _ _ => rfl) (existsUnique_sameCycle_cycleMin _) _ fun k θ₁ hθ₁ hout => ?_
    rcases le_or_gt |C.coord θ₁| 2 with hu | hu
    · by_cases hk : k = C.a ∨ k = C.b
      · exact absurd (C.mem_ball_of_middle hk (by linarith) (by simp)) hout
      rw [not_or] at hk
      refine ⟨k, ?_⟩
      filter_upwards [(((continuous_id.sub continuous_const).div_const C.c).abs.tendsto
          θ₁).eventually
        (Iio_mem_nhds (show |C.coord θ₁| < 3 by linarith))] with θ hθ
      have hθ' : |C.coord θ| < 3 := hθ
      exact C.smoothPoint_other hk.1 hk.2 (by linarith) 0
    rcases lt_abs.1 hu with hp | hn
    · refine ⟨C.sw k, centre_eventually (S := Ioo (C.θ₀ + 2 * C.c) (C.θ₀ - 2 * C.c + 2 * Real.pi))
        isOpen_Ioo ⟨?_, ?_⟩ fun θ hθ => ?_⟩
      · rw [coord, lt_div_iff₀ hc] at hp; linarith
      · have := hθ₁.2; rw [σ] at this; linarith
      · obtain ⟨f1, f2⟩ := C.smooth_right (C.sw k) hθ
        rw [C.sw_sw] at f1 f2
        exact ⟨f1, f2⟩
    · refine ⟨k, centre_eventually (S := Ioo (C.θ₀ + 2 * C.c - 2 * Real.pi) (C.θ₀ - 2 * C.c))
        isOpen_Ioo ⟨?_, ?_⟩ fun θ hθ => C.smooth_left k hθ⟩
      · have := hθ₁.1; rw [σ] at this; linarith
      · rw [coord, lt_neg, div_lt_iff₀ hc] at hn; linarith
  · refine runsAlong_tilted (σ := C.σ) C.isLoop_smooth (C.isLoop abs_one) (fun _ _ => rfl)
      C.tilt_add_two_pi (existsUnique_sameCycle_cycleMin _) _ fun k θ₁ hθ₁ hout => ?_
    rcases le_or_gt |C.coord θ₁| 2 with hu | hu
    · by_cases hk : k = C.a ∨ k = C.b
      · exact absurd (C.mem_ball_of_smooth_middle hk hu (by simp)) hout
      rw [not_or] at hk
      refine ⟨k, ?_⟩
      filter_upwards [(((continuous_id.sub continuous_const).div_const C.c).abs.tendsto
          θ₁).eventually
        (Iio_mem_nhds (show |C.coord θ₁| < 3 by linarith))] with θ hθ
      have hθ' : |C.coord θ| < 3 := hθ
      exact (C.smoothPoint_other hk.1 hk.2 (by linarith) 0).symm
    rcases lt_abs.1 hu with hp | hn
    · refine ⟨C.sw k, centre_eventually (S := Ioo (C.θ₀ + 2 * C.c) (C.θ₀ - 2 * C.c + 2 * Real.pi))
        isOpen_Ioo ⟨?_, ?_⟩ fun θ hθ => ?_⟩
      · rw [coord, lt_div_iff₀ hc] at hp; linarith
      · have := hθ₁.2; rw [σ] at this; linarith
      · exact ⟨(C.smooth_right k hθ).1.symm, (C.smooth_right k hθ).2.symm⟩
    · refine ⟨k, centre_eventually (S := Ioo (C.θ₀ + 2 * C.c - 2 * Real.pi) (C.θ₀ - 2 * C.c))
        isOpen_Ioo ⟨?_, ?_⟩ fun θ hθ => ?_⟩
      · have := hθ₁.1; rw [σ] at this; linarith
      · rw [coord, lt_neg, div_lt_iff₀ hc] at hn; linarith
      · exact ⟨(C.smooth_left k hθ).1.symm, (C.smooth_left k hθ).2.symm⟩

end CrossingScale

end Homfly.TorusLoop
