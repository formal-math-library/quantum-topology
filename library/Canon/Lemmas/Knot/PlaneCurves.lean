/-
Curves in the plane of complex numbers: round circles and segments of the real axis, the calculus
behind the examples of diagrams in planar surfaces.
-/
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Curves in the plane

* `Knot.PlaneCurve.roundCircle c ρ`: the circle of centre `c` and radius `ρ`, run through once in
  a period `1`.
* `Knot.PlaneCurve.axisArc α β`: the segment of the real axis from `α` to `α + β`.
* `Knot.PlaneCurve.closedBall_planar`: a closed disc is a compact surface with boundary.
-/

open Set Metric
open scoped ContDiff Real

namespace Knot.PlaneCurve

/-! ### Linear independence of two vectors of the plane -/

/-- Two complex numbers whose determinant does not vanish are linearly independent over the real
numbers. -/
theorem linearIndependent_pair_of_det_ne_zero {z w : ℂ} (h : z.re * w.im - z.im * w.re ≠ 0) :
    LinearIndependent ℝ ![z, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im,
    add_zero, Complex.zero_im] at h1 h2
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination w.im * h1 - w.re * h2
  · refine (mul_eq_zero.1 ?_).resolve_right h
    linear_combination z.re * h2 - z.im * h1

/-! ### Round circles -/

/-- The circle of centre `c` and radius `ρ`, run through once, anticlockwise for positive `ρ`, in
a period `1`. -/
noncomputable def roundCircle (c : ℂ) (ρ : ℝ) (t : ℝ) : ℂ :=
  circleMap c ρ (2 * π * t)

variable {c : ℂ} {ρ : ℝ}

/-- The velocity of a round circle. -/
theorem hasDerivAt_roundCircle (c : ℂ) (ρ t : ℝ) :
    HasDerivAt (roundCircle c ρ) ((2 * π) • (circleMap 0 ρ (2 * π * t) * Complex.I)) t := by
  have h := (hasDerivAt_circleMap c ρ (2 * π * t)).scomp t
    ((hasDerivAt_id t).const_mul (2 * π))
  rw [mul_one] at h
  exact h

/-- The velocity of a round circle. -/
theorem deriv_roundCircle (c : ℂ) (ρ t : ℝ) :
    deriv (roundCircle c ρ) t = (2 * π) • (circleMap 0 ρ (2 * π * t) * Complex.I) :=
  (hasDerivAt_roundCircle c ρ t).deriv

/-- A round circle is smooth. -/
theorem contDiff_roundCircle (c : ℂ) (ρ : ℝ) : ContDiff ℝ ∞ (roundCircle c ρ) :=
  (contDiff_circleMap c ρ).comp (contDiff_const.mul contDiff_id)

/-- A round circle has period `1`. -/
theorem roundCircle_periodic (c : ℂ) (ρ : ℝ) : Function.Periodic (roundCircle c ρ) 1 := fun t => by
  simp only [roundCircle]
  rw [mul_add, mul_one]
  exact periodic_circleMap c ρ _

/-- The velocity of a round circle of radius not zero does not vanish. -/
theorem deriv_roundCircle_ne_zero (c : ℂ) (hρ : ρ ≠ 0) (t : ℝ) :
    deriv (roundCircle c ρ) t ≠ 0 := by
  rw [deriv_roundCircle]
  refine smul_ne_zero (by positivity) (mul_ne_zero ?_ Complex.I_ne_zero)
  rw [← sub_zero (circleMap 0 ρ (2 * π * t))]
  exact sub_ne_zero.2 (circleMap_ne_center hρ)

/-- A round circle of radius not zero is run through once in a period. -/
theorem roundCircle_injOn (c : ℂ) (hρ : ρ ≠ 0) : InjOn (roundCircle c ρ) (Ico (0 : ℝ) 1) := by
  intro s hs t ht h
  have h2 := injOn_circleMap_of_abs_sub_le' (c := c) (a := 0) (b := 2 * π) hρ (by linarith)
    (x₁ := 2 * π * s) ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
    (x₂ := 2 * π * t) ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩ h
  exact mul_left_cancel₀ (by positivity) h2

/-- The points of a round circle. -/
theorem range_roundCircle (c : ℂ) (ρ : ℝ) : range (roundCircle c ρ) = sphere c |ρ| := by
  rw [← range_circleMap]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨2 * π * t, rfl⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨θ / (2 * π), ?_⟩
    simp only [roundCircle]
    rw [mul_div_cancel₀ _ (by positivity)]

/-- The points of a round circle are at the distance of its radius from its centre. -/
theorem dist_roundCircle (c : ℂ) (ρ t : ℝ) : dist (roundCircle c ρ t) c = |ρ| :=
  mem_sphere.1 (range_roundCircle c ρ ▸ mem_range_self t)

/-- A round circle starts at the point of the circle to the right of the centre. -/
theorem roundCircle_zero (c : ℂ) (ρ : ℝ) : roundCircle c ρ 0 = c + ρ := by
  simp [roundCircle, circleMap]

/-- Half-way a round circle is at the point of the circle to the left of the centre. -/
theorem roundCircle_half (c : ℂ) (ρ : ℝ) : roundCircle c ρ (1 / 2) = c - ρ := by
  have h : (2 * π * (1 / 2) : ℝ) = π := by ring
  simp only [roundCircle, circleMap]
  rw [h, Complex.exp_pi_mul_I]
  ring

/-- The imaginary part of a point of a circle about the origin. -/
theorem roundCircle_im (ρ t : ℝ) : (roundCircle 0 ρ t).im = ρ * Real.sin (2 * π * t) :=
  circleMap_zero_im ρ _

/-- The real part of a point of a circle about the origin. -/
theorem roundCircle_re (ρ t : ℝ) : (roundCircle 0 ρ t).re = ρ * Real.cos (2 * π * t) :=
  circleMap_zero_re ρ _

/-- The square of the distance between a point of a circle about the origin and the point `a` of
the real axis. -/
theorem norm_sq_roundCircle_sub (ρ a t : ℝ) :
    ‖roundCircle 0 ρ t - (a : ℂ)‖ ^ 2 = ρ ^ 2 + a ^ 2 - 2 * a * ρ * Real.cos (2 * π * t) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    roundCircle_re, roundCircle_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * t)]

/-- A circle about the origin meets the real axis at the start and half-way. -/
theorem roundCircle_im_eq_zero_iff (hρ : ρ ≠ 0) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (roundCircle 0 ρ t).im = 0 ↔ t = 0 ∨ t = 1 / 2 := by
  rw [roundCircle_im, mul_eq_zero, or_iff_right hρ, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (n : ℝ) = 2 * t := by
      have := Real.pi_pos
      field_simp at hn ⊢
      linarith
    have h2 : (0 : ℝ) ≤ n := by rw [h1]; linarith [ht.1]
    have h3 : (n : ℝ) < 2 := by rw [h1]; linarith [ht.2]
    have h4 : 0 ≤ n := by exact_mod_cast h2
    have h5 : n < 2 := by exact_mod_cast h3
    interval_cases n
    · left
      simp at h1
      linarith
    · right
      simp at h1
      linarith
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by ring⟩

/-! ### Discs -/

/-- A closed disc of positive radius is a compact surface with boundary in the plane: it is
compact, it is the closure of its interior, and its frontier is one simple closed curve. -/
theorem closedBall_planar (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsCompact (closedBall c r) ∧ closure (interior (closedBall c r)) = closedBall c r ∧
      ∃ (n : ℕ) (γ : Fin n → ℝ → ℂ), (∀ k, Continuous (γ k)) ∧
        (∀ k, Function.Periodic (γ k) 1) ∧
        (∀ k k', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ k t = γ k' t' → k = k' ∧ t = t') ∧
        frontier (closedBall c r) = ⋃ k, range (γ k) := by
  refine ⟨isCompact_closedBall c r, ?_, 1, fun _ => roundCircle c r,
    fun _ => (contDiff_roundCircle c r).continuous, fun _ => roundCircle_periodic c r,
    fun k k' t ht t' ht' h => ⟨Subsingleton.elim k k', roundCircle_injOn c hr.ne' ht ht' h⟩, ?_⟩
  · rw [interior_closedBall c hr.ne', closure_ball c hr.ne']
  · rw [frontier_closedBall c hr.ne', iUnion_const, range_roundCircle, abs_of_pos hr]

/-! ### Annuli -/

/-- The interior of a closed annulus about the origin is the open annulus. -/
theorem interior_annulus {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    interior (closedBall (0 : ℂ) r' \ ball 0 r) = ball (0 : ℂ) r' \ closedBall 0 r := by
  rw [sdiff_eq, interior_inter, interior_compl, interior_closedBall _ hr'.ne',
    closure_ball _ hr.ne', ← sdiff_eq]

/-- The closure of an open annulus about the origin is the closed annulus. -/
theorem closure_annulus {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    closure (ball (0 : ℂ) r' \ closedBall 0 r) = closedBall (0 : ℂ) r' \ ball 0 r := by
  apply Subset.antisymm
  · exact closure_minimal (fun z hz => ⟨ball_subset_closedBall hz.1, fun h =>
      hz.2 (ball_subset_closedBall h)⟩) (isClosed_closedBall.sdiff isOpen_ball)
  · intro z hz
    rw [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hρ : 0 < ‖z‖ := hr.trans_le hz2
    have hd : 0 < r' - r := sub_pos.2 hrr'
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs0, hs1, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * (r' - r) ≤ ε := by
      refine ⟨min 1 (ε / (r' - r)), lt_min one_pos (div_pos hε hd), min_le_left _ _, ?_⟩
      calc min 1 (ε / (r' - r)) * (r' - r) ≤ ε / (r' - r) * (r' - r) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = ε := div_mul_cancel₀ _ hd.ne'
    have haρ : (1 + s * ((r + r') / 2 / ‖z‖ - 1)) * ‖z‖ = ‖z‖ + s * ((r + r') / 2 - ‖z‖) := by
      field_simp
    have ha0 : 0 < 1 + s * ((r + r') / 2 / ‖z‖ - 1) := by
      have hpos : 0 < (1 + s * ((r + r') / 2 / ‖z‖ - 1)) * ‖z‖ := by
        rw [haρ]
        nlinarith
      exact (pos_iff_pos_of_mul_pos hpos).2 hρ
    refine ⟨((1 + s * ((r + r') / 2 / ‖z‖ - 1) : ℝ) : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha0, haρ]
      nlinarith
    · rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha0, haρ, not_le]
      nlinarith
    · have h1 : z - ((1 + s * ((r + r') / 2 / ‖z‖ - 1) : ℝ) : ℂ) * z =
          ((s * (1 - (r + r') / 2 / ‖z‖) : ℝ) : ℂ) * z := by
        push_cast
        ring
      have h2 : s * (1 - (r + r') / 2 / ‖z‖) * ‖z‖ = s * (‖z‖ - (r + r') / 2) := by
        field_simp
      have h3 : |‖z‖ - (r + r') / 2| ≤ (r' - r) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← abs_of_pos hρ, ← abs_mul, abs_of_pos hρ, h2, abs_mul, abs_of_pos hs0]
      nlinarith

/-- The frontier of a closed annulus about the origin consists of its two boundary circles. -/
theorem frontier_annulus {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    frontier (closedBall (0 : ℂ) r' \ ball 0 r) = sphere (0 : ℂ) r ∪ sphere 0 r' := by
  rw [frontier, (isClosed_closedBall.sdiff isOpen_ball).closure_eq,
    interior_annulus hr (hr.trans hrr')]
  ext z
  simp only [mem_sdiff, mem_closedBall, mem_ball, mem_union, mem_sphere, dist_zero_right, not_and,
    not_lt, not_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inr h
    · exact Or.inl (le_antisymm (h3 h) h2)
  · rintro (h | h)
    · exact ⟨⟨by linarith, h.ge⟩, fun _ => h.le⟩
    · exact ⟨⟨h.le, by linarith⟩, fun h' => absurd h h'.ne⟩

/-- A closed annulus about the origin is a compact surface with boundary: it is compact, it is
the closure of its interior, and its frontier consists of the two boundary circles. -/
theorem annulus_planar {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    IsCompact (closedBall (0 : ℂ) r' \ ball 0 r) ∧
      closure (interior (closedBall (0 : ℂ) r' \ ball 0 r)) = closedBall (0 : ℂ) r' \ ball 0 r ∧
      ∃ (n : ℕ) (γ : Fin n → ℝ → ℂ), (∀ k, Continuous (γ k)) ∧
        (∀ k, Function.Periodic (γ k) 1) ∧
        (∀ k k', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ k t = γ k' t' → k = k' ∧ t = t') ∧
        frontier (closedBall (0 : ℂ) r' \ ball 0 r) = ⋃ k, range (γ k) := by
  have hr' := hr.trans hrr'
  refine ⟨(isCompact_closedBall 0 r').diff isOpen_ball, ?_, 2,
    ![roundCircle 0 r, roundCircle 0 r'], ?_, ?_, ?_, ?_⟩
  · rw [interior_annulus hr hr', closure_annulus hr hrr']
  · intro k
    fin_cases k
    · exact (contDiff_roundCircle 0 r).continuous
    · exact (contDiff_roundCircle 0 r').continuous
  · intro k
    fin_cases k
    · exact roundCircle_periodic 0 r
    · exact roundCircle_periodic 0 r'
  · intro k k' t ht t' ht' h
    have hn := congrArg (fun z : ℂ => dist z 0) h
    fin_cases k <;> fin_cases k'
    · exact ⟨rfl, roundCircle_injOn 0 hr.ne' ht ht' h⟩
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, dist_roundCircle, abs_of_pos hr, abs_of_pos hr'] at hn
      exact absurd hn hrr'.ne
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, dist_roundCircle, abs_of_pos hr, abs_of_pos hr'] at hn
      exact absurd hn hrr'.ne'
    · exact ⟨rfl, roundCircle_injOn 0 hr'.ne' ht ht' h⟩
  · rw [frontier_annulus hr hrr']
    ext z
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, range_roundCircle, abs_of_pos hr, abs_of_pos hr']

/-- Two concentric circles of different radii are not the range of one continuous curve: their
union is not connected. -/
theorem sphere_union_sphere_ne_range {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') {γ : ℝ → ℂ}
    (hγ : Continuous γ) : sphere (0 : ℂ) r ∪ sphere 0 r' ≠ range γ := by
  intro h
  have hr' := hr.trans hrr'
  obtain ⟨z, -, hzu, hzv⟩ := isPreconnected_range hγ (ball 0 ((r + r') / 2))
    (closedBall 0 ((r + r') / 2))ᶜ isOpen_ball isClosed_closedBall.isOpen_compl
    (by
      rw [← h]
      rintro z (hz | hz)
      · left
        rw [mem_ball, mem_sphere.1 hz]
        linarith
      · right
        rw [mem_compl_iff, mem_closedBall, mem_sphere.1 hz, not_le]
        linarith)
    (by
      rw [← h]
      refine ⟨(r : ℂ), Or.inl ?_, ?_⟩
      · rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        linarith)
    (by
      rw [← h]
      refine ⟨(r' : ℂ), Or.inr ?_, ?_⟩
      · rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
      · rw [mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr', not_le]
        linarith)
  exact hzv (ball_subset_closedBall hzu)

/-- The two ends `0` and `1` of the unit interval belong to it. -/
theorem pair_subset_Icc : ({0, 1} : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
  rintro s (rfl | rfl) <;> simp

/-! ### Segments of the real axis -/

/-- The segment of the real axis from `α` to `α + β`. -/
def axisArc (α β t : ℝ) : ℂ :=
  ((α + t * β : ℝ) : ℂ)

variable {α β : ℝ}

/-- The velocity of a segment of the real axis. -/
theorem hasDerivAt_axisArc (α β t : ℝ) : HasDerivAt (axisArc α β) (β : ℂ) t := by
  have h : HasDerivAt (fun t : ℝ => α + t * β) β t := by
    simpa using ((hasDerivAt_id t).mul_const β).const_add α
  exact h.ofReal_comp

/-- The velocity of a segment of the real axis. -/
theorem deriv_axisArc (α β t : ℝ) : deriv (axisArc α β) t = (β : ℂ) :=
  (hasDerivAt_axisArc α β t).deriv

/-- A segment of the real axis is smooth. -/
theorem contDiff_axisArc (α β : ℝ) : ContDiff ℝ ∞ (axisArc α β) := by
  unfold axisArc
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

/-- The distance from the origin of a point of a segment of the real axis. -/
theorem norm_axisArc (α β t : ℝ) : ‖axisArc α β t‖ = |α + t * β| := by
  rw [axisArc, Complex.norm_real, Real.norm_eq_abs]

/-- Two points of segments of the real axis are equal exactly when their coordinates are. -/
theorem axisArc_eq_axisArc_iff {α' β' t t' : ℝ} :
    axisArc α β t = axisArc α' β' t' ↔ α + t * β = α' + t' * β' := by
  rw [axisArc, axisArc, Complex.ofReal_inj]

/-- The starting point of a segment of the real axis. -/
theorem axisArc_zero (α β : ℝ) : axisArc α β 0 = (α : ℂ) := by
  rw [axisArc, zero_mul, add_zero]

/-- The end point of a segment of the real axis. -/
theorem axisArc_one (α β : ℝ) : axisArc α β 1 = ((α + β : ℝ) : ℂ) := by
  rw [axisArc, one_mul]

/-- A segment of the real axis meets a circle about the origin only where the circle meets the
axis: at its start, to the right, or half-way, to the left. -/
theorem axisArc_eq_roundCircle_iff (hρ : ρ ≠ 0) {s t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    axisArc α β s = roundCircle 0 ρ t ↔
      (t = 0 ∧ α + s * β = ρ) ∨ (t = 1 / 2 ∧ α + s * β = -ρ) := by
  constructor
  · intro h
    have him : (roundCircle 0 ρ t).im = 0 := by
      rw [← h, axisArc, Complex.ofReal_im]
    rcases (roundCircle_im_eq_zero_iff hρ ht).1 him with rfl | rfl
    · left
      rw [roundCircle_zero, zero_add, axisArc, Complex.ofReal_inj] at h
      exact ⟨rfl, h⟩
    · right
      rw [roundCircle_half, zero_sub, axisArc, ← Complex.ofReal_neg, Complex.ofReal_inj] at h
      exact ⟨rfl, h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rw [roundCircle_zero, zero_add, axisArc, h]
    · rw [roundCircle_half, zero_sub, axisArc, h, Complex.ofReal_neg]

/-- A segment of the real axis that is not constant is injective. -/
theorem axisArc_injective (α : ℝ) (hβ : β ≠ 0) : Function.Injective (axisArc α β) :=
  fun _ _ h => mul_right_cancel₀ hβ (add_left_cancel (axisArc_eq_axisArc_iff.1 h))

/-- The velocity of a segment of the real axis that is not constant does not vanish. -/
theorem deriv_axisArc_ne_zero (α : ℝ) (hβ : β ≠ 0) (t : ℝ) : deriv (axisArc α β) t ≠ 0 := by
  rw [deriv_axisArc]
  exact Complex.ofReal_ne_zero.2 hβ

/-! ### Four radial segments between two circles about the origin -/

/-- The radial segment in the direction `i ^ k` from the circle of radius `r` to the circle of
radius `r'` about the origin. -/
noncomputable def spoke (r r' : ℝ) (k : Fin 4) (t : ℝ) : ℂ :=
  axisArc r (r' - r) t * Complex.I ^ (k : ℕ)

variable {r r' : ℝ}

/-- The four powers of the imaginary unit are different. -/
theorem I_pow_injective {k k' : Fin 4} (h : Complex.I ^ (k : ℕ) = Complex.I ^ (k' : ℕ)) :
    k = k' := by
  fin_cases k <;> fin_cases k' <;> first
    | rfl
    | (exfalso; norm_num [pow_succ, Complex.ext_iff] at h)

/-- The radial segments are smooth. -/
theorem contDiff_spoke (r r' : ℝ) (k : Fin 4) : ContDiff ℝ ∞ (spoke r r' k) :=
  (contDiff_axisArc r (r' - r)).mul contDiff_const

/-- The velocity of the radial segments does not vanish. -/
theorem deriv_spoke_ne_zero (hrr' : r < r') (k : Fin 4) (t : ℝ) : deriv (spoke r r' k) t ≠ 0 := by
  have h : HasDerivAt (spoke r r' k) (((r' - r : ℝ) : ℂ) * Complex.I ^ (k : ℕ)) t :=
    (hasDerivAt_axisArc r (r' - r) t).mul_const _
  rw [h.deriv]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (sub_pos.2 hrr').ne')
    (pow_ne_zero _ Complex.I_ne_zero)

/-- The radial segments start on the circle of radius `r`. -/
theorem spoke_zero (r r' : ℝ) (k : Fin 4) : spoke r r' k 0 = (r : ℂ) * Complex.I ^ (k : ℕ) := by
  rw [spoke, axisArc_zero]

/-- The radial segments end on the circle of radius `r'`. -/
theorem spoke_one (r r' : ℝ) (k : Fin 4) : spoke r r' k 1 = (r' : ℂ) * Complex.I ^ (k : ℕ) := by
  rw [spoke, axisArc_one]
  congr 2
  ring

/-- The distance from the origin of a point of a radial segment. -/
theorem norm_spoke (r r' : ℝ) (k : Fin 4) (t : ℝ) : ‖spoke r r' k t‖ = |r + t * (r' - r)| := by
  rw [spoke, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, norm_axisArc]

/-- The radial segments are embedded and do not meet. -/
theorem spoke_injective (hr : 0 < r) (hrr' : r < r') {k k' : Fin 4} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : spoke r r' k t = spoke r r' k' t') :
    k = k' ∧ t = t' := by
  have h1 := mul_nonneg ht.1 (sub_pos.2 hrr').le
  have h1' := mul_nonneg ht'.1 (sub_pos.2 hrr').le
  have hn := congrArg norm h
  rw [norm_spoke, norm_spoke, abs_of_pos (by linarith), abs_of_pos (by linarith)] at hn
  have htt' : t = t' := mul_right_cancel₀ (sub_pos.2 hrr').ne' (add_left_cancel hn)
  subst htt'
  have h0 : axisArc r (r' - r) t ≠ 0 := by
    rw [← norm_pos_iff, norm_axisArc, abs_of_pos (by linarith)]
    linarith
  exact ⟨I_pow_injective (mul_left_cancel₀ h0 h), rfl⟩

/-- Between their ends the radial segments lie strictly between the two circles. -/
theorem spoke_mem_shell (hr : 0 < r) (hrr' : r < r') (k : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : spoke r r' k t ∈ ball (0 : ℂ) r' \ closedBall 0 r := by
  have h1 := mul_pos ht.1 (sub_pos.2 hrr')
  have h2 := mul_lt_of_lt_one_left (sub_pos.2 hrr') ht.2
  rw [mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, norm_spoke, not_le,
    abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-! ### A segment of the real axis crossed by a circle -/

/-- The strands of the diagram that consists of the segment of the real axis from `1` to `3` and
the circle of radius `2` about the origin. -/
noncomputable def ringStrand : Fin 1 ⊕ Fin 1 → ℝ → ℂ :=
  Sum.elim (fun _ => axisArc 1 2) fun _ => roundCircle 0 2

/-- The segment and the circle meet once, at the point `2`: half-way on the segment and at the
start of the circle. Neither meets itself. -/
theorem ringStrand_eq_iff {a b : Fin 1 ⊕ Fin 1} {s t : ℝ}
    (hs : s ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) a)
    (ht : t ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) b)
    (hne : (a, s) ≠ (b, t)) (h : ringStrand a s = ringStrand b t) :
    (a = Sum.inl 0 ∧ s = 1 / 2 ∧ b = Sum.inr 0 ∧ t = 0) ∨
      (a = Sum.inr 0 ∧ s = 0 ∧ b = Sum.inl 0 ∧ t = 1 / 2) := by
  rcases a with i | j <;> rcases b with i' | j'
  · change axisArc 1 2 s = axisArc 1 2 t at h
    exact absurd (Prod.ext (congrArg Sum.inl (Subsingleton.elim i i'))
      (axisArc_injective 1 two_ne_zero h)) hne
  · change axisArc 1 2 s = roundCircle 0 2 t at h
    change t ∈ Ico (0 : ℝ) 1 at ht
    change s ∈ Icc (0 : ℝ) 1 at hs
    rcases (axisArc_eq_roundCircle_iff two_ne_zero ht).1 h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact Or.inl ⟨congrArg Sum.inl (Subsingleton.elim i 0), by linarith,
        congrArg Sum.inr (Subsingleton.elim j' 0), rfl⟩
    · exact absurd hs.1 (by linarith)
  · change roundCircle 0 2 s = axisArc 1 2 t at h
    change s ∈ Ico (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    rcases (axisArc_eq_roundCircle_iff two_ne_zero hs).1 h.symm with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact Or.inr ⟨congrArg Sum.inr (Subsingleton.elim j 0), rfl,
        congrArg Sum.inl (Subsingleton.elim i' 0), by linarith⟩
    · exact absurd ht.1 (by linarith)
  · change roundCircle 0 2 s = roundCircle 0 2 t at h
    exact absurd (Prod.ext (congrArg Sum.inr (Subsingleton.elim j j'))
      (roundCircle_injOn 0 two_ne_zero hs ht h)) hne

/-- The circle starts at the point where it meets the segment. -/
theorem ringStrand_inr_zero : ringStrand (Sum.inr 0) 0 = ringStrand (Sum.inl 0) (1 / 2) := by
  show roundCircle 0 2 0 = axisArc 1 2 (1 / 2)
  rw [roundCircle_zero, axisArc, zero_add]
  norm_num

/-- The segment and the circle cross: where they meet, their velocities are linearly
independent. -/
theorem ringStrand_transverse {a b : Fin 1 ⊕ Fin 1} {s t : ℝ}
    (hs : s ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) a)
    (ht : t ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) b)
    (hne : (a, s) ≠ (b, t)) (h : ringStrand a s = ringStrand b t) :
    LinearIndependent ℝ ![deriv (ringStrand a) s, deriv (ringStrand b) t] := by
  have hc : deriv (roundCircle 0 2) 0 = ((4 * π : ℝ) : ℂ) * Complex.I := by
    rw [deriv_roundCircle, mul_zero, circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      Complex.real_smul]
    push_cast
    ring
  have ha : ∀ u, deriv (axisArc 1 2) u = ((2 : ℝ) : ℂ) := deriv_axisArc 1 2
  rcases ringStrand_eq_iff hs ht hne h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine linearIndependent_pair_of_det_ne_zero ?_
    show (deriv (axisArc 1 2) (1 / 2)).re * (deriv (roundCircle 0 2) 0).im -
      (deriv (axisArc 1 2) (1 / 2)).im * (deriv (roundCircle 0 2) 0).re ≠ 0
    rw [ha, hc]
    simp [Real.pi_ne_zero]
  · refine linearIndependent_pair_of_det_ne_zero ?_
    show (deriv (roundCircle 0 2) 0).re * (deriv (axisArc 1 2) (1 / 2)).im -
      (deriv (roundCircle 0 2) 0).im * (deriv (axisArc 1 2) (1 / 2)).re ≠ 0
    rw [ha, hc]
    simp [Real.pi_ne_zero]

/-- No point of the segment and the circle is met three times. -/
theorem ringStrand_no_triple {a b d : Fin 1 ⊕ Fin 1} {s t u : ℝ}
    (hs : s ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) a)
    (ht : t ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) b)
    (hu : u ∈ Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => Ico (0 : ℝ) 1) d)
    (hab : (a, s) ≠ (b, t)) (had : (a, s) ≠ (d, u)) (hbd : (b, t) ≠ (d, u))
    (h : ringStrand a s = ringStrand b t) : ringStrand a s ≠ ringStrand d u := by
  intro h'
  rcases ringStrand_eq_iff hs ht hab h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases ringStrand_eq_iff hs hu had h' with ⟨-, -, rfl, rfl⟩ | ⟨e, -⟩
    · exact hbd rfl
    · exact absurd e (by simp)
  · rcases ringStrand_eq_iff hs hu had h' with ⟨e, -⟩ | ⟨-, -, rfl, rfl⟩
    · exact absurd e (by simp)
    · exact hbd rfl

/-! ### An arc over a disc -/

/-- Half of an ellipse about the origin, from `-3` over the point `2 i` to `3`. -/
noncomputable def capArc (t : ℝ) : ℂ :=
  ((-3 * Real.cos (π * t) : ℝ) : ℂ) + ((2 * Real.sin (π * t) : ℝ) : ℂ) * Complex.I

/-- The velocity of the half ellipse. -/
theorem hasDerivAt_capArc (t : ℝ) : HasDerivAt capArc
    (((3 * π * Real.sin (π * t) : ℝ) : ℂ) +
      ((2 * π * Real.cos (π * t) : ℝ) : ℂ) * Complex.I) t := by
  have hl : HasDerivAt (fun t : ℝ => π * t) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h1 : HasDerivAt (fun t : ℝ => -3 * Real.cos (π * t)) (3 * π * Real.sin (π * t)) t := by
    exact (hl.cos.const_mul (-3)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.sin (π * t)) (2 * π * Real.cos (π * t)) t := by
    exact (hl.sin.const_mul 2).congr_deriv (by ring)
  exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)

/-- The half ellipse is smooth. -/
theorem contDiff_capArc : ContDiff ℝ ∞ capArc := by
  unfold capArc
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).mul contDiff_const)

/-- The velocity of the half ellipse does not vanish. -/
theorem deriv_capArc_ne_zero (t : ℝ) : deriv capArc t ≠ 0 := by
  rw [(hasDerivAt_capArc t).deriv]
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re, Complex.add_im,
    Complex.mul_im, zero_add, Complex.zero_im] at h1 h2
  have := Real.sin_sq_add_cos_sq (π * t)
  have hπ := Real.pi_pos
  have hs : Real.sin (π * t) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc : Real.cos (π * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by positivity)
    · exact h
  rw [hs, hc] at this
  norm_num at this

/-- The square of the distance from the origin of a point of the half ellipse. -/
theorem norm_sq_capArc (t : ℝ) : ‖capArc t‖ ^ 2 = 4 + 5 * Real.cos (π * t) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, capArc, Complex.normSq_add_mul_I]
  nlinarith [Real.sin_sq_add_cos_sq (π * t)]

/-- The half ellipse starts at `-3`. -/
theorem capArc_zero : capArc 0 = -3 := by
  simp [capArc]

/-- The half ellipse ends at `3`. -/
theorem capArc_one : capArc 1 = 3 := by
  simp [capArc]

/-- The half ellipse is embedded. -/
theorem capArc_injOn : InjOn capArc (Icc (0 : ℝ) 1) := by
  intro s hs t ht h
  have hπ := Real.pi_pos
  have h1 := congrArg Complex.re h
  simp only [capArc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
  have h2 : Real.cos (π * s) = Real.cos (π * t) := by linarith
  have h3 := Real.injOn_cos ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h2
  exact mul_left_cancel₀ hπ.ne' h3

/-- Between its ends the half ellipse lies strictly between the circles of radii `1` and `3`
about the origin. -/
theorem capArc_mem_shell {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    capArc t ∈ ball (0 : ℂ) 3 \ closedBall 0 1 := by
  have hπ := Real.pi_pos
  have hn := norm_sq_capArc t
  have hs : 0 < Real.sin (π * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])
  have hsc := Real.sin_sq_add_cos_sq (π * t)
  rw [mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le]
  constructor <;> nlinarith [norm_nonneg (capArc t)]

/-! ### An arc that goes around the origin -/

/-- Two thirds of the circle of radius `3` about the origin: the arc that runs anticlockwise from
the point of angle `π / 3` through the point `-3` to the point of angle `5π / 3`. -/
noncomputable def closureArc (t : ℝ) : ℂ :=
  roundCircle 0 3 (1 / 6 + 2 / 3 * t)

/-- The arc around the origin is smooth. -/
theorem contDiff_closureArc : ContDiff ℝ ∞ closureArc :=
  (contDiff_roundCircle 0 3).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- The velocity of the arc around the origin does not vanish. -/
theorem deriv_closureArc_ne_zero (t : ℝ) : deriv closureArc t ≠ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 6 + 2 / 3 * t) (2 / 3) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 / 3 : ℝ)).const_add (1 / 6 : ℝ)
  have h : HasDerivAt closureArc ((2 / 3 : ℝ) • deriv (roundCircle 0 3) (1 / 6 + 2 / 3 * t)) t :=
    ((hasDerivAt_roundCircle 0 3 _).scomp t h1).congr_deriv (by rw [deriv_roundCircle])
  rw [h.deriv]
  exact smul_ne_zero (by norm_num) (deriv_roundCircle_ne_zero 0 three_ne_zero _)

/-- The arc around the origin is embedded. -/
theorem closureArc_injOn : InjOn closureArc (Icc (0 : ℝ) 1) := by
  intro s hs t ht h
  have h1 := roundCircle_injOn 0 three_ne_zero
    (show (1 / 6 + 2 / 3 * s : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (show (1 / 6 + 2 / 3 * t : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩) h
  linarith

/-- The arc around the origin lies on the circle of radius `3`. -/
theorem norm_closureArc (t : ℝ) : ‖closureArc t‖ = 3 := by
  have h := dist_roundCircle 0 3 (1 / 6 + 2 / 3 * t)
  rwa [dist_zero_right, abs_of_pos three_pos] at h

/-- Half-way the arc around the origin is at the point `-3`. -/
theorem closureArc_half : closureArc (1 / 2) = -3 := by
  rw [closureArc, show (1 / 6 + 2 / 3 * (1 / 2) : ℝ) = 1 / 2 by norm_num, roundCircle_half]
  norm_num

/-- The arc around the origin starts at the point `3 / 2 + (3 √3 / 2) i`. -/
theorem closureArc_zero : closureArc 0 = ⟨3 / 2, 3 * √3 / 2⟩ := by
  have h : 2 * π * (1 / 6 + 2 / 3 * 0) = π / 3 := by ring
  apply Complex.ext
  · rw [closureArc, roundCircle_re, h, Real.cos_pi_div_three]
    norm_num
  · rw [closureArc, roundCircle_im, h, Real.sin_pi_div_three]
    ring

/-- The arc around the origin ends at the point `3 / 2 - (3 √3 / 2) i`. -/
theorem closureArc_one : closureArc 1 = ⟨3 / 2, -(3 * √3 / 2)⟩ := by
  have h : 2 * π * (1 / 6 + 2 / 3 * 1) = 2 * π - π / 3 := by ring
  apply Complex.ext
  · rw [closureArc, roundCircle_re, h, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [closureArc, roundCircle_im, h, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    ring

/-- The square of the distance between a point of the arc around the origin and the point `8`. -/
theorem norm_sq_closureArc_sub (t : ℝ) :
    ‖closureArc t - 8‖ ^ 2 = 73 - 48 * Real.cos (2 * π * (1 / 6 + 2 / 3 * t)) := by
  have h := norm_sq_roundCircle_sub 3 8 (1 / 6 + 2 / 3 * t)
  rw [Complex.ofReal_ofNat] at h
  rw [closureArc, h]
  ring

/-- The arc around the origin starts at the distance `7` from the point `8`. -/
theorem dist_closureArc_zero : dist (closureArc 0) 8 = 7 := by
  have h : 2 * π * (1 / 6 + 2 / 3 * 0) = π / 3 := by ring
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_closureArc_sub, h,
    Real.cos_pi_div_three]
  norm_num

/-- The arc around the origin ends at the distance `7` from the point `8`. -/
theorem dist_closureArc_one : dist (closureArc 1) 8 = 7 := by
  have h : 2 * π * (1 / 6 + 2 / 3 * 1) = 2 * π - π / 3 := by ring
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_closureArc_sub, h,
    Real.cos_two_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Between its ends the arc around the origin is at a distance of more than `7` from the
point `8`. -/
theorem lt_dist_closureArc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 7 < dist (closureArc t) 8 := by
  have hπ := Real.pi_pos
  have hc : Real.cos (2 * π * (1 / 6 + 2 / 3 * t)) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    rcases le_total t (1 / 2) with h | h
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [ht.1])
        (by nlinarith [ht.1])
    · rw [← Real.cos_two_pi_sub (2 * π * (1 / 6 + 2 / 3 * t))]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [ht.2])
        (by nlinarith [ht.2])
  have h := norm_sq_closureArc_sub t
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (closureArc t - 8)]

end Knot.PlaneCurve
