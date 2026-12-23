import Canon.Lemmas.Analysis.ArcCrossingSum
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Arcs across a round disc

An arc in a closed round disc of the complex plane with only its ends on the boundary circle cuts
the disc into two sides. The sides are told apart by the integral of `dw / (w - q)` along the arc,
as a function of the point `q`: corrected by a branch of the logarithm on the disc it is locally
constant, and it jumps by `2πi` across the arc. So disjoint arcs do not separate each other's ends,
and the side of an arc on which a second arc lies can be read off the order of the four ends on the
circle.

Two disjoint arcs in a ball are also joined by a segment which does not meet them again and is not
tangent to them: the shortest one in the sense of the hyperbolic geometry of the ball, whose lines
are the segments.

## Main definitions

* `Published.Links.DiscArcs.IsCrosscut`: an arc across a disc.
* `Published.Links.DiscArcs.side`: the function that tells the sides of the arc apart.

## Main results

* `Published.Links.DiscArcs.IsCrosscut.lt_iff_lt`: disjoint arcs do not separate each other's ends.
* `Published.Links.DiscArcs.IsCrosscut.cross_neg_iff`: the side on which a point lies.
* `Published.Links.DiscArcs.exists_segment`: the segment between two disjoint arcs.
* `Published.Links.DiscArcs.exists_right_segment`: the segment between two arcs that face each other
  lies on the right of both.
-/

open Set Filter Metric ComplexCurve
open scoped Topology InnerProductSpace

namespace Published.Links.DiscArcs

/-- The argument of `1 - exp (x I)`. -/
theorem arg_one_sub_exp {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) :
    Complex.arg (1 - Complex.exp (x * Complex.I)) = (x - Real.pi) / 2 := by
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h : 1 - Complex.exp (x * Complex.I) = (2 * Real.sin (x / 2) : ℝ) *
      (Complex.cos ((x - Real.pi) / 2 : ℝ) + Complex.sin ((x - Real.pi) / 2 : ℝ) * Complex.I) := by
    have hc : Real.cos ((x - Real.pi) / 2) = Real.sin (x / 2) := by
      rw [sub_div, Real.cos_sub_pi_div_two]
    have hs' : Real.sin ((x - Real.pi) / 2) = -Real.cos (x / 2) := by
      rw [sub_div, Real.sin_sub_pi_div_two]
    have h2 : x = 2 * (x / 2) := by ring
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs']
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul,
        Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      nth_rw 1 [h2]
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    · simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul,
        Complex.add_im, Complex.ofReal_re, Complex.mul_I_im, Complex.ofReal_im, zero_add]
      nth_rw 1 [h2]
      rw [Real.sin_two_mul]
      ring
  rw [h, Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, by linarith⟩]

/-- The values of the logarithm of `1 - exp (x I)` at `x` and at `-x`. -/
theorem log_one_sub_exp_sub {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) :
    Complex.log (1 - Complex.exp (x * Complex.I)) -
      Complex.log (1 - Complex.exp ((-x : ℝ) * Complex.I)) = (x - Real.pi : ℝ) * Complex.I := by
  have h2 : 1 - Complex.exp ((-x : ℝ) * Complex.I) =
      starRingEnd ℂ (1 - Complex.exp (x * Complex.I)) := by
    rw [map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    congr 2
    ring
  have harg := arg_one_sub_exp h0 h1
  rw [h2, Complex.log_conj _ (by rw [harg]; intro h; linarith [Real.pi_pos]), Complex.sub_conj,
    Complex.log_im, harg]
  congr 2
  ring

/-- Two points of a circle seen from one another. -/
theorem inv_mul_circleMap_sub (c : ℂ) {r : ℝ} (hr : r ≠ 0) (α β : ℝ) :
    (c - circleMap c r α)⁻¹ * (circleMap c r β - circleMap c r α) =
      1 - Complex.exp ((β - α : ℝ) * Complex.I) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 := Complex.exp_ne_zero (α * Complex.I)
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, circleMap, circleMap]
  have h2 : c - (c + r * Complex.exp (α * Complex.I)) = -(r * Complex.exp (α * Complex.I)) := by
    ring
  rw [h2]
  field_simp
  ring

/-- The function `ComplexCurve.endValue` in terms of angles. -/
theorem endValue_circleMap (c : ℂ) {r : ℝ} (hr : r ≠ 0) {φ θ ψ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi))
    (hψ : ψ ∈ Ioo 0 (2 * Real.pi)) (hne : ψ ≠ θ) :
    endValue c (circleMap c r (φ + ψ)) (circleMap c r φ) (circleMap c r (φ + θ)) =
      (if ψ < θ then θ - 2 * Real.pi else θ : ℝ) * Complex.I := by
  rw [endValue, inv_mul_circleMap_sub c hr, inv_mul_circleMap_sub c hr,
    inv_mul_circleMap_sub c hr, inv_mul_circleMap_sub c hr]
  have h1 := log_one_sub_exp_sub hψ.1 hψ.2
  rw [show φ + θ - (φ + ψ) = θ - ψ by ring, show φ - (φ + ψ) = -ψ by ring,
    show φ + ψ - (φ + θ) = -(θ - ψ) by ring, show φ + ψ - φ = ψ by ring]
  rcases lt_or_gt_of_ne hne with h | h
  · have h2 := log_one_sub_exp_sub (x := θ - ψ) (by linarith) (by linarith [hθ.2, hψ.1])
    rw [if_pos h]
    push_cast at h1 h2 ⊢
    linear_combination h1 + h2
  · have h2 := log_one_sub_exp_sub (x := -(θ - ψ)) (by linarith) (by linarith [hθ.1, hψ.2])
    rw [if_neg h.not_gt]
    rw [neg_neg] at h2
    push_cast at h1 h2 ⊢
    linear_combination h1 - h2

/-- Every point of a circle is seen from the centre under an angle counted from a given one. -/
theorem exists_angle {c : ℂ} {r : ℝ} {x : ℂ} (hx : x ∈ sphere c r) (φ : ℝ) :
    ∃ ψ ∈ Ico 0 (2 * Real.pi), x = circleMap c r (φ + ψ) := by
  have hr : 0 ≤ r := by
    rw [← mem_sphere.1 hx]
    exact dist_nonneg
  have h1 : x ∈ range (circleMap c r) := by rwa [range_circleMap, abs_of_nonneg hr]
  obtain ⟨y, rfl⟩ := h1
  obtain ⟨ψ, hψ, h2⟩ := (periodic_circleMap c r).exists_mem_Ico Real.two_pi_pos y φ
  exact ⟨ψ - φ, ⟨by linarith [hψ.1], by linarith [hψ.2]⟩, by rw [h2, add_sub_cancel]⟩

/-- The arc `β [a, b]` crosses the closed disc with centre `c` and radius `r`: it is continuously
differentiable and without double points, and only its two ends lie on the boundary circle. -/
structure IsCrosscut (β β' : ℝ → ℂ) (a b : ℝ) (c : ℂ) (r : ℝ) : Prop where
  /-- The parameter interval is not degenerate. -/
  lt : a < b
  /-- The velocity. -/
  hasDerivAt : ∀ t, HasDerivAt β (β' t) t
  /-- The velocity is continuous. -/
  continuous_deriv : Continuous β'
  /-- There are no double points. -/
  injOn : InjOn β (Icc a b)
  /-- The arc begins on the circle. -/
  norm_left : ‖β a - c‖ = r
  /-- The arc ends on the circle. -/
  norm_right : ‖β b - c‖ = r
  /-- The rest of the arc lies in the open disc. -/
  norm_lt : ∀ t ∈ Ioo a b, ‖β t - c‖ < r

/-- The function of the point `q` that tells the sides of the arc `β [a, b]` in a disc with centre
`c` apart: the integral of `dw / (w - q)` along the arc less a branch of the logarithm of
`(β b - q) / (β a - q)` on the disc. -/
noncomputable def side (β β' : ℝ → ℂ) (a b : ℝ) (c q : ℂ) : ℂ :=
  (∫ t in a..b, β' t / (β t - q)) -
    (Complex.log ((c - β b)⁻¹ * (q - β b)) - Complex.log ((c - β a)⁻¹ * (q - β a)))

namespace IsCrosscut

variable {β β' : ℝ → ℂ} {a b : ℝ} {c : ℂ} {r : ℝ}

/-- The arc is continuous. -/
theorem continuous (h : IsCrosscut β β' a b c r) : Continuous β :=
  continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt

/-- The arc lies in the closed disc. -/
theorem norm_le (h : IsCrosscut β β' a b c r) {t : ℝ} (ht : t ∈ Icc a b) : ‖β t - c‖ ≤ r := by
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · exact h.norm_left.le
  rcases eq_or_lt_of_le ht.2 with rfl | h2
  · exact h.norm_right.le
  exact (h.norm_lt t ⟨h1, h2⟩).le

/-- The arc is a closed set. -/
theorem isClosed_image (h : IsCrosscut β β' a b c r) : IsClosed (β '' Icc a b) :=
  (isCompact_Icc.image h.continuous).isClosed

/-- Seen from a point of the circle, the closed disc lies in a half plane. -/
theorem mem_slitPlane {x : ℂ} (hx : ‖x - c‖ = r) {q : ℂ} (hq : q ∈ closedBall c r)
    (hne : q ≠ x) : (c - x)⁻¹ * (q - x) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, inv_mul_eq_div]
  exact Or.inl (re_div_pos_of_norm_sub_le hx (by rwa [← dist_eq_norm]) hne)

/-- Off the arc, `side` is continuous on the disc. -/
theorem continuousOn_side (h : IsCrosscut β β' a b c r) :
    ContinuousOn (side β β' a b c) (closedBall c r \ β '' Icc a b) := by
  have h1 := LogIntegral.continuousOn_integral h.continuous h.continuous_deriv a b
  rw [uIcc_of_le h.lt.le] at h1
  refine (h1.mono fun q hq => hq.2).sub (ContinuousOn.sub ?_ ?_)
  · refine ContinuousOn.clog (by fun_prop) fun q hq => mem_slitPlane h.norm_right hq.1 ?_
    rintro rfl
    exact hq.2 ⟨b, right_mem_Icc.2 h.lt.le, rfl⟩
  · refine ContinuousOn.clog (by fun_prop) fun q hq => mem_slitPlane h.norm_left hq.1 ?_
    rintro rfl
    exact hq.2 ⟨a, left_mem_Icc.2 h.lt.le, rfl⟩

/-- The exponential of `side` is constant off the arc. -/
theorem exp_side (h : IsCrosscut β β' a b c r) {q : ℂ} (hq : q ∈ closedBall c r \ β '' Icc a b) :
    Complex.exp (side β β' a b c q) = (c - β b) / (c - β a) := by
  have hqa : q ≠ β a := by
    rintro rfl
    exact hq.2 ⟨a, left_mem_Icc.2 h.lt.le, rfl⟩
  have hqb : q ≠ β b := by
    rintro rfl
    exact hq.2 ⟨b, right_mem_Icc.2 h.lt.le, rfl⟩
  have h1 := LogIntegral.exp_integral_mul h.hasDerivAt h.continuous_deriv (a := a) (b := b) (q := q)
    (by
      rw [uIcc_of_le h.lt.le]
      rintro t ht rfl
      exact hq.2 ⟨t, ht, rfl⟩)
  have hz2 := Complex.slitPlane_ne_zero (mem_slitPlane h.norm_right hq.1 hqb)
  have hz1 := Complex.slitPlane_ne_zero (mem_slitPlane h.norm_left hq.1 hqa)
  have hc2 : c - β b ≠ 0 := fun h => hz2 (by rw [h, inv_zero, zero_mul])
  have hc1 : c - β a ≠ 0 := fun h => hz1 (by rw [h, inv_zero, zero_mul])
  have hs1 : q - β a ≠ 0 := sub_ne_zero.2 hqa
  have hs2 : q - β b ≠ 0 := sub_ne_zero.2 hqb
  have hs1' : β a - q ≠ 0 := sub_ne_zero.2 hqa.symm
  have hE : Complex.exp (∫ t in a..b, β' t / (β t - q)) = (β b - q) / (β a - q) := by
    rw [eq_div_iff hs1']
    exact h1
  rw [side, Complex.exp_sub, Complex.exp_sub, Complex.exp_log hz2, Complex.exp_log hz1, hE]
  field_simp
  ring

/-- On a connected part of the disc off the arc, `side` is constant. -/
theorem side_eq (h : IsCrosscut β β' a b c r) {K : Set ℂ} (hK : IsPreconnected K)
    (hsub : K ⊆ closedBall c r \ β '' Icc a b) {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) :
    side β β' a b c p = side β β' a b c q :=
  eq_of_exp_eq_of_isPreconnected hK (h.continuousOn_side.mono hsub)
    (fun _ hx => h.exp_side (hsub hx)) hp hq

/-- On the boundary circle, `side` is given by the ends of the arc. -/
theorem side_eq_endValue (h : IsCrosscut β β' a b c r) {q : ℂ}
    (hq : q ∈ sphere c r \ β '' Icc a b) :
    side β β' a b c q = endValue c q (β a) (β b) := by
  have hq' : ∀ t ∈ uIcc a b, (c - q)⁻¹ * (β t - q) ∈ Complex.slitPlane := by
    intro t ht
    rw [uIcc_of_le h.lt.le] at ht
    rw [Complex.mem_slitPlane_iff, inv_mul_eq_div]
    exact Or.inl (re_div_pos_of_norm_sub_le (by rw [← dist_eq_norm]; exact hq.1) (h.norm_le ht)
      (by rintro rfl; exact hq.2 ⟨t, ht, rfl⟩))
  rw [side, endValue, LogIntegral.integral_eq_log_sub_log h.hasDerivAt h.continuous_deriv hq']

/-- Every value of `side` is taken on the boundary circle, since an arc does not separate the
plane. -/
theorem exists_mem_sphere (h : IsCrosscut β β' a b c r) {q : ℂ}
    (hq : q ∈ closedBall c r \ β '' Icc a b) :
    ∃ x ∈ sphere c r \ β '' Icc a b, side β β' a b c q = side β β' a b c x := by
  by_contra hcon
  push Not at hcon
  set V : Set ℂ := {x | x ∈ closedBall c r \ β '' Icc a b ∧
    side β β' a b c q = side β β' a b c x} with hV
  have hopen : IsOpen (β '' Icc a b)ᶜ := h.isClosed_image.isOpen_compl
  have hVopen : IsOpen V := by
    refine Metric.isOpen_iff.2 fun x hx => ?_
    have hxb : x ∈ ball c r := by
      refine lt_of_le_of_ne hx.1.1 fun hd => hcon x ⟨hd, hx.1.2⟩ hx.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter hopen) x ⟨hxb, hx.1.2⟩
    have hsub : ball x ε ⊆ closedBall c r \ β '' Icc a b := fun y hy =>
      ⟨ball_subset_closedBall (hball hy).1, (hball hy).2⟩
    exact ⟨ε, hε, fun y hy => ⟨hsub hy, hx.2.trans
      (h.side_eq (convex_ball x ε).isPreconnected hsub (mem_ball_self hε) hy)⟩⟩
  have hclos : closure V ∩ (β '' Icc a b)ᶜ ⊆ V := by
    rintro x ⟨hx, hxβ⟩
    have hxc : x ∈ closedBall c r := closure_minimal (fun y hy => hy.1.1) isClosed_closedBall hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hxβ
    obtain ⟨y, hyV, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    have hsub : ball x ε ∩ closedBall c r ⊆ closedBall c r \ β '' Icc a b := fun z hz =>
      ⟨hz.2, hball hz.1⟩
    exact ⟨⟨hxc, hxβ⟩, hyV.2.trans (h.side_eq
      ((convex_ball x ε).inter (convex_closedBall c r)).isPreconnected hsub
      ⟨by rwa [mem_ball, dist_comm], hyV.1.1⟩ ⟨mem_ball_self hε, hxc⟩)⟩
  have hall := (Jordan.IsArc.of_Icc h.lt h.continuous.continuousOn h.injOn).isPreconnected_compl
    |>.subset_of_closure_inter_subset hVopen ⟨q, hq.2, hq, rfl⟩ hclos
  -- a point outside the disc
  have hr : 0 ≤ r := h.norm_left ▸ norm_nonneg _
  have hfar : c + (r + 1 : ℝ) ∉ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  refine hfar (hall (fun hmem => hfar ?_)).1.1
  obtain ⟨t, ht, htx⟩ := hmem
  rw [← htx, mem_closedBall, dist_eq_norm]
  exact h.norm_le ht

/-- A line that crosses the arc transversally leaves it on both sides. -/
theorem eventually_notMem (h : IsCrosscut β β' a b c r) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {w : ℂ}
    (hw : cross (β' t₀) w ≠ 0) : ∀ᶠ s : ℝ in 𝓝[≠] 0, β t₀ + s * w ∉ β '' Icc a b := by
  have hα : HasDerivAt (fun s : ℝ => β t₀ + s * w) w 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) (1 * w) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
    rw [one_mul] at h1
    exact h1.const_add (β t₀)
  obtain ⟨η, hη, hray, -⟩ := exists_forall_ne_ray hα (h.hasDerivAt t₀) (by simp) hw
  have hcl : IsClosed (β '' (Icc a b ∩ {t | η ≤ |t - t₀|})) := by
    refine ((isCompact_Icc.inter_right ?_).image h.continuous).isClosed
    exact isClosed_le continuous_const (by fun_prop)
  have hnot : β t₀ + (0 : ℝ) * w ∉ β '' (Icc a b ∩ {t | η ≤ |t - t₀|}) := by
    rintro ⟨t, ⟨ht, ht'⟩, hbt⟩
    rw [Complex.ofReal_zero, zero_mul, add_zero] at hbt
    have h2 := h.injOn ht ht₀ hbt
    rw [mem_ofPred_eq, h2, sub_self, abs_zero] at ht'
    exact ht'.not_gt hη
  have h1 := hα.continuousAt.eventually (hcl.isOpen_compl.mem_nhds hnot)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hη),
    self_mem_nhdsWithin] with s hs hsη hs0
  rintro ⟨t, ht, hts⟩
  by_cases htη : |t - t₀| < η
  · refine hray s (t - t₀) (by simpa [Real.dist_eq] using hsη) htη hs0 0 le_rfl ?_
    rw [add_sub_cancel, hts]
    simp
  · exact hs ⟨t, ⟨ht, not_lt.1 htη⟩, hts⟩

/-- **The value of `side` on the two sides of the arc.** Let a segment leave the arc transversally
at an inner point and not meet it again in the disc.  Then the value of `side` at its end differs
from a value of `side` on the circle by `2πi`, with the sign that tells to which side of the arc the
segment goes. -/
theorem exists_side_sub_side (h : IsCrosscut β β' a b c r) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {w : ℂ}
    (hw : cross (β' t₀) w ≠ 0) (hseg : ∀ s ∈ Ioc (0 : ℝ) 1, β t₀ + s * w ∉ β '' Icc a b)
    (hq : β t₀ + w ∈ closedBall c r) :
    ∃ x ∈ sphere c r \ β '' Icc a b, side β β' a b c (β t₀ + w) - side β β' a b c x =
      2 * Real.pi * Complex.I * Real.sign (cross (β' t₀) w) := by
  have ht₀' := Ioo_subset_Icc_self ht₀
  set α : ℝ → ℂ := fun s => β t₀ + s * w with hαdef
  have hα : HasDerivAt α w 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) (1 * w) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
    rw [one_mul] at h1
    exact h1.const_add (β t₀)
  have hαc : Continuous α := by fun_prop
  have hα0 : α 0 = β t₀ := by simp [hαdef]
  have hα1 : α 1 = β t₀ + w := by simp [hαdef]
  obtain ⟨l₁, l₂, hl₁, hl₂, hjump⟩ := exists_tendsto_integral_of_cross_ne_zero hα h.hasDerivAt
    h.continuous_deriv ht₀ hα0 (fun t ht hbt => h.injOn ht ht₀' hbt) hw
  -- the branch of the logarithm at the crossing
  set L : ℂ → ℂ := fun q => Complex.log ((c - β b)⁻¹ * (q - β b)) -
    Complex.log ((c - β a)⁻¹ * (q - β a)) with hL
  have hpb : β t₀ ∈ ball c r := by
    rw [mem_ball, dist_eq_norm]
    exact h.norm_lt t₀ ht₀
  have hLc : Tendsto (fun s => L (α s)) (𝓝 0) (𝓝 (L (β t₀))) := by
    have h1 : ContinuousAt L (β t₀) := by
      refine ContinuousAt.sub ?_ ?_
      · refine ContinuousAt.clog (by fun_prop) (mem_slitPlane h.norm_right
          (ball_subset_closedBall hpb) fun he => ?_)
        exact ht₀.2.ne (h.injOn ht₀' (right_mem_Icc.2 h.lt.le) he)
      · refine ContinuousAt.clog (by fun_prop) (mem_slitPlane h.norm_left
          (ball_subset_closedBall hpb) fun he => ?_)
        exact ht₀.1.ne' (h.injOn ht₀' (left_mem_Icc.2 h.lt.le) he)
    have h2 : Tendsto α (𝓝 0) (𝓝 (β t₀)) := hα0 ▸ hαc.tendsto 0
    exact h1.tendsto.comp h2
  have hside : ∀ s, side β β' a b c (α s) = (∫ t in a..b, β' t / (β t - α s)) - L (α s) :=
    fun s => rfl
  -- on the side of the segment
  have hright : side β β' a b c (β t₀ + w) = l₁ - L (β t₀) := by
    have hsub : α '' Ioc 0 1 ⊆ closedBall c r \ β '' Icc a b := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨?_, hseg s hs⟩
      have h1 := (convex_closedBall c r) (ball_subset_closedBall hpb) hq
        (show 0 ≤ 1 - s by linarith [hs.2]) hs.1.le (by ring)
      convert h1 using 1
      simp only [hαdef, Complex.real_smul]
      push_cast
      ring
    have hev : (fun _ => side β β' a b c (β t₀ + w)) =ᶠ[𝓝[>] (0 : ℝ)] fun s =>
        (∫ t in a..b, β' t / (β t - α s)) - L (α s) := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
      rw [← hside, ← hα1]
      exact h.side_eq (isPreconnected_Ioc.image α hαc.continuousOn) hsub
        ⟨1, right_mem_Ioc.2 one_pos, rfl⟩ ⟨s, hs, rfl⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
      (hl₁.sub (hLc.mono_left nhdsWithin_le_nhds))
  -- on the other side
  obtain ⟨x, hx, hleft⟩ : ∃ x ∈ sphere c r \ β '' Icc a b,
      side β β' a b c x = l₂ - L (β t₀) := by
    have h1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), α s ∈ closedBall c r \ β '' Icc a b := by
      have h2 := (h.eventually_notMem ht₀' hw).filter_mono (nhdsLT_le_nhdsNE 0)
      have h3 : ∀ᶠ s in 𝓝[<] (0 : ℝ), α s ∈ ball c r :=
        nhdsWithin_le_nhds (hαc.continuousAt.eventually (isOpen_ball.mem_nhds (hα0.symm ▸ hpb)))
      filter_upwards [h2, h3] with s hs hs'
      exact ⟨ball_subset_closedBall hs', hs⟩
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    obtain ⟨s₀, hs₀⟩ : (Ioo δ 0).Nonempty := nonempty_Ioo.2 hδ
    obtain ⟨x, hx, hxs⟩ := h.exists_mem_sphere (hsub hs₀)
    refine ⟨x, hx, ?_⟩
    have hev : (fun _ => side β β' a b c x) =ᶠ[𝓝[<] (0 : ℝ)] fun s =>
        (∫ t in a..b, β' t / (β t - α s)) - L (α s) := by
      filter_upwards [Ioo_mem_nhdsLT hδ] with s hs
      rw [← hside, ← hxs]
      exact h.side_eq (isPreconnected_Ioo.image α hαc.continuousOn) (image_subset_iff.2 hsub)
        ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
      (hl₂.sub (hLc.mono_left nhdsWithin_le_nhds))
  refine ⟨x, hx, ?_⟩
  rw [hright, hleft, sub_sub_sub_cancel_right, hjump]

section Angle

variable {φ θ : ℝ}

/-- The value of `side` at a point of the circle in terms of angles. -/
theorem side_circleMap (h : IsCrosscut β β' a b c r) (ha : β a = circleMap c r φ)
    (hb : β b = circleMap c r (φ + θ)) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) {ψ : ℝ}
    (hψ : ψ ∈ Ico 0 (2 * Real.pi)) (hx : circleMap c r (φ + ψ) ∉ β '' Icc a b) :
    side β β' a b c (circleMap c r (φ + ψ)) =
      (if ψ < θ then θ - 2 * Real.pi else θ : ℝ) * Complex.I := by
  have hr : 0 ≤ r := h.norm_left ▸ norm_nonneg _
  have hr' : r ≠ 0 := by
    rintro rfl
    refine h.lt.ne (h.injOn (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) ?_)
    rw [ha, hb, circleMap_zero_radius]
    rfl
  rw [h.side_eq_endValue ⟨circleMap_mem_sphere c hr _, hx⟩, ha, hb]
  refine endValue_circleMap c hr' hθ ⟨lt_of_le_of_ne hψ.1 ?_, hψ.2⟩ ?_
  · rintro rfl
    exact hx ⟨a, left_mem_Icc.2 h.lt.le, by rw [ha, add_zero]⟩
  · rintro rfl
    exact hx ⟨b, right_mem_Icc.2 h.lt.le, hb⟩

/-- **Disjoint arcs in a disc do not separate each other's ends.** A connected part of the disc
that does not meet the arc has all its points on the circle on one side of the two ends. -/
theorem lt_iff_lt (h : IsCrosscut β β' a b c r) (ha : β a = circleMap c r φ)
    (hb : β b = circleMap c r (φ + θ)) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) {K : Set ℂ}
    (hK : IsPreconnected K) (hsub : K ⊆ closedBall c r \ β '' Icc a b) {ψ ψ' : ℝ}
    (hψ : ψ ∈ Ico 0 (2 * Real.pi)) (hψ' : ψ' ∈ Ico 0 (2 * Real.pi))
    (hx : circleMap c r (φ + ψ) ∈ K) (hx' : circleMap c r (φ + ψ') ∈ K) : ψ < θ ↔ ψ' < θ := by
  have h1 := h.side_eq hK hsub hx hx'
  rw [h.side_circleMap ha hb hθ hψ (hsub hx).2, h.side_circleMap ha hb hθ hψ' (hsub hx').2] at h1
  have h2 := mul_right_cancel₀ Complex.I_ne_zero h1
  rw [Complex.ofReal_inj] at h2
  have := Real.pi_pos
  by_cases h3 : ψ < θ <;> by_cases h4 : ψ' < θ <;> simp only [h3, h4, if_true, if_false] at h2 ⊢ <;>
    linarith

/-- **The side of an arc in a disc on which a point lies.** Let a segment leave the arc
transversally at an inner point and end, without meeting the arc again, in a connected part of the
disc that does not meet the arc and contains a point of the circle.  The segment goes to the right
of the arc exactly if this point lies between the first and the second end of the arc,
counterclockwise. -/
theorem cross_neg_iff (h : IsCrosscut β β' a b c r) (ha : β a = circleMap c r φ)
    (hb : β b = circleMap c r (φ + θ)) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) {K : Set ℂ}
    (hK : IsPreconnected K) (hsub : K ⊆ closedBall c r \ β '' Icc a b) {ψ : ℝ}
    (hψ : ψ ∈ Ico 0 (2 * Real.pi)) (hx : circleMap c r (φ + ψ) ∈ K) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {w : ℂ} (hw : cross (β' t₀) w ≠ 0)
    (hseg : ∀ s ∈ Ioc (0 : ℝ) 1, β t₀ + s * w ∉ β '' Icc a b) (hq : β t₀ + w ∈ K) :
    cross (β' t₀) w < 0 ↔ ψ < θ := by
  obtain ⟨x, hx', hside⟩ := h.exists_side_sub_side ht₀ hw hseg (hsub hq).1
  obtain ⟨ψ', hψ', rfl⟩ := exists_angle hx'.1 φ
  rw [h.side_eq hK hsub hq hx, h.side_circleMap ha hb hθ hψ (hsub hx).2,
    h.side_circleMap ha hb hθ hψ' hx'.2, ← sub_mul] at hside
  have h1 : ((if ψ < θ then θ - 2 * Real.pi else θ : ℝ) : ℂ) -
      ((if ψ' < θ then θ - 2 * Real.pi else θ : ℝ) : ℂ) =
      (2 * Real.pi * Real.sign (cross (β' t₀) w) : ℝ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hside.trans ?_)
    push_cast
    ring
  rw [← Complex.ofReal_sub, Complex.ofReal_inj] at h1
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · rw [Real.sign_of_neg hneg] at h1
    refine iff_of_true hneg ?_
    by_contra hψθ
    rw [if_neg hψθ] at h1
    split_ifs at h1 <;> linarith
  · rw [Real.sign_of_pos hpos] at h1
    refine iff_of_false hpos.not_gt fun hψθ => ?_
    rw [if_pos hψθ] at h1
    split_ifs at h1 <;> linarith

end Angle

end IsCrosscut

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}

/-- The reversed Cauchy-Schwarz inequality for the form `r² - ⟪p, q⟫` on the open ball. -/
theorem mul_lt_sq_of_norm_lt {p q : E} (hp : ‖p‖ < r) (hne : p ≠ q) :
    (r ^ 2 - ‖p‖ ^ 2) * (r ^ 2 - ‖q‖ ^ 2) < (r ^ 2 - ⟪p, q⟫_ℝ) ^ 2 := by
  have hd : 0 < ‖q - p‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    positivity
  have hA : 0 < r ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hq : ‖q‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have hpq : ⟪p, q⟫_ℝ = ‖p‖ ^ 2 + ⟪p, q - p⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  rw [hq, hpq]
  nlinarith [mul_pos hA hd, sq_nonneg ⟪p, q - p⟫_ℝ]

/-- Two different points of a closed ball have an inner product less than `r²`. -/
theorem inner_lt_sq {p q : E} (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) (hne : p ≠ q) : ⟪p, q⟫_ℝ < r ^ 2 := by
  have h1 := norm_sub_sq_real p q
  have hd : 0 < ‖p - q‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  nlinarith [norm_nonneg p, norm_nonneg q]

/-- Let a curve in a ball be closest to a point `q` at its point `p`, in the sense of hyperbolic
geometry.  Then the curve does not meet the segment from `p` to `q` again, and it is not tangent to
it. -/
theorem forall_ne_of_isClosest {γ : ℝ → E} {v p q : E} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hγ : HasDerivAt γ v s) (hp : γ s = p) (hpr : ‖p‖ < r) (hqr : ‖q‖ < r) (hne : p ≠ q)
    (hmax : ∀ t ∈ Icc a b, (r ^ 2 - ‖γ t‖ ^ 2) * (r ^ 2 - ⟪p, q⟫_ℝ) ^ 2 ≤
      (r ^ 2 - ‖p‖ ^ 2) * (r ^ 2 - ⟪γ t, q⟫_ℝ) ^ 2) :
    (∀ u ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc a b, γ t ≠ p + u • (q - p)) ∧
      ∀ l : ℝ, v = l • (q - p) → l = 0 := by
  have hdet := mul_lt_sq_of_norm_lt hpr hne
  have hC : 0 < r ^ 2 - ⟪p, q⟫_ℝ := sub_pos.2 (inner_lt_sq hpr.le hqr.le hne)
  have hB : 0 < r ^ 2 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  constructor
  · intro u hu t ht hut
    have h1 := hmax t ht
    have h2 : ‖γ t‖ ^ 2 = (1 - u) ^ 2 * ‖p‖ ^ 2 + 2 * u * (1 - u) * ⟪p, q⟫_ℝ + u ^ 2 * ‖q‖ ^ 2 := by
      rw [hut, show p + u • (q - p) = (1 - u) • p + u • q by module, norm_add_sq_real, norm_smul,
        norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h3 : ⟪γ t, q⟫_ℝ = (1 - u) * ⟪p, q⟫_ℝ + u * ‖q‖ ^ 2 := by
      rw [hut, show p + u • (q - p) = (1 - u) • p + u • q by module, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [h2, h3] at h1
    have h4 : 0 < 2 * u * (1 - u) * (r ^ 2 - ⟪p, q⟫_ℝ) + u ^ 2 * (r ^ 2 - ‖q‖ ^ 2) :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])) hC.le)
        (mul_pos (pow_pos hu.1 2) hB)
    nlinarith [mul_pos (sub_pos.2 hdet) h4]
  · intro l hl
    have hmin : IsLocalMin (fun t => (r ^ 2 - ‖p‖ ^ 2) * (r ^ 2 - ⟪γ t, q⟫_ℝ) ^ 2 -
        (r ^ 2 - ‖γ t‖ ^ 2) * (r ^ 2 - ⟪p, q⟫_ℝ) ^ 2) s := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
      have h1 := hmax t ht
      rw [hp]
      linarith
    have h1 : HasDerivAt (fun t => ⟪γ t, q⟫_ℝ) ⟪v, q⟫_ℝ s := by
      simpa using hγ.inner ℝ (hasDerivAt_const s q)
    have h2 : HasDerivAt (fun t => ‖γ t‖ ^ 2) (2 * ⟪γ s, v⟫_ℝ) s := hγ.norm_sq
    have h3 := HasDerivAt.fun_sub
      (HasDerivAt.const_mul (r ^ 2 - ‖p‖ ^ 2) (HasDerivAt.fun_pow (h1.const_sub (r ^ 2)) 2))
      (HasDerivAt.mul_const (h2.const_sub (r ^ 2)) ((r ^ 2 - ⟪p, q⟫_ℝ) ^ 2))
    have h4 := hmin.hasDerivAt_eq_zero h3
    have h5 : ⟪v, q⟫_ℝ = l * (‖q‖ ^ 2 - ⟪p, q⟫_ℝ) := by
      rw [hl, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
    have h6 : ⟪p, v⟫_ℝ = l * (⟪p, q⟫_ℝ - ‖p‖ ^ 2) := by
      rw [hl, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hp, h5, h6] at h4
    by_contra hl0
    have h7 : l * ((r ^ 2 - ⟪p, q⟫_ℝ) * ((r ^ 2 - ⟪p, q⟫_ℝ) ^ 2 -
        (r ^ 2 - ‖p‖ ^ 2) * (r ^ 2 - ‖q‖ ^ 2))) = 0 := by
      norm_num at h4
      nlinarith
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact hl0 h8
    · exact (mul_pos hC (sub_pos.2 hdet)).ne' h8

/-- **A segment between two disjoint arcs in a ball.** Let two disjoint differentiable arcs in a
closed ball have only their ends on the boundary sphere.  Then inner points of the two arcs are
joined by a segment which does not meet the arcs again and is not tangent to them. -/
theorem exists_segment {γ δ γ' δ' : ℝ → E} {a b c d : ℝ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hδ : ∀ t, HasDerivAt δ (δ' t) t) (hab : a < b) (hcd : c < d)
    (ha : ‖γ a‖ = r) (hb : ‖γ b‖ = r) (hc : ‖δ c‖ = r) (hd : ‖δ d‖ = r)
    (hγr : ∀ t ∈ Ioo a b, ‖γ t‖ < r) (hδr : ∀ t ∈ Ioo c d, ‖δ t‖ < r)
    (hne : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, γ s ≠ δ t) :
    ∃ s ∈ Ioo a b, ∃ t ∈ Ioo c d,
      ((∀ u ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc a b, γ x ≠ γ s + u • (δ t - γ s)) ∧
        ∀ l : ℝ, γ' s = l • (δ t - γ s) → l = 0) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc c d, δ x ≠ δ t + u • (γ s - δ t)) ∧
        ∀ l : ℝ, δ' t = l • (γ s - δ t) → l = 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hδc : Continuous δ := continuous_iff_continuousAt.2 fun t => (hδ t).continuousAt
  have hr : 0 ≤ r := ha ▸ norm_nonneg _
  have hγr' : ∀ t ∈ Icc a b, ‖γ t‖ ≤ r := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact ha.le
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact hb.le
    exact (hγr t ⟨h1, h2⟩).le
  have hδr' : ∀ t ∈ Icc c d, ‖δ t‖ ≤ r := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact hc.le
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact hd.le
    exact (hδr t ⟨h1, h2⟩).le
  have hpos : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, 0 < r ^ 2 - ⟪γ s, δ t⟫_ℝ := fun s hs t ht =>
    sub_pos.2 (inner_lt_sq (hγr' s hs) (hδr' t ht) (hne s hs t ht))
  -- the closest pair
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := Icc a b ×ˢ Icc c d)
    (f := fun x : ℝ × ℝ => (r ^ 2 - ‖γ x.1‖ ^ 2) * (r ^ 2 - ‖δ x.2‖ ^ 2) /
      (r ^ 2 - ⟪γ x.1, δ x.2⟫_ℝ) ^ 2)
    ⟨(a, c), left_mem_Icc.2 hab.le, left_mem_Icc.2 hcd.le⟩
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => (pow_pos (hpos x.1 hx.1 x.2 hx.2) 2).ne')
  have hs : s ∈ Icc a b := hs
  have ht : t ∈ Icc c d := ht
  have hle : ∀ s' ∈ Icc a b, ∀ t' ∈ Icc c d,
      (r ^ 2 - ‖γ s'‖ ^ 2) * (r ^ 2 - ‖δ t'‖ ^ 2) * (r ^ 2 - ⟪γ s, δ t⟫_ℝ) ^ 2 ≤
        (r ^ 2 - ‖γ s‖ ^ 2) * (r ^ 2 - ‖δ t‖ ^ 2) * (r ^ 2 - ⟪γ s', δ t'⟫_ℝ) ^ 2 :=
    fun s' hs' t' ht' => (div_le_div_iff₀ (pow_pos (hpos s' hs' t' ht') 2)
      (pow_pos (hpos s hs t ht) 2)).1 (hmax (show (s', t') ∈ Icc a b ×ˢ Icc c d from ⟨hs', ht'⟩))
  -- it lies in the open ball
  have hprod : 0 < (r ^ 2 - ‖γ s‖ ^ 2) * (r ^ 2 - ‖δ t‖ ^ 2) := by
    obtain ⟨s', hs'⟩ := nonempty_Ioo.2 hab
    obtain ⟨t', ht'⟩ := nonempty_Ioo.2 hcd
    have h1 := hle s' (Ioo_subset_Icc_self hs') t' (Ioo_subset_Icc_self ht')
    have h2 : 0 < r ^ 2 - ‖γ s'‖ ^ 2 := by nlinarith [norm_nonneg (γ s'), hγr s' hs']
    have h3 : 0 < r ^ 2 - ‖δ t'‖ ^ 2 := by nlinarith [norm_nonneg (δ t'), hδr t' ht']
    have h4 := (mul_pos (mul_pos h2 h3) (pow_pos (hpos s hs t ht) 2)).trans_le h1
    exact (pos_iff_pos_of_mul_pos h4).2
      (pow_pos (hpos s' (Ioo_subset_Icc_self hs') t' (Ioo_subset_Icc_self ht')) 2)
  have hγs : ‖γ s‖ < r := lt_of_le_of_ne (hγr' s hs) fun h => by
    rw [h, sub_self, zero_mul] at hprod
    exact lt_irrefl _ hprod
  have hδt : ‖δ t‖ < r := lt_of_le_of_ne (hδr' t ht) fun h => by
    rw [h, sub_self, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have hA : 0 < r ^ 2 - ‖γ s‖ ^ 2 := by nlinarith [norm_nonneg (γ s)]
  have hB : 0 < r ^ 2 - ‖δ t‖ ^ 2 := by nlinarith [norm_nonneg (δ t)]
  have hs' : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 (by rintro rfl; exact hγs.ne ha),
    lt_of_le_of_ne hs.2 (by rintro rfl; exact hγs.ne hb)⟩
  have ht' : t ∈ Ioo c d := ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact hδt.ne hc),
    lt_of_le_of_ne ht.2 (by rintro rfl; exact hδt.ne hd)⟩
  refine ⟨s, hs', t, ht', forall_ne_of_isClosest hs' (hγ s) rfl hγs hδt (hne s hs t ht)
    fun x hx => ?_, forall_ne_of_isClosest ht' (hδ t) rfl hδt hγs (hne s hs t ht).symm
    fun x hx => ?_⟩
  · refine le_of_mul_le_mul_right ?_ hB
    linarith [hle x hx t ht]
  · rw [real_inner_comm, real_inner_comm (γ s) (δ x)]
    refine le_of_mul_le_mul_right ?_ hA
    linarith [hle s hs x hx]

end Bridge

/-- Two parallel vectors. -/
theorem exists_eq_smul_of_cross_eq_zero {v w : ℂ} (hw : w ≠ 0) (h : cross v w = 0) :
    ∃ l : ℝ, v = l • w := by
  refine ⟨(v / w).re, ?_⟩
  have h1 : (v / w).im = 0 := by
    rw [Complex.div_im, ← sub_div]
    have : v.im * w.re - v.re * w.im = -cross v w := by
      rw [cross]
      ring
    rw [this, h, neg_zero, zero_div]
  have h2 : v / w = ((v / w).re : ℂ) := Complex.ext rfl h1
  rw [Complex.real_smul, ← h2, div_mul_cancel₀ _ hw]

/-- **Two arcs that face each other.** Let two disjoint arcs cross a disc, the first from a point
`a₀` of the boundary circle to `a₃` and the second from `a₂` to `a₁`, where `a₀`, `a₁`, `a₂`, `a₃`
lie on the circle in counterclockwise order.  Then a straight segment that does not meet the arcs
again joins the two arcs on the right of both. -/
theorem exists_right_segment {γ γ' δ δ' : ℝ → ℂ} {a b a' b' : ℝ} {c : ℂ} {r : ℝ}
    (hγ : IsCrosscut γ γ' a b c r) (hδ : IsCrosscut δ δ' a' b' c r) (hγ' : ∀ t, γ' t ≠ 0)
    (hδ' : ∀ t, δ' t ≠ 0) (hne : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', γ s ≠ δ t) {φ θ₁ θ₂ θ₃ : ℝ}
    (h₁ : 0 < θ₁) (h₂ : θ₁ < θ₂) (h₃ : θ₂ < θ₃) (h₄ : θ₃ < 2 * Real.pi)
    (ha : γ a = circleMap c r φ) (hb : γ b = circleMap c r (φ + θ₃))
    (ha' : δ a' = circleMap c r (φ + θ₂)) (hb' : δ b' = circleMap c r (φ + θ₁)) :
    ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a' b',
      (∀ u ∈ Ioo (0 : ℝ) 1, (∀ x ∈ Icc a b, γ x ≠ γ s + u • (δ t - γ s)) ∧
        ∀ x ∈ Icc a' b', δ x ≠ γ s + u • (δ t - γ s)) ∧
      cross (γ' s) (δ t - γ s) < 0 ∧ cross (δ' t) (γ s - δ t) < 0 := by
  obtain ⟨s, hs, t, ht, ⟨hseg, htan⟩, hseg', htan'⟩ := exists_segment (r := r)
    (fun t => (hγ.hasDerivAt t).sub_const c) (fun t => (hδ.hasDerivAt t).sub_const c) hγ.lt hδ.lt
    hγ.norm_left hγ.norm_right hδ.norm_left hδ.norm_right hγ.norm_lt hδ.norm_lt
    (fun s hs t ht h => hne s hs t ht (sub_left_injective h))
  simp only [sub_sub_sub_cancel_right] at hseg htan hseg' htan'
  have hst : γ s ≠ δ t := hne s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)
  have hseg₁ : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc a b, γ x ≠ γ s + u • (δ t - γ s) :=
    fun u hu x hx h => hseg u hu x hx (by rw [h]; ring)
  have hseg₂ : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc a' b', δ x ≠ δ t + u • (γ s - δ t) :=
    fun u hu x hx h => hseg' u hu x hx (by rw [h]; ring)
  refine ⟨s, hs, t, ht, fun u hu => ⟨hseg₁ u ⟨hu.1, hu.2.le⟩, fun x hx h => ?_⟩, ?_, ?_⟩
  · refine hseg₂ (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ x hx ?_
    rw [h]
    module
  · refine (hγ.cross_neg_iff ha hb ⟨by linarith, h₄⟩ (K := δ '' Icc a' b')
      (isPreconnected_Icc.image δ hδ.continuous.continuousOn) ?_ (ψ := θ₂)
      ⟨by linarith, by linarith⟩ ⟨a', left_mem_Icc.2 hδ.lt.le, ha'⟩ hs ?_ ?_
      ⟨t, Ioo_subset_Icc_self ht, by ring⟩).2 h₃
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hδ.norm_le hx, ?_⟩
      rintro ⟨y, hy, hxy⟩
      exact hne y hy x hx hxy
    · intro h0
      obtain ⟨l, hl⟩ := exists_eq_smul_of_cross_eq_zero (sub_ne_zero.2 hst.symm) h0
      refine hγ' s ?_
      rw [hl, htan l hl, zero_smul]
    · rintro u hu ⟨x, hx, h⟩
      exact hseg₁ u hu x hx (by rw [h, Complex.real_smul])
  · refine (hδ.cross_neg_iff (φ := φ + θ₂) (θ := θ₁ - θ₂ + 2 * Real.pi) ha' ?_
      ⟨by linarith, by linarith⟩ (K := γ '' Icc a b)
      (isPreconnected_Icc.image γ hγ.continuous.continuousOn) ?_ (ψ := 2 * Real.pi - θ₂)
      ⟨by linarith, by linarith⟩ ⟨a, left_mem_Icc.2 hγ.lt.le, ?_⟩ ht ?_ ?_
      ⟨s, Ioo_subset_Icc_self hs, by ring⟩).2 (by linarith)
    · rw [hb', ← periodic_circleMap c r (φ + θ₁)]
      congr 1
      ring
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hγ.norm_le hx, ?_⟩
      rintro ⟨y, hy, hxy⟩
      exact hne x hx y hy hxy.symm
    · rw [ha, ← periodic_circleMap c r φ]
      congr 1
      ring
    · intro h0
      obtain ⟨l, hl⟩ := exists_eq_smul_of_cross_eq_zero (sub_ne_zero.2 hst) h0
      refine hδ' t ?_
      rw [hl, htan' l hl, zero_smul]
    · rintro u hu ⟨x, hx, h⟩
      exact hseg₂ u hu x hx (by rw [h, Complex.real_smul])

end Published.Links.DiscArcs
