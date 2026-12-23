/-
The potential of the vertical part of the connection of a string picture, seen from a point in
front of all the edges.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The potential in front of a string picture

Let `z₀` be a point of the plane in front of all the edges of the picture of a Morse string
link: its imaginary part is smaller than that of every position of every edge.  On the vertical
line through `z₀` the connection `(2πi)⁻¹ ∑_f ε_f Θ_f dlog (z - z_f(t))` of a Wirtinger–KZ family
has only a `dt`-part, and when the variables are made to commute, so that every `Θ_f` becomes the
variable of its string, this part is the derivative of the function

`P(t) = (2πi)⁻¹ ∑_f ε_f log (z₀ - z_f(t))`,

the sum being over the edges `f` that live at the height `t`, with the principal branch of the
logarithm: the numbers `z₀ - z_f(t)` lie in the lower half plane.  Here every edge is counted
at all heights, with its position at the nearer end of its interval of heights when it does not
live at the height; the two edges of a critical point then contribute opposite constants beyond
its level, so `P` is the sum above, and it is continuous across the critical levels.  Along each
string the terms telescope from the point over which the string starts to the point over which
it ends, which are equal: `P` takes the same value at the top and at the bottom of the box.
Hence the abelianised transport of the connection down the front edge of the box is trivial.

## Main definitions and results

* `StringPicture.frontPotential`: the function `P`, for positions `q` extended to the closed
  intervals of heights of the edges.
* `StringPicture.continuous_frontPotential`: it is continuous.
* `StringPicture.IsMorseLike.frontPotential_zero_eq`: its values at the bottom and at the top of
  the box agree.
* `StringPicture.IsMorseLike.hasDerivAt_frontPotential`: its derivative at a height that is not
  an end of the interval of any edge.
* `StringPicture.IsMorseLike.exists_frontPotential`: the three properties together.
-/

open Set
open scoped Real

noncomputable section

namespace Kontsevich

namespace Milnor

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-- The potential in front of a string picture at the height `t`, seen from the point `z₀`:
`(2πi)⁻¹` times the sum over the edges `f` of the sign of `f` times the principal logarithm of
`z₀ - q f t'`, where `q f` is the position of the edge and `t'` is the height of the closed
interval of heights of `f` nearest to `t`. -/
def frontPotential (M : StringPicture m) (q : Fin M.c → ℝ → ℂ) (z₀ : ℂ) (t : ℝ) : ℂ :=
  (2 * (π : ℂ) * Complex.I)⁻¹ *
    ∑ f : Fin M.c, M.dir f * Complex.log (z₀ - q f (max (M.lo f) (min t (M.hi f))))

/-- The height of the closed interval of heights of an edge nearest to a given height lies in
that interval. -/
theorem max_min_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : max a (min t b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- A point in front of a point of the plane differs from it by a number off the negative real
axis. -/
theorem sub_mem_slitPlane_of_im_lt {z₀ z : ℂ} (hz : z₀.im < z.im) : z₀ - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.sub_im]
  exact (sub_neg.2 hz).ne

/-- The potential in front of a string picture is continuous, if the positions are continuous on
the closed intervals of heights of the edges and lie behind the point `z₀`. -/
theorem continuous_frontPotential (hlo : ∀ f, M.lo f ≤ M.hi f) {q : Fin M.c → ℝ → ℂ}
    (hqc : ∀ f, ContinuousOn (q f) (Icc (M.lo f) (M.hi f))) {z₀ : ℂ}
    (hz₀ : ∀ f, ∀ t ∈ Icc (M.lo f) (M.hi f), z₀.im < (q f t).im) :
    Continuous (M.frontPotential q z₀) := by
  unfold frontPotential
  refine continuous_const.mul (continuous_finsetSum _ fun f _ => continuous_const.mul ?_)
  have hcl : Continuous fun t : ℝ => max (M.lo f) (min t (M.hi f)) := by fun_prop
  have hq : Continuous fun t : ℝ => q f (max (M.lo f) (min t (M.hi f))) :=
    (hqc f).comp_continuous hcl fun t => max_min_mem_Icc (hlo f) t
  exact (continuous_const.sub hq).clog fun t =>
    sub_mem_slitPlane_of_im_lt (hz₀ f _ (max_min_mem_Icc (hlo f) t))

namespace IsMorseLike

/-- The potential in front of the picture of a Morse string link takes the same value at the
bottom and at the top of the box: the terms of the two ends of the edges cancel in pairs at
the critical points, and the remaining terms are those of the points over which the strings
start and end. -/
theorem frontPotential_zero_eq (hM : M.IsMorseLike h p) {q : Fin M.c → ℝ → ℂ}
    (hqt : ∀ e, M.IsTip e → q (M.next e) (M.tipLevel e) = q e (M.tipLevel e))
    (hq0 : ∀ e, M.IsFirst e → q e h = p (M.strand e))
    (hq1 : ∀ e, ¬ M.IsTip e → q e 0 = p (M.strand e)) (z₀ : ℂ) :
    M.frontPotential q z₀ 0 = M.frontPotential q z₀ h := by
  classical
  have hlo : ∀ f, max (M.lo f) (min 0 (M.hi f)) = M.lo f := fun f => by
    have h1 := (hM.lo_nonneg_and_hi_le f).1
    have h2 := hM.lo_lt_hi f
    rw [min_eq_left (by linarith), max_eq_left h1]
  have hhi : ∀ f, max (M.lo f) (min h (M.hi f)) = M.hi f := fun f => by
    have h1 := (hM.lo_nonneg_and_hi_le f).2
    have h2 := hM.lo_lt_hi f
    rw [min_eq_right h1, max_eq_right h2.le]
  unfold frontPotential
  simp only [hlo, hhi]
  congr 1
  -- the lower ends: the minima cancel, the bottom ends of the strings remain
  have hdown : ∑ f, M.dir f * Complex.log (z₀ - q f (M.lo f)) =
      ∑ i, -Complex.log (z₀ - p i) := by
    rw [hM.sum_eq_sum_isTip_down, ← hM.sum_not_isTip fun i => -Complex.log (z₀ - p i)]
    have h0 : ∑ e, (if M.IsTip e ∧ M.up e = false then
        M.dir e * Complex.log (z₀ - q e (M.lo e)) +
          M.dir (M.next e) * Complex.log (z₀ - q (M.next e) (M.lo (M.next e))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have ht := hqt e he.1
        rw [tipLevel_eq_lo M he.2] at ht
        rw [hM.dir_next he.1, hM.lo_next e he.1 he.2, ht]
        ring
      · rfl
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rfl
    · have h1 := hM.last e he
      rw [h1.2, hq1 e he, dir, h1.1]
      simp
  -- the upper ends: the maxima cancel, the top ends of the strings remain
  have hup : ∑ f, M.dir f * Complex.log (z₀ - q f (M.hi f)) =
      ∑ i, -Complex.log (z₀ - p i) := by
    rw [hM.sum_eq_sum_isTip_up, ← hM.sum_isFirst fun i => -Complex.log (z₀ - p i)]
    have h0 : ∑ e, (if M.IsTip e ∧ M.up e = true then
        M.dir e * Complex.log (z₀ - q e (M.hi e)) +
          M.dir (M.next e) * Complex.log (z₀ - q (M.next e) (M.hi (M.next e))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have ht := hqt e he.1
        rw [tipLevel_eq_hi M he.2] at ht
        rw [hM.dir_next he.1, hM.hi_next e he.1 he.2, ht]
        ring
      · rfl
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · have h1 := hM.first e he
      rw [h1.2, hq0 e he, dir, h1.1]
      simp
    · rfl
  rw [hdown, hup]

open Classical in
/-- The derivative of the potential in front of the picture of a Morse string link at a height
that is not an end of the interval of heights of any edge: `(2πi)⁻¹` times the sum, over the
edges `f` that live at the height, of the sign of `f` times the coefficient of `dt` in
`dlog (z₀ - z_f(t))`. -/
theorem hasDerivAt_frontPotential (hM : M.IsMorseLike h p) {q : Fin M.c → ℝ → ℂ}
    (hqa : ∀ f t, M.Alive f t → q f t = M.pos f t) {z₀ : ℂ}
    (hz₀ : ∀ f t, M.Alive f t → z₀.im < (M.pos f t).im) {t : ℝ}
    (ht : ∀ f, t ≠ M.lo f ∧ t ≠ M.hi f) :
    HasDerivAt (M.frontPotential q z₀)
      ((2 * (π : ℂ) * Complex.I)⁻¹ * ∑ f : Fin M.c, if M.Alive f t then
        M.dir f * (-(deriv (M.pos f) t) / (z₀ - M.pos f t)) else 0) t := by
  unfold frontPotential
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun f _ => ?_)
  by_cases ha : M.Alive f t
  · rw [if_pos ha]
    refine HasDerivAt.const_mul _ ?_
    have hmem : Ioo (M.lo f) (M.hi f) ∈ nhds t := isOpen_Ioo.mem_nhds ha
    have hpos : HasDerivAt (M.pos f) (deriv (M.pos f) t) t :=
      (((hM.smooth f).differentiableOn (by simp)).differentiableAt hmem).hasDerivAt
    have hlog : HasDerivAt (fun s => Complex.log (z₀ - M.pos f s))
        (-(deriv (M.pos f) t) / (z₀ - M.pos f t)) t :=
      (hpos.const_sub z₀).clog_real (sub_mem_slitPlane_of_im_lt (hz₀ f t ha))
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with s hs
    have h1 : M.lo f < s := hs.1
    have h2 : s < M.hi f := hs.2
    rw [min_eq_left h2.le, max_eq_right h1.le, hqa f s hs]
  · rw [if_neg ha]
    have hlt := hM.lo_lt_hi f
    rcases lt_or_gt_of_ne (ht f).1 with h1 | h1
    · -- below the interval of the edge
      have hev : (fun s => M.dir f * Complex.log (z₀ - q f (max (M.lo f) (min s (M.hi f)))))
          =ᶠ[nhds t] fun _ => M.dir f * Complex.log (z₀ - q f (M.lo f)) := by
        filter_upwards [isOpen_Iio.mem_nhds h1] with s hs
        have hs' : s < M.lo f := hs
        rw [min_eq_left (by linarith), max_eq_left hs'.le]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hev
    · -- above the interval of the edge
      have h2 : M.hi f < t := by
        rcases lt_or_gt_of_ne (ht f).2 with h2 | h2
        · exact absurd ⟨h1, h2⟩ ha
        · exact h2
      have hev : (fun s => M.dir f * Complex.log (z₀ - q f (max (M.lo f) (min s (M.hi f)))))
          =ᶠ[nhds t] fun _ => M.dir f * Complex.log (z₀ - q f (M.hi f)) := by
        filter_upwards [isOpen_Ioi.mem_nhds h2] with s hs
        have hs' : M.hi f < s := hs
        rw [min_eq_right hs'.le, max_eq_right hlt.le]
      exact (hasDerivAt_const t _).congr_of_eventuallyEq hev

open Classical in
/-- **The potential in front of the picture of a Morse string link.**  Let the positions of the
edges be extended continuously to the closed intervals of heights, by `q`, and let `z₀` be a
point in front of all of them.  Then there is a continuous function `P` of the height which takes
the same value at the bottom and at the top of the box and whose derivative, at every height
that is not an end of the interval of any edge, is `(2πi)⁻¹` times the sum over the edges `f`
that live at the height of the sign of `f` times the coefficient of `dt` in
`dlog (z₀ - z_f(t))`. -/
theorem exists_frontPotential (hM : M.IsMorseLike h p) {q : Fin M.c → ℝ → ℂ}
    (hqc : ∀ f, ContinuousOn (q f) (Icc (M.lo f) (M.hi f)))
    (hqa : ∀ f t, M.Alive f t → q f t = M.pos f t)
    (hqt : ∀ e, M.IsTip e → q (M.next e) (M.tipLevel e) = q e (M.tipLevel e))
    (hq0 : ∀ e, M.IsFirst e → q e h = p (M.strand e))
    (hq1 : ∀ e, ¬ M.IsTip e → q e 0 = p (M.strand e)) {z₀ : ℂ}
    (hz₀ : ∀ f, ∀ t ∈ Icc (M.lo f) (M.hi f), z₀.im < (q f t).im) :
    ∃ P : ℝ → ℂ, Continuous P ∧ P 0 = P h ∧ ∀ t, (∀ f, t ≠ M.lo f ∧ t ≠ M.hi f) →
      HasDerivAt P ((2 * (π : ℂ) * Complex.I)⁻¹ * ∑ f : Fin M.c, if M.Alive f t then
        M.dir f * (-(deriv (M.pos f) t) / (z₀ - M.pos f t)) else 0) t :=
  ⟨M.frontPotential q z₀, continuous_frontPotential (fun f => (hM.lo_lt_hi f).le) hqc hz₀,
    hM.frontPotential_zero_eq hqt hq0 hq1 z₀, fun _ ht =>
      hM.hasDerivAt_frontPotential hqa (fun f s hs => by
        rw [← hqa f s hs]
        exact hz₀ f s ⟨hs.1.le, hs.2.le⟩) ht⟩

end IsMorseLike

end StringPicture

end Milnor

end Kontsevich

end
