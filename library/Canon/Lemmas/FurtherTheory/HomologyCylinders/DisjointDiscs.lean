/-
Two cores at a node of a graph clasper bound disjoint discs.
-/
import Canon.Lemmas.Clasper.NodeWinding

/-!
# Disjoint discs at a node

The three cores at a node of a graph clasper form Borromean rings, so two of them are unlinked.
The core of a slot passes over that of the next slot.  So the first bounds a disc which rises from
it to the height one half and closes there, the second one which falls in the same way, and these
two discs are disjoint.  This file moves the winding function `Clasper.coreWinding` of a core to
such a disc.

## Main definitions and results

* `Clasper.shiftedWinding s`: the winding function for the disc moved up by `s` times the depth; it
  is `1` off `Clasper.discZone s`.
* `Clasper.slotRot_notMem_discZone`: the risen disc of a slot does not meet the fallen disc of the
  next slot.
* `Clasper.stdTube_one_notMem_discZone`, `Clasper.slotRot_one_stdTube_notMem_discZone`,
  `Clasper.slotRot_two_stdTube_notMem_discZone`: the outer parallels of the two cores do not meet
  the discs.
-/

open Set

noncomputable section

namespace Clasper

/-! ### The heights of two discs -/

/-- The height to which the disc of a core rises over a point at the distance `d` inside the circle,
less an eighth of the distance or of one. -/
def discGap (d : ℝ) : ℝ := min (1 / 2) (max 0 d) - min 1 (max 0 d) / 8

/-- The disc rises faster than the bound on its thickness. -/
theorem discGap_nonneg (d : ℝ) : 0 ≤ discGap d := by
  unfold discGap
  rcases le_total d 0 with h | h
  · rw [max_eq_left h]
    norm_num
  rw [max_eq_right h]
  rcases le_total d (1 / 2) with h1 | h1
  · rw [min_eq_right h1, min_eq_right (by linarith)]
    linarith
  · rw [min_eq_left h1]
    linarith [min_le_left 1 d]

/-- At the distance one half from the circle the disc is high above its bound. -/
theorem discGap_ge {d : ℝ} (h : 1 / 2 ≤ d) : 3 / 8 ≤ discGap d := by
  unfold discGap
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ d), min_eq_left h]
  linarith [min_le_left 1 d]

/-- The inequality of `im_sub_le_discGap` in coordinates along the axis of symmetry of the two
circles, whose centres are `(1 / 2, ± c / 2)`. -/
theorem gap_aux {x y c r r' : ℝ} (hc : c ^ 2 = 3) (hc0 : 0 < c)
    (hr0 : 0 ≤ r) (hr0' : 0 ≤ r') (hr1 : r ≤ 41 / 20) (hr1' : r' ≤ 41 / 20)
    (hr : r ^ 2 = (x - 1 / 2) ^ 2 + (y + c / 2) ^ 2)
    (hr' : r' ^ 2 = (x - 1 / 2) ^ 2 + (y - c / 2) ^ 2) :
    3 * c * (x - x ^ 2 + y ^ 2) / 32 + 1 / 50 ≤ discGap (2 - r) + discGap (2 - r') := by
  have hc1 : 1.73 < c := by nlinarith
  have hc2 : c < 1.74 := by nlinarith
  have hr2 : r ^ 2 ≤ (41 / 20) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
  have hr2' : r' ^ 2 ≤ (41 / 20) ^ 2 := pow_le_pow_left₀ hr0' hr1' 2
  have hy : y ^ 2 ≤ 1.5 := by
    rcases le_total 0 y with h | h
    · nlinarith only [sq_nonneg (x - 1 / 2), mul_nonneg hc0.le h, hr, hr2, hc, hc1, h]
    · nlinarith only [sq_nonneg (x - 1 / 2), mul_nonneg hc0.le (neg_nonneg.2 h), hr', hr2', hc,
        hc1, h]
  have hx : x - x ^ 2 + y ^ 2 ≤ 1.75 := by nlinarith only [sq_nonneg (x - 1 / 2), hy]
  have hbig : 3 * c * (x - x ^ 2 + y ^ 2) / 32 + 1 / 50 ≤ 3 / 8 := by
    have h3 := mul_nonneg hc0.le (sub_nonneg.2 hx)
    nlinarith only [h3, hc2]
  rcases le_or_gt r (3 / 2) with h | h
  · linarith [discGap_ge (d := 2 - r) (by linarith), discGap_nonneg (2 - r')]
  rcases le_or_gt r' (3 / 2) with h' | h'
  · linarith [discGap_ge (d := 2 - r') (by linarith), discGap_nonneg (2 - r)]
  have h2 : (3 / 2) ^ 2 < r ^ 2 := pow_lt_pow_left₀ h (by norm_num) two_ne_zero
  have h2' : (3 / 2) ^ 2 < r' ^ 2 := pow_lt_pow_left₀ h' (by norm_num) two_ne_zero
  have hd : r ^ 2 - r' ^ 2 = 2 * (c * y) := by rw [hr, hr']; ring
  have hy1 : y ≤ 0.57 := by
    by_contra hcon
    have h3 := mul_pos (sub_pos.2 hc1) (sub_pos.2 (not_le.1 hcon))
    nlinarith only [h3, hd, h2', hr2, hc1, not_le.1 hcon]
  have hy2 : -0.57 ≤ y := by
    by_contra hcon
    have h3 := mul_pos (sub_pos.2 hc1) (sub_pos.2 (not_le.1 hcon))
    nlinarith only [h3, hd, h2, hr2', hc1, not_le.1 hcon]
  have hy3 : y ^ 2 ≤ 0.325 := by
    have h3 := mul_nonneg (sub_nonneg.2 hy1) (by linarith : 0 ≤ y + 0.57)
    nlinarith only [h3]
  have hsum : r ^ 2 + r' ^ 2 = 2 * (x - 1 / 2) ^ 2 + 2 * y ^ 2 + 3 / 2 := by
    rw [hr, hr']
    linear_combination hc / 2
  have hneg : x - x ^ 2 + y ^ 2 ≤ -0.59 := by linarith only [hsum, h2, h2', hy3,
    (by ring : x - x ^ 2 + y ^ 2 = 1 / 4 - (x - 1 / 2) ^ 2 + y ^ 2)]
  have h4 := mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 hneg)
  have : 3 * c * (x - x ^ 2 + y ^ 2) / 32 + 1 / 50 ≤ 0 := by nlinarith only [h4, hneg, hc1]
  linarith [discGap_nonneg (2 - r), discGap_nonneg (2 - r')]

/-- The graphs of the two spanning surfaces of the cores at a slot and at the next one are less
apart than their discs. -/
theorem im_sub_le_discGap {ζ : ℂ} (h0 : ‖ζ - 1‖ ≤ 41 / 20) (h1 : ‖slotDir 2 * ζ - 1‖ ≤ 41 / 20) :
    ((ζ - 1) ^ 3).im / 32 - ((slotDir 2 * ζ - 1) ^ 3).im / 32 + 1 / 50 ≤
      discGap (2 - ‖ζ - 1‖) + discGap (2 - ‖slotDir 2 * ζ - 1‖) := by
  have hc : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := slotDir_eq_cases 2
  have e0 : ‖ζ - 1‖ ^ 2 = (ζ.re - 1) ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have e1 : ‖slotDir 2 * ζ - 1‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 + ζ.re - Real.sqrt 3 * ζ.im + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs]
    simp
    linear_combination (ζ.im ^ 2 / 4 + ζ.re ^ 2 / 4) * hc
  have e2 : ((ζ - 1) ^ 3).im - ((slotDir 2 * ζ - 1) ^ 3).im = 3 * Real.sqrt 3 *
      ((ζ.re / 2 + Real.sqrt 3 * ζ.im / 2) - (ζ.re / 2 + Real.sqrt 3 * ζ.im / 2) ^ 2 +
        (-(Real.sqrt 3 * ζ.re / 2) + ζ.im / 2) ^ 2) := by
    have h3 : ∀ z : ℂ, (z ^ 3).im = 3 * z.re ^ 2 * z.im - z.im ^ 3 := by
      intro z
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
      ring
    rw [h3, h3, hs]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im]
    linear_combination (3 / 2 * ζ.re * ζ.im + 3 / 8 * ζ.re * ζ.im ^ 2 * Real.sqrt 3 -
      9 / 8 * ζ.re ^ 2 * ζ.im - 3 / 4 * ζ.re ^ 2 * Real.sqrt 3 - 1 / 8 * ζ.re ^ 3 * Real.sqrt 3 -
      3 / 2 * ζ.im + 3 / 4 * ζ.im ^ 2 * Real.sqrt 3 + 3 / 8 * ζ.im ^ 3) * hc
  have key := gap_aux (x := ζ.re / 2 + Real.sqrt 3 * ζ.im / 2)
    (y := -(Real.sqrt 3 * ζ.re / 2) + ζ.im / 2) hc (by positivity) (norm_nonneg _) (norm_nonneg _)
    h0 h1 (by rw [e0]; linear_combination (-(ζ.im ^ 2 / 4) - ζ.re ^ 2 / 4 - 1/4 + ζ.re/2) * hc)
    (by rw [e1]; linear_combination (-(ζ.im ^ 2 / 4) - ζ.re ^ 2 / 4 - 1/4 - ζ.re/2) * hc)
  rw [← e2] at key
  linarith

/-! ### The shifted winding function -/

/-- The level of a point over the disc of a core which has been moved up by `s` times the distance
from the core, or one half. -/
def shiftLevel (s : ℝ) (u : ℂ) : ℂ := ⟨u.re, u.im - s * min (1 / 2) (max 0 (-u.re))⟩

/-- The winding function of the core of the standard solid torus for the disc which has been moved
up by `s`. -/
def shiftedWinding (s : ℝ) (p : ℝ × ℂ) : Circle := wedgeCollapse (shiftLevel s (coreLevel p))

/-- A neighbourhood of the disc which has been moved up by `s`. -/
def discZone (s : ℝ) : Set (ℝ × ℂ) :=
  {p | ‖p.2 - 1‖ ≤ 2 ∧
    |p.1 + ((p.2 - 1) ^ 3).im / 32 - s * min (1 / 2) (max 0 (2 - ‖p.2 - 1‖))| ≤
      min 1 (max 0 (2 - ‖p.2 - 1‖)) / 8}

/-- The disc which is not moved is that of the winding function of the core. -/
@[simp]
theorem shiftedWinding_zero : shiftedWinding 0 = coreWinding := by
  funext p
  simp [shiftedWinding, shiftLevel, coreWinding]

/-- The winding function is `1` away from its disc. -/
theorem shiftedWinding_eq_one {s : ℝ} {p : ℝ × ℂ} (hp : p ∉ discZone s) :
    shiftedWinding s p = 1 := by
  refine wedgeCollapse_eq_one fun h => hp ?_
  have h1 : ‖p.2 - 1‖ - 2 < 0 := h.1
  have h2 : 8 * |p.1 + ((p.2 - 1) ^ 3).im / 32 - s * min (1 / 2) (max 0 (-(‖p.2 - 1‖ - 2)))| <
    min 1 (-(‖p.2 - 1‖ - 2)) := h.2
  rw [neg_sub] at h2
  refine ⟨by linarith, ?_⟩
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 2 - ‖p.2 - 1‖)] at h2 ⊢
  linarith

/-- The winding function is continuous off the core, together with the height of its disc. -/
theorem continuousAt_shiftedWinding {x : ℝ × ℝ × ℂ} (hx : ∀ t : ℝ, x.2 ≠ stdTube (t, 0)) :
    ContinuousAt (fun x : ℝ × ℝ × ℂ => shiftedWinding x.1 x.2) x := by
  have h : Continuous fun x : ℝ × ℝ × ℂ => shiftLevel x.1 (coreLevel x.2) := by
    have e : (fun x : ℝ × ℝ × ℂ => shiftLevel x.1 (coreLevel x.2)) = fun x : ℝ × ℝ × ℂ =>
        coreLevel x.2 - ((x.1 * min (1 / 2) (max 0 (-(coreLevel x.2).re)) : ℝ) : ℂ) *
          Complex.I := by
      funext x
      exact Complex.ext (by simp [shiftLevel]) (by simp [shiftLevel])
    rw [e]
    have := continuous_coreLevel
    fun_prop
  refine ContinuousAt.comp (f := fun x : ℝ × ℝ × ℂ => shiftLevel x.1 (coreLevel x.2))
    (continuousOn_wedgeCollapse.continuousAt (isOpen_ne.mem_nhds fun h0 => ?_)) h.continuousAt
  have hre : (coreLevel x.2).re = 0 := congrArg Complex.re h0
  have him : (coreLevel x.2).im - x.1 * min (1 / 2) (max 0 (-(coreLevel x.2).re)) = 0 :=
    congrArg Complex.im h0
  rw [hre] at him
  obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero
    (Complex.ext hre (by simpa using him) : coreLevel x.2 = 0)
  exact hx t ht

/-- The neighbourhood of the disc is closed. -/
theorem isClosed_discZone (s : ℝ) : IsClosed (discZone s) := by
  have h1 : IsClosed {p : ℝ × ℂ | ‖p.2 - 1‖ ≤ 2} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {p : ℝ × ℂ |
      |p.1 + ((p.2 - 1) ^ 3).im / 32 - s * min (1 / 2) (max 0 (2 - ‖p.2 - 1‖))| ≤
        min 1 (max 0 (2 - ‖p.2 - 1‖)) / 8} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

/-- The discs lie at heights less than one. -/
theorem abs_le_of_mem_discZone {s : ℝ} (hs : |s| ≤ 1) {p : ℝ × ℂ} (hp : p ∈ discZone s) :
    |p.1| ≤ 7 / 8 := by
  obtain ⟨h1, h2⟩ := hp
  have h3 : |((p.2 - 1) ^ 3).im| ≤ 2 ^ 3 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 3
  have h4 : |s * min (1 / 2) (max 0 (2 - ‖p.2 - 1‖))| ≤ 1 / 2 := by
    have h5 : 0 ≤ min (1 / 2) (max 0 (2 - ‖p.2 - 1‖)) := le_min (by norm_num) (le_max_left _ _)
    rw [abs_mul, abs_of_nonneg h5]
    exact (mul_le_of_le_one_left h5 hs).trans (min_le_left _ _)
  have h6 := min_le_left 1 (max 0 (2 - ‖p.2 - 1‖))
  rw [abs_le] at h2 h3 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- A compact set which contains the discs. -/
def discHull : Set (ℝ × ℂ) := Icc (-(7 / 8)) (7 / 8) ×ˢ Metric.closedBall 1 2

/-- The set is compact. -/
theorem isCompact_discHull : IsCompact discHull := isCompact_Icc.prod (isCompact_closedBall 1 2)

/-- The discs lie in the box of the winding function. -/
theorem discHull_subset_windingBox : discHull ⊆ windingBox := fun _ hp =>
  ⟨(abs_le.2 hp.1).trans_lt (by norm_num), (mem_closedBall_iff_norm.1 hp.2).trans_lt (by norm_num)⟩

/-- The neighbourhoods of the discs lie in one compact set. -/
theorem discZone_subset_discHull {s : ℝ} (hs : |s| ≤ 1) : discZone s ⊆ discHull := fun _ hp =>
  ⟨abs_le.1 (abs_le_of_mem_discZone hs hp), mem_closedBall_iff_norm.2 hp.1⟩

/-- The neighbourhood of the disc is compact. -/
theorem isCompact_discZone {s : ℝ} (hs : |s| ≤ 1) : IsCompact (discZone s) :=
  isCompact_discHull.of_isClosed_subset (isClosed_discZone s) (discZone_subset_discHull hs)

/-! ### The two discs are disjoint -/

/-- The risen disc lies above the spanning surface of its core. -/
theorem le_of_mem_discZone_one {p : ℝ × ℂ} (hp : p ∈ discZone 1) :
    discGap (2 - ‖p.2 - 1‖) ≤ p.1 + ((p.2 - 1) ^ 3).im / 32 := by
  have h := (abs_le.1 hp.2).1
  unfold discGap
  linarith

/-- The fallen disc lies below the spanning surface of its core. -/
theorem le_of_mem_discZone_neg_one {p : ℝ × ℂ} (hp : p ∈ discZone (-1)) :
    p.1 + ((p.2 - 1) ^ 3).im / 32 ≤ -discGap (2 - ‖p.2 - 1‖) := by
  have h := (abs_le.1 hp.2).2
  unfold discGap
  linarith

/-- The height of the outer parallel of a core over its spanning surface. -/
theorem abs_height_stdTube_one_lt (t : ℝ) :
    |(stdTube (t, 1)).1 + (((stdTube (t, 1)).2 - 1) ^ 3).im / 32| < 1 / 50 := by
  have e : (((stdTube (t, 1)).2 - 1) ^ 3).im = (41 / 20) ^ 3 * Real.sin (3 * t) := by
    have h : ((stdTube (t, 1)).2 - 1) ^ 3 =
        (((41 / 20) ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
      rw [stdTube_snd_sub_one, mul_pow, ← Complex.exp_nat_mul]
      norm_num [mul_assoc]
    rw [h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [e, (stdTube_coords t 1).1, abs_lt]
  have h1 := Real.sin_le_one (3 * t)
  have h2 := Real.neg_one_le_sin (3 * t)
  constructor <;> norm_num <;> linarith

/-- The risen disc of a slot does not meet the fallen disc of the next slot. -/
theorem slotRot_notMem_discZone {p : ℝ × ℂ} (hp : p ∈ discZone 1) :
    slotRot 2 p ∉ discZone (-1) := fun h => by
  have h1 := le_of_mem_discZone_one hp
  have h2 := le_of_mem_discZone_neg_one h
  have h3 := im_sub_le_discGap (ζ := p.2) (hp.1.trans (by norm_num)) (h.1.trans (by norm_num))
  have e1 : (slotRot 2 p).1 = p.1 := rfl
  have e2 : (slotRot 2 p).2 = slotDir 2 * p.2 := rfl
  rw [e1, e2] at h2
  linarith

/-- The outer parallel of a core lies over the circle of radius `41 / 20`. -/
theorem norm_stdTube_one (t : ℝ) : ‖(stdTube (t, 1)).2 - 1‖ = 41 / 20 := by
  rw [norm_stdTube_snd_sub_one t (by norm_num)]
  norm_num

/-- The disc of a core does not rise over its outer parallel. -/
theorem discGap_stdTube_one (t : ℝ) : discGap (2 - ‖(stdTube (t, 1)).2 - 1‖) = 0 := by
  rw [norm_stdTube_one, discGap, max_eq_left (by norm_num)]
  norm_num

/-- The outer parallel of a core does not meet the disc of the core. -/
theorem stdTube_one_notMem_discZone (s t : ℝ) : stdTube (t, 1) ∉ discZone s := fun h => by
  have h1 := h.1
  rw [norm_stdTube_one] at h1
  norm_num at h1

/-- The outer parallel of the core of the next slot does not meet the risen disc of a slot. -/
theorem slotRot_one_stdTube_notMem_discZone (t : ℝ) :
    slotRot 1 (stdTube (t, 1)) ∉ discZone 1 := fun h => by
  have h1 := le_of_mem_discZone_one h
  have e : slotRot 2 (slotRot 1 (stdTube (t, 1))) = stdTube (t, 1) := by
    rw [slotRot_slotRot]
    exact slotRot_zero_apply _
  have e2 : slotDir 2 * (slotRot 1 (stdTube (t, 1))).2 = (stdTube (t, 1)).2 := congrArg Prod.snd e
  have h3 := im_sub_le_discGap (ζ := (slotRot 1 (stdTube (t, 1))).2) (h.1.trans (by norm_num))
    (by rw [e2, norm_stdTube_one])
  have h4 := (abs_lt.1 (abs_height_stdTube_one_lt t)).2
  have e1 : (slotRot 1 (stdTube (t, 1))).1 = (stdTube (t, 1)).1 := rfl
  rw [e2, discGap_stdTube_one] at h3
  rw [e1] at h1
  linarith

/-- The outer parallel of the core of a slot does not meet the fallen disc of the next slot. -/
theorem slotRot_two_stdTube_notMem_discZone (t : ℝ) :
    slotRot 2 (stdTube (t, 1)) ∉ discZone (-1) := fun h => by
  have h1 := le_of_mem_discZone_neg_one h
  have h3 := im_sub_le_discGap (ζ := (stdTube (t, 1)).2) (norm_stdTube_one t).le
    (h.1.trans (by norm_num))
  have h4 := (abs_lt.1 (abs_height_stdTube_one_lt t)).1
  have e1 : (slotRot 2 (stdTube (t, 1))).1 = (stdTube (t, 1)).1 := rfl
  have e2 : (slotRot 2 (stdTube (t, 1))).2 = slotDir 2 * (stdTube (t, 1)).2 := rfl
  rw [discGap_stdTube_one] at h3
  rw [e1, e2] at h1
  linarith

end Clasper
