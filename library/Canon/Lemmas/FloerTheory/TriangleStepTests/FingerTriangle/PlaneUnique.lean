/-
The image of a holomorphic triangle in the plane over the finger move.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Holomorphic triangles on the meridian, the longitude and the finger

Let a holomorphic map of the disc to the plane send the right half of the circle to the line
`y = π`, the lower left quarter to `x = π` and the upper left quarter to the curve
`x = π + cos y`, with `-1` going to a height `π / 2 + 2 π k`.  Then the image lies in the triangle
`π / 2 ≤ y ≤ π`, `π + cos y ≤ x ≤ π`.  Indeed the highest and the lowest `x` of the image at a
given height are taken on the circle, so the open image lies in one lens, and around a point of
this lens above the line `y = π` the boundary does not wind.

## Main results

* `FloerTheory.FingerTriangle.hasWinding_zero_of_arcs`: no winding for boundary values that avoid
  the upper half plane, the left half plane and the positive ray on the three arcs.
* `FloerTheory.FingerTriangle.mem_curvedTriangle_of_holomorphic`: the image lies in the triangle.
-/

open Set Metric Complex HeegaardFloer.ModelDisk
open scoped Real Topology

noncomputable section

namespace FloerTheory.FingerTriangle

/-- A function on the circle does not wind if it is in the lower half plane on the right half and
at `-1`, in the right half plane on the lower left quarter and off the positive real axis on the
upper left quarter. -/
theorem hasWinding_zero_of_arcs {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1))
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (h z).im < 0)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → 0 < (h z).re)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (h z).im = 0 → (h z).re < 0)
    (hm : (h (-1)).im < 0) : HasWinding h 0 := by
  set w : ℝ → ℂ := fun t => h (Complex.exp (t * I)) with hw
  have hn : ∀ t : ℝ, ‖Complex.exp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hwc : Continuous w := hc.comp_continuous (by fun_prop) fun t => by simp [hn t]
  have hre : ∀ t : ℝ, (Complex.exp (t * I)).re = Real.cos t := exp_ofReal_mul_I_re
  have him : ∀ t : ℝ, (Complex.exp (t * I)).im = Real.sin t := exp_ofReal_mul_I_im
  have h₁ : ∀ t ∈ Icc (-(π / 2)) (π / 2), (w t).im < 0 := fun t ht =>
    hr _ (hn t) (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc ht)
  have hcos : ∀ t ∈ Icc (π / 2) (3 * π / 2), Real.cos t ≤ 0 := fun t ht =>
    Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have h₂ : ∀ t ∈ Icc (π / 2) π, -w t ∈ slitPlane := fun t ht => by
    rw [Complex.mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero]
    refine (em ((w t).im = 0)).imp (hu _ (hn t) ?_ ?_) id
    · rw [hre]
      exact hcos t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    · rw [him]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  have h₃ : ∀ t ∈ Icc π (3 * π / 2), w t ∈ slitPlane := fun t ht => by
    refine Or.inl (hl _ (hn t) ?_ ?_)
    · rw [hre]
      exact hcos t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    · rw [him, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])
  -- the argument below the axis agrees with that of the negative, turned back
  have hturn : ∀ z : ℂ, z.im < 0 → (-z).arg - π = z.arg := fun z hz => by
    rw [arg_neg_eq_arg_add_pi_of_im_neg hz, add_sub_cancel_right]
  have hpi : (w π).im < 0 := by
    simpa [hw, Complex.exp_pi_mul_I] using hm
  set ϑ : ℝ → ℝ := fun t => if t ≤ π then (-w t).arg - π else (w t).arg with hϑ
  have hϑ₃ : ∀ t ∈ Icc π (3 * π / 2), ϑ t = (w t).arg := fun t ht => by
    simp only [hϑ]
    split_ifs with h
    · rw [le_antisymm h ht.1]
      exact hturn _ hpi
    · rfl
  have hϑ₂ : ∀ t ∈ Icc (π / 2) π, ϑ t = (-w t).arg - π := fun t ht => if_pos ht.2
  refine ⟨fun t => (w t).arg, ϑ, fun t ht => ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact ((continuousAt_arg (Or.inr (h₁ t ht).ne)).comp hwc.continuousAt).continuousWithinAt
  · rw [← Icc_union_Icc_eq_Icc (b := π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr (fun t ht => ?_) hϑ₂)
      (ContinuousOn.congr (fun t ht => ?_) hϑ₃) isClosed_Icc isClosed_Icc
    · exact ((((continuousAt_arg (h₂ t ht)).comp (f := fun t => -w t)
        hwc.neg.continuousAt).sub
        continuousAt_const)).continuousWithinAt
    · exact ((continuousAt_arg (h₃ t ht)).comp hwc.continuousAt).continuousWithinAt
  · refine exp_arg_mul_I fun h0 => ?_
    simpa [h0] using h₁ t ht
  · rcases le_or_gt t π with h | h
    · rw [hϑ₂ t ⟨ht.1, h⟩, ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
        exp_arg_mul_I (slitPlane_ne_zero (h₂ t ⟨ht.1, h⟩)), norm_neg, neg_div, neg_div_neg_eq,
        div_one]
    · rw [hϑ₃ t ⟨h.le, ht.2⟩]
      exact exp_arg_mul_I (slitPlane_ne_zero (h₃ t ⟨h.le, ht.2⟩))
  · rw [hϑ₃ _ (right_mem_Icc.2 (by linarith [Real.pi_pos])),
      hϑ₂ _ (left_mem_Icc.2 (by linarith [Real.pi_pos])),
      hturn _ (h₁ _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two))]
    have : w (3 * π / 2) = w (-(π / 2)) := by
      simp only [hw]
      rw [HeegaardFloer.ModelDisk.exp_three_pi_div_two_mul_I,
        HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I]
    rw [this]
    push_cast
    ring

variable {G : ℂ → ℂ}

/-- The open image holds no point beside the lenses: the farthest point of the image at its
height would lie off the three curves. -/
theorem not_beside_lens (hc : ContinuousOn G (closedBall 0 1)) (hU : IsOpen (G '' ball 0 1))
    (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (G z).im = π)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (G z).re = π)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (G z).re = π + Real.cos (G z).im)
    (s : ℝ) {q : ℂ} (hq : q ∈ G '' ball 0 1) :
    ¬(0 < s * (q.re - π) ∧ 0 < s * (q.re - π - Real.cos q.im)) := by
  intro hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  set V : Set ℂ := {p | 0 < s * (p.re - π) ∧ 0 < s * (p.re - π - Real.cos p.im)}
  have hx : Continuous fun p : ℂ => s * (p.re - π) := by fun_prop
  have hy : Continuous fun p : ℂ => s * (p.re - π - Real.cos p.im) := by fun_prop
  have hV : IsOpen (G '' ball 0 1 ∩ V) :=
    hU.inter ((isOpen_lt continuous_const hx).inter (isOpen_lt continuous_const hy))
  -- some such point has another height than the line
  have hdense : Dense {p : ℂ | p.im = π}ᶜ := by
    refine interior_eq_empty_iff_dense_compl.1 ?_
    rw [show {p : ℂ | p.im = π} = Complex.im ⁻¹' {π} from rfl, Complex.interior_preimage_im,
      interior_singleton, preimage_empty]
  obtain ⟨p, ⟨hpU, hpV⟩, hpπ⟩ := hdense.inter_open_nonempty _ hV ⟨q, hq, hs⟩
  -- the farthest point at that height
  have hK : IsCompact (G '' closedBall 0 1 ∩ {r : ℂ | r.im = p.im}) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).inter_right
      (isClosed_eq continuous_im continuous_const)
  obtain ⟨r, ⟨⟨w, hw, rfl⟩, hwim⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨p, image_mono ball_subset_closedBall hpU, rfl⟩ (f := fun r : ℂ => s * r.re) (by fun_prop)
  replace hwim : (G w).im = p.im := hwim
  have hfar : s * p.re ≤ s * (G w).re := hmax ⟨image_mono ball_subset_closedBall hpU, rfl⟩
  have hwV : G w ∈ V := ⟨by linarith [hpV.1], by rw [hwim]; linarith [hpV.2]⟩
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (G w) ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩
    set δ : ℝ := s / |s| * (ε / 2) with hδ
    have hmem : G w + δ ∈ G '' ball 0 1 := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs, hδ, abs_mul,
        abs_div, abs_abs, div_self (abs_ne_zero.2 hs0), one_mul, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hle : s * (G w + δ).re ≤ s * (G w).re :=
      hmax ⟨image_mono ball_subset_closedBall hmem, by simpa using hwim⟩
    have hpos : 0 < s * δ := by
      rw [hδ, ← mul_assoc, ← mul_div_assoc s s, ← abs_mul_abs_self s, mul_self_div_self]
      positivity
    simp only [add_re, ofReal_re, mul_add] at hle
    linarith
  · rcases le_total 0 w.re with h | h
    · exact hpπ (hwim.symm.trans (ha w heq h))
    rcases le_total w.im 0 with h' | h'
    · simpa [hb w heq h h'] using hwV.1
    · simpa [hg w heq h h'] using hwV.2

/-- **The image lies in the triangle** between the meridian, the longitude and the finger. -/
theorem mem_curvedTriangle_of_holomorphic (hc : ContinuousOn G (closedBall 0 1))
    (hd : DifferentiableOn ℂ G (ball 0 1)) (k : ℤ) (hy : G (-1) = ⟨π, π / 2 + k * (2 * π)⟩)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (G z).im = π)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (G z).re = π)
    (hg : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (G z).re = π + Real.cos (G z).im)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    π / 2 ≤ (G z).im ∧ (G z).im ≤ π ∧ π + Real.cos (G z).im ≤ (G z).re ∧ (G z).re ≤ π := by
  have hI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hbot : (G (-I)).im = π := ha _ (by simp) (by simp)
  have hleft : (G (-1)).im = π / 2 + k * (2 * π) := by rw [hy]
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hext : ∀ {T : Set ℂ}, IsClosed T → (∀ y ∈ ball (0 : ℂ) 1, G y ∈ T) →
      ∀ y ∈ closedBall (0 : ℂ) 1, G y ∈ T := fun {T} hT h y hy =>
    closure_minimal (image_subset_iff.2 h) hT
      (((hc y hy).mono ball_subset_closedBall).mem_closure_image (hcl ▸ hy))
  have hU : IsOpen (G '' ball 0 1) := by
    rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hcst⟩ | ho
    · have he := EqOn.of_subset_closure (g := fun _ => c) hcst hc continuousOn_const
        ball_subset_closedBall (by rw [hcl])
      have h4 : π * (4 * k - 1) = 0 := by
        have := congrArg Complex.im ((he h1).trans (he hI).symm)
        linarith [this.symm.trans hleft]
      have h5 : (4 * k - 1 : ℝ) = 0 := (mul_eq_zero.1 h4).resolve_left Real.pi_ne_zero
      have h6 : 4 * k - 1 = 0 := by exact_mod_cast h5
      omega
    · exact ho _ Subset.rfl isOpen_ball
  -- inside the disc the values are strictly inside lenses
  have hlens : ∀ y ∈ ball (0 : ℂ) 1,
      ((G y).re - π) * ((G y).re - π - Real.cos (G y).im) < 0 := fun y hy => by
    by_contra hcon
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ (mem_image_of_mem G hy)
    have hmem : ∀ s : ℝ, |s| = ε / 2 → G y + s ∈ G '' ball 0 1 := fun s hs => hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs, hs]
      exact half_lt_self hε)
    rcases mul_nonneg_iff.1 (not_lt.1 hcon) with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine not_beside_lens hc hU ha hb hg 1 (hmem (ε / 2) (abs_of_pos (half_pos hε))) ?_
      simp only [one_mul, add_re, add_im, ofReal_re, ofReal_im, add_zero]
      constructor <;> linarith
    · refine not_beside_lens hc hU ha hb hg (-1)
        (hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)])) ?_
      simp only [neg_mul, one_mul, neg_pos, add_re, add_im, ofReal_re, ofReal_im, add_zero]
      constructor <;> linarith
  -- so all lie in the lens through `y = π`
  have hband : ∀ y ∈ ball (0 : ℂ) 1, (G y).im ∈ Ioo (π / 2) (3 * π / 2) := by
    set S : Set ℝ := (fun y => (G y).im) '' ball 0 1 with hS
    have hc' : ContinuousOn (fun y => (G y).im) (closedBall 0 1) :=
      Complex.continuous_im.comp_continuousOn hc
    have hpre : IsPreconnected S := (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (hc'.mono ball_subset_closedBall)
    have hne : ∀ c : ℝ, Real.cos c = 0 → c ∉ S := by
      rintro c hcz ⟨y, hy, rfl⟩
      have := hlens y hy
      rw [hcz, sub_zero] at this
      exact this.not_ge (mul_self_nonneg _)
    have hπ : π ∈ closure S := hbot ▸
      ((hc' _ hI).mono ball_subset_closedBall).mem_closure_image (hcl ▸ hI)
    obtain ⟨c, hc₀, hcS⟩ := mem_closure_iff.1 hπ (Ioo (π / 2) (3 * π / 2)) isOpen_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    intro y hy
    have hyS : (G y).im ∈ S := mem_image_of_mem _ hy
    have h32 : Real.cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    constructor <;> by_contra h <;> rw [not_lt] at h
    · exact hne _ Real.cos_pi_div_two (hpre.Icc_subset hyS hcS ⟨h, hc₀.1.le⟩)
    · exact hne _ h32 (hpre.Icc_subset hcS hyS ⟨hc₀.2.le, h⟩)
  have hside : ∀ y ∈ ball (0 : ℂ) 1,
      π + Real.cos (G y).im < (G y).re ∧ (G y).re < π := fun y hy => by
    have hcos : Real.cos (G y).im ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (hband y hy).1.le (by linarith [(hband y hy).2])
    rcases mul_neg_iff.1 (hlens y hy) with h | h <;> constructor <;> linarith [h.1, h.2]
  have hk : k = 0 := by
    have hmem : (G (-1)).im ∈ Icc (π / 2) (3 * π / 2) :=
      hext (isClosed_Icc.preimage continuous_im) (fun y hy => Ioo_subset_Icc_self (hband y hy))
        _ h1
    rw [hleft] at hmem
    obtain ⟨h₁, h₂⟩ := hmem
    have h0 : (0 : ℝ) ≤ k := nonneg_of_mul_nonneg_left (by linarith) Real.two_pi_pos
    have h3 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    norm_cast at h0 h3
    omega
  -- and around a point above the line the boundary does not wind
  have hupper : ∀ y ∈ ball (0 : ℂ) 1, (G y).im ≤ π := fun y hy => by
    by_contra h
    rw [not_le] at h
    refine (hasWinding_zero_of_arcs (h := fun w => G w - G y)
      ((hc.sub continuousOn_const).mono sphere_subset_closedBall) (fun w hn hw => ?_)
      (fun w hn hw hw' => ?_) (fun w hn hw hw' hw0 => ?_) ?_).forall_ne_zero_of_zero
      (hc.sub continuousOn_const) (hd.sub_const (G y)) y (ball_subset_closedBall hy) (sub_self _)
    · simp [ha w hn hw, h]
    · simp [hb w hn hw hw', (hside y hy).2]
    · rw [sub_im, sub_eq_zero] at hw0
      rw [sub_re, hg w hn hw hw', hw0]
      linarith [(hside y hy).1]
    · rw [sub_im, hleft, hk]
      simp only [Int.cast_zero, zero_mul, add_zero, sub_neg]
      linarith [Real.pi_pos]
  refine hext (T := {p | π / 2 ≤ p.im ∧ p.im ≤ π ∧ π + Real.cos p.im ≤ p.re ∧ p.re ≤ π}) ?_
    (fun y hy => ⟨(hband y hy).1.le, hupper y hy, (hside y hy).1.le, (hside y hy).2.le⟩) z hz
  exact (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_im continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_re).inter
        (isClosed_le continuous_re continuous_const)))

end FloerTheory.FingerTriangle

end
