/-
Maps to the circle on the complement of a surface in a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Maps to the circle which end at a surface

Let a surface in the three-manifold `Y` have a collar.  On the cylinder `ℝ × Y` without the surface
at the time zero there is a map to the circle which is dual to the surface at early times, and
constant at late times.  Around the surface it goes once round the circle.

## Main definition

* `FurtherProofs.InstantonKnot.Join.sideCircle`: the map.

## Main results

* `FurtherProofs.InstantonKnot.Join.contMDiffAt_sideCircle`: it is smooth.
* `FurtherProofs.InstantonKnot.Join.isDual_sideCircle`: it is dual to the surface at early times.
-/

open scoped Manifold ContDiff
open Set Filter Function Real Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- A map from the line to the circle which goes once round between the points `-1` and `1`. -/
def lineCircle (x : ℝ) : ℂ :=
  Complex.exp ((π * (smoothTransition x - smoothTransition (-x)) : ℝ) * Complex.I)

theorem contDiff_lineCircle : ContDiff ℝ ∞ lineCircle :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (smoothTransition.contDiff.sub
    (smoothTransition.contDiff.comp contDiff_neg)))).mul contDiff_const).cexp

theorem norm_lineCircle (x : ℝ) : ‖lineCircle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem lineCircle_neg (x : ℝ) : lineCircle (-x) = (starRingEnd ℂ) (lineCircle x) := by
  rw [lineCircle, lineCircle, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_neg]
  refine congrArg Complex.exp ?_
  push_cast
  ring

theorem lineCircle_of_one_le {x : ℝ} (h : 1 ≤ |x|) : lineCircle x = -1 := by
  have h1 {x : ℝ} (h : 1 ≤ x) : lineCircle x = -1 := by
    rw [lineCircle, smoothTransition.one_of_one_le h, smoothTransition.zero_of_nonpos (by linarith),
      sub_zero, mul_one, Complex.exp_pi_mul_I]
  rcases le_abs'.1 h with h | h
  · rw [← neg_neg x, lineCircle_neg, h1 (by linarith), map_neg, map_one]
  · exact h1 h

theorem im_lineCircle_pos {x : ℝ} (h : 0 < x) (h' : x < 1) : 0 < (lineCircle x).im := by
  rw [lineCircle, Complex.exp_ofReal_mul_I_im, smoothTransition.zero_of_nonpos (x := -x)
    (by linarith), sub_zero]
  exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (smoothTransition.pos_of_pos h))
    (mul_lt_of_lt_one_right pi_pos (smoothTransition.lt_one_of_lt_one h'))

theorem im_lineCircle_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ (lineCircle x).im := by
  rcases h.eq_or_lt with rfl | h
  · simp [lineCircle]
  rcases lt_or_ge x 1 with h' | h'
  · exact (im_lineCircle_pos h h').le
  · simp [lineCircle_of_one_le (h'.trans (le_abs_self x))]

theorem im_lineCircle_neg {x : ℝ} (h : x < 0) (h' : -1 < x) : (lineCircle x).im < 0 := by
  have h1 := im_lineCircle_pos (neg_pos.2 h) (by linarith)
  rwa [lineCircle_neg, Complex.conj_im, neg_pos] at h1

theorem lineCircle_eq_one_iff {x : ℝ} : lineCircle x = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, lineCircle]⟩
  by_contra h0
  rcases lt_or_ge |x| 1 with h1 | h1
  · rcases lt_or_gt_of_ne h0 with h2 | h2
    · have h3 := im_lineCircle_neg h2 (abs_lt.1 h1).1
      simp [h] at h3
    · have h3 := im_lineCircle_pos h2 (abs_lt.1 h1).2
      simp [h] at h3
  · rw [lineCircle_of_one_le h1] at h
    norm_num at h

/-! ### The punctured plane -/

/-- A map from the plane to the circle, which goes round once on the lower half of small circles
about the origin, and is constant on the upper half plane.  Far below it is that of the line. -/
def lowerCircle (b : ℝ) (z : ℂ) : ℂ :=
  if z.im < 0 then lineCircle (z.re / (-z.im + (1 + z.im) * smoothTransition (-z.im - b))) else -1

variable {b : ℝ}

theorem lowerCircle_of_nonneg {z : ℂ} (h : 0 ≤ z.im) : lowerCircle b z = -1 := if_neg h.not_gt

theorem norm_lowerCircle (b : ℝ) (z : ℂ) : ‖lowerCircle b z‖ = 1 := by
  rw [lowerCircle]
  split_ifs
  · exact norm_lineCircle _
  · simp

theorem lowerCircle_of_neg {z : ℂ} (h : z.im < 0) (h' : -b ≤ z.im) :
    lowerCircle b z = lineCircle (z.re / -z.im) := by
  rw [lowerCircle, if_pos h, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem lowerCircle_of_im_le (hb : 0 ≤ b) {z : ℂ} (h : z.im ≤ -(b + 1)) :
    lowerCircle b z = lineCircle z.re := by
  rw [lowerCircle, if_pos (by linarith), smoothTransition.one_of_one_le (by linarith), mul_one,
    neg_add_cancel_comm_assoc, div_one]

private theorem width_pos {t : ℝ} (h : 0 < t) : 0 < t + (1 - t) * smoothTransition (t - b) := by
  have h1 := smoothTransition.nonneg (t - b)
  have h2 := smoothTransition.le_one (t - b)
  rcases h2.eq_or_lt with h2 | h2
  · rw [h2]
    linarith
  · nlinarith

private theorem width_le (hb : 0 ≤ b) (t : ℝ) :
    t + (1 - t) * smoothTransition (t - b) ≤ b + 1 := by
  have h1 := smoothTransition.nonneg (t - b)
  have h2 := smoothTransition.le_one (t - b)
  rcases le_total (t - b) 1 with h3 | h3
  · rcases le_total t b with h4 | h4
    · rw [smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    · nlinarith
  · rw [smoothTransition.one_of_one_le h3]
    linarith

theorem lowerCircle_of_le_re (hb : 0 ≤ b) {z : ℂ} (h : b + 1 ≤ |z.re|) : lowerCircle b z = -1 := by
  rcases lt_or_ge z.im 0 with h0 | h0
  · have h1 := width_pos (b := b) (neg_pos.2 h0)
    have h2 := width_le hb (-z.im)
    rw [sub_neg_eq_add] at h1 h2
    rw [lowerCircle, if_pos h0]
    refine lineCircle_of_one_le ?_
    rw [abs_div, abs_of_pos h1, one_le_div h1]
    exact h2.trans h
  · exact lowerCircle_of_nonneg h0

/-- The map depends on the direction alone near the origin. -/
theorem lowerCircle_real_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (h : -b ≤ z.im) (h' : -b ≤ r * z.im) :
    lowerCircle b (r * z) = lowerCircle b z := by
  have h1 : (r * z : ℂ).im = r * z.im := Complex.im_ofReal_mul r z
  have h2 : (r * z : ℂ).re = r * z.re := Complex.re_ofReal_mul r z
  rcases lt_or_ge z.im 0 with h0 | h0
  · rw [lowerCircle_of_neg h0 h, lowerCircle_of_neg (by rw [h1]; exact mul_neg_of_pos_of_neg hr h0)
      (h1 ▸ h'), h1, h2, ← mul_neg, mul_div_mul_left _ _ hr.ne']
  · rw [lowerCircle_of_nonneg h0, lowerCircle_of_nonneg (h1 ▸ mul_nonneg hr.le h0)]

theorem contDiffAt_lowerCircle (hb : 0 < b) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (lowerCircle b) z := by
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  rcases lt_trichotomy z.im 0 with h | h | h
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun z : ℂ => lineCircle
      (z.re / (-z.im + (1 + z.im) * smoothTransition (-z.im - b)))) ?_ ?_
    · refine contDiff_lineCircle.contDiffAt.comp z (hre.contDiffAt.div ?_ ?_)
      · exact (him.neg.add ((contDiff_const.add him).mul
          (smoothTransition.contDiff.comp (him.neg.sub contDiff_const)))).contDiffAt
      · have h1 := width_pos (b := b) (neg_pos.2 h)
        rw [sub_neg_eq_add] at h1
        exact h1.ne'
    · filter_upwards [him.continuous.continuousAt.eventually_lt continuousAt_const h] with w hw
      exact if_pos hw
  · have h0 : 0 < |z.re| := abs_pos.2 fun h1 => hz (Complex.ext h1 h)
    refine contDiffAt_const (c := (-1 : ℂ)) |>.congr_of_eventuallyEq ?_
    have h1 : |z.im| < min b |z.re| := by
      rw [h, abs_zero]
      exact lt_min hb h0
    filter_upwards [him.continuous.abs.continuousAt.eventually_lt
      (continuousAt_const.min hre.continuous.abs.continuousAt) h1] with w hw
    obtain ⟨h2, h3⟩ := lt_min_iff.1 (show |w.im| < min b |w.re| from hw)
    rcases lt_or_ge w.im 0 with h4 | h4
    · rw [lowerCircle_of_neg h4 (neg_le.2 ((neg_le_abs _).trans h2.le))]
      refine lineCircle_of_one_le ?_
      rw [abs_div, abs_neg, one_le_div (abs_pos.2 h4.ne)]
      exact h3.le
    · exact lowerCircle_of_nonneg h4
  · refine contDiffAt_const (c := (-1 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt him.continuous.continuousAt h] with w hw
    exact lowerCircle_of_nonneg (show 0 < w.im from hw).le

/-- On the unit circle the map is homotopic to the identity. -/
theorem lowerCircle_ne (hb : 1 ≤ b) {z : ℂ} (hz : ‖z‖ = 1) :
    lowerCircle b z ≠ -(Complex.I * z) := by
  intro h
  rcases lt_or_ge z.im 0 with h0 | h0
  · have h1 := (abs_le.1 ((Complex.abs_im_le_norm z).trans_eq hz)).1
    rw [lowerCircle_of_neg h0 (by linarith)] at h
    have h2 : (lineCircle (z.re / -z.im)).im = -z.re := by simp [h]
    have h3 : z.re = 0 := by
      rcases lt_trichotomy z.re 0 with h3 | h3 | h3
      · have h4 := im_lineCircle_nonneg (x := -(z.re / -z.im))
          (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg h3.le (by linarith)))
        rw [lineCircle_neg, Complex.conj_im, h2] at h4
        linarith
      · exact h3
      · have h4 := im_lineCircle_nonneg (div_nonneg h3.le (neg_nonneg.2 h0.le))
        linarith
    rw [h3, zero_div, lineCircle_eq_one_iff.2 rfl] at h
    have h4 := congrArg Complex.re h
    simp at h4
    linarith
  · rw [lowerCircle_of_nonneg h0, neg_inj] at h
    have h4 := congrArg Complex.re h
    simp at h4
    linarith

/-! ### The cylinder -/

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {u : S × ℝ → Y}

/-- The map to the circle on the cylinder over `Y`, for the collar `u`. -/
def sideCircle (u : S × ℝ → Y) (b : ℝ) (x : ℝ × Y) : ℂ :=
  extend u (fun p => lowerCircle b ⟨p.2, x.1⟩) (fun _ => -1) x.2

section

variable (hu : IsOpenEmbedding u)
include hu

theorem sideCircle_apply (b t : ℝ) (p : S × ℝ) :
    sideCircle u b (t, u p) = lowerCircle b ⟨p.2, t⟩ := hu.injective.extend_apply _ _ p

omit [TopologicalSpace S] [TopologicalSpace Y] hu in
theorem sideCircle_of_notMem (b : ℝ) {x : ℝ × Y} (h : x.2 ∉ range u) : sideCircle u b x = -1 :=
  extend_apply' _ _ _ h

theorem norm_sideCircle (b : ℝ) (x : ℝ × Y) : ‖sideCircle u b x‖ = 1 := by
  by_cases h : x.2 ∈ range u
  · obtain ⟨p, hp⟩ := h
    rw [show x = (x.1, u p) from Prod.ext rfl hp.symm, sideCircle_apply hu]
    exact norm_lowerCircle _ _
  · rw [sideCircle_of_notMem b h, norm_neg, norm_one]

theorem sideCircle_of_nonneg (b : ℝ) {x : ℝ × Y} (h : 0 ≤ x.1) : sideCircle u b x = -1 := by
  by_cases hx : x.2 ∈ range u
  · obtain ⟨p, hp⟩ := hx
    rw [show x = (x.1, u p) from Prod.ext rfl hp.symm, sideCircle_apply hu]
    exact lowerCircle_of_nonneg h
  · exact sideCircle_of_notMem b hx

/-- The map does not depend on the time at early times. -/
theorem sideCircle_congr {b : ℝ} (hb : 0 ≤ b) {t t' : ℝ} (h : t ≤ -(b + 1)) (h' : t' ≤ -(b + 1))
    (y : Y) : sideCircle u b (t, y) = sideCircle u b (t', y) := by
  by_cases hy : y ∈ range u
  · obtain ⟨p, rfl⟩ := hy
    rw [sideCircle_apply hu, sideCircle_apply hu, lowerCircle_of_im_le hb h,
      lowerCircle_of_im_le hb h']
  · rw [sideCircle_of_notMem b hy, sideCircle_of_notMem b hy]

/-- **The map is dual to the surface** at early times. -/
theorem isDual_sideCircle {b : ℝ} (hb : 0 ≤ b) {t : ℝ} (h : t ≤ -(b + 1))
    (hc : Continuous fun y => sideCircle u b (t, y)) :
    IsDual (fun y => sideCircle u b (t, y)) u where
  continuous := hc
  norm_eq_one y := norm_sideCircle hu b _
  eq_one_iff y := by
    by_cases hy : y ∈ range u
    · obtain ⟨p, rfl⟩ := hy
      rw [sideCircle_apply hu, lowerCircle_of_im_le hb h, lineCircle_eq_one_iff]
      exact ⟨fun h => ⟨p.1, congrArg u (Prod.ext rfl h.symm)⟩, fun ⟨s, hs⟩ =>
        (congrArg Prod.snd (hu.injective hs)).symm⟩
    · rw [sideCircle_of_notMem b hy]
      exact ⟨fun h => by norm_num at h, fun ⟨s, hs⟩ => (hy ⟨_, hs⟩).elim⟩
  im_pos p := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    rw [sideCircle_apply hu, lowerCircle_of_im_le hb h]
    exact im_lineCircle_pos hr.1 hr.2
  im_neg p := by
    filter_upwards [Ioo_mem_nhdsLT neg_one_lt_zero] with r hr
    rw [sideCircle_apply hu, lowerCircle_of_im_le hb h]
    exact im_lineCircle_neg hr.2 hr.1

end

/-- **The map is smooth** off the surface at the time zero. -/
theorem contMDiffAt_sideCircle {S Y : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) {b : ℝ} (hb : 0 < b) {x : ℝ × Y}
    (hx : ∀ s, x ≠ (0, u (s, 0))) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (sideCircle u b) x := by
  obtain ⟨t, y⟩ := x
  by_cases hy : y ∈ range u
  · obtain ⟨p, rfl⟩ := hy
    obtain ⟨Φ, hΦ, huΦ⟩ := hs p
    have hp : u p ∈ Φ.target := huΦ hΦ ▸ Φ.map_source hΦ
    have h1 : (⟨p.2, t⟩ : ℂ) ≠ 0 := fun h => hx p.1 (by
      rw [show t = 0 from congrArg Complex.im h, show p = (p.1, 0) from
        Prod.ext rfl (congrArg Complex.re h)])
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
        (fun x : ℝ × Y => (⟨(Φ.symm x.2).2, x.1⟩ : ℂ)) (t, u p) := by
      have h3 := contMDiffAt_snd.comp (u p)
        (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hp))
      exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp (t, u p)
        ((h3.comp (t, u p) contMDiffAt_snd).prodMk_space contMDiffAt_fst)
    have h3 : (⟨(Φ.symm (u p)).2, t⟩ : ℂ) = ⟨p.2, t⟩ := by
      rw [huΦ hΦ]
      exact congrArg (fun q : S × ℝ => (⟨q.2, t⟩ : ℂ)) (Φ.left_inv hΦ)
    refine (ContMDiffAt.comp (t, u p) (g := lowerCircle b) (f := fun x : ℝ × Y =>
      (⟨(Φ.symm x.2).2, x.1⟩ : ℂ)) (contDiffAt_lowerCircle hb (h3 ▸ h1)).contMDiffAt
        h2).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd (Φ.open_target.mem_nhds hp)] with x hx
    have h4 : u (Φ.symm x.2) = x.2 := (huΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
    exact (congrArg (fun y => sideCircle u b (x.1, y)) h4.symm).trans (sideCircle_apply hu b _ _)
  · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
    have h1 : (u '' (univ ×ˢ Icc (-(b + 1)) (b + 1)))ᶜ ∈ 𝓝 y :=
      ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed.isOpen_compl.mem_nhds
        fun h => hy (image_subset_range _ _ h)
    filter_upwards [continuousAt_snd h1] with x hx'
    by_cases h : x.2 ∈ range u
    · obtain ⟨p, hp⟩ := h
      rw [show x = (x.1, u p) from Prod.ext rfl hp.symm, sideCircle_apply hu]
      refine lowerCircle_of_le_re hb.le (le_of_not_gt fun h => hx' ⟨p, ⟨mem_univ _, ?_⟩, hp⟩)
      exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
    · exact sideCircle_of_notMem b h

/-- The complement of disjoint closed tubes in the cylinder is connected. -/
theorem isPreconnected_compl_iUnion_collarTube {S Y ι : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] [Nonempty S] [Nonempty ι] {u : ι → S × ℝ → Y}
    (hu : ∀ i, Injective (u i))
    (hd : Pairwise fun i j => Disjoint (range (u i)) (range (u j))) :
    IsPreconnected (⋃ i, collarTube (u i) '' {q | ‖q.2‖ ≤ 1})ᶜ := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨i⟩ := ‹Nonempty ι›
  set V := (⋃ i, collarTube (u i) '' {q | ‖q.2‖ ≤ 1})ᶜ
  have hV {t : ℝ} {y : Y} : (t, y) ∈ V ↔
      ∀ (j : ι) (s : S) (r : ℝ), u j (s, r) = y → 1 < ‖(⟨r, t⟩ : ℂ)‖ := by
    simp only [V, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    refine forall_congr' fun j => ⟨fun h s r hr => lt_of_not_ge fun h1 => h (s, ⟨r, t⟩) h1
      (Prod.ext rfl hr), fun h q hq h1 => (h q.1 q.2.re (congrArg Prod.snd h1)).not_ge ?_⟩
    have h2 : q.2.im = t := congrArg Prod.fst h1
    exact h2 ▸ hq
  have hlt {t : ℝ} {y : Y} (h : 1 < |t|) : (t, y) ∈ V :=
    hV.2 fun j s r _ => h.trans_le (Complex.abs_im_le_norm ⟨r, t⟩)
  have hline {t : ℝ} : (t, u i (s, 2)) ∈ V := hV.2 fun j s' r h => by
    obtain rfl : j = i := by
      by_contra hj
      exact disjoint_left.1 (hd hj) ⟨_, h⟩ ⟨_, rfl⟩
    obtain rfl : r = 2 := congrArg Prod.snd (hu j h)
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    norm_num
  let B : Set (ℝ × Y) := Iio (-1) ×ˢ univ ∪ (univ ×ˢ {u i (s, 2)} ∪ Ioi 1 ×ˢ univ)
  have hB : IsPreconnected B := by
    refine .union (-2, u i (s, 2)) ⟨by norm_num, trivial⟩ (.inl ⟨trivial, rfl⟩)
      (isPreconnected_Iio.prod isPreconnected_univ)
      (.union (2, u i (s, 2)) ⟨trivial, rfl⟩ ⟨by norm_num, trivial⟩
        (isPreconnected_univ.prod isPreconnected_singleton)
        (isPreconnected_Ioi.prod isPreconnected_univ))
  have hBV : B ⊆ V := by
    rintro ⟨t, y⟩ (⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩)
    · exact hlt (lt_abs.2 (.inr (lt_neg.1 h)))
    · exact hline
    · exact hlt (lt_abs.2 (.inl h))
  refine isPreconnected_of_forall (2, u i (s, 2)) fun x hx => ?_
  obtain ⟨t, y⟩ := x
  have hmove {t' : ℝ} (h : |t| ≤ |t'|) : (t', y) ∈ V := hV.2 fun j s r hr => by
    refine (hV.1 hx j s r hr).trans_le ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.2 h))
  have h2 : ((2 : ℝ), u i (s, 2)) ∈ B := .inr (.inl ⟨trivial, rfl⟩)
  rcases le_total 0 t with h | h
  · refine ⟨Ici t ×ˢ {y} ∪ B, union_subset ?_ hBV, .inr h2, .inl ⟨self_mem_Ici, rfl⟩,
      .union (t + 2, y) ⟨?_, rfl⟩ (.inr (.inr ⟨?_, trivial⟩))
        (isPreconnected_Ici.prod isPreconnected_singleton) hB⟩
    · rintro ⟨t', _⟩ ⟨ht, rfl⟩
      exact hmove (abs_le_abs_of_nonneg h ht)
    · show t ≤ t + 2
      linarith
    · show 1 < t + 2
      linarith
  · refine ⟨Iic t ×ˢ {y} ∪ B, union_subset ?_ hBV, .inr h2, .inl ⟨self_mem_Iic, rfl⟩,
      .union (t - 2, y) ⟨?_, rfl⟩ (.inl ⟨?_, trivial⟩)
        (isPreconnected_Iic.prod isPreconnected_singleton) hB⟩
    · rintro ⟨t', _⟩ ⟨ht, rfl⟩
      exact hmove (abs_le_abs_of_nonpos h ht)
    · show t - 2 ≤ t
      linarith
    · show t - 2 < -1
      linarith

/-- The complement of the closed tube in the cylinder is connected. -/
theorem isPreconnected_compl_collarTube {S Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    [Nonempty S] {u : S × ℝ → Y} (hu : Injective u) :
    IsPreconnected (collarTube u '' {q | ‖q.2‖ ≤ 1})ᶜ :=
  iUnion_const (ι := Unit) (collarTube u '' {q | ‖q.2‖ ≤ 1}) ▸
    isPreconnected_compl_iUnion_collarTube (fun _ => hu) fun _ _ h => (h rfl).elim

end FurtherProofs.InstantonKnot.Join
