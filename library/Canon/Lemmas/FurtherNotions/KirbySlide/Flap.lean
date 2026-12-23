/-
An annulus along a band that runs through a box, with a flap to a strand beside it.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.FlapMap
import Canon.Lemmas.FurtherNotions.KirbySlide.Reach
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# An annulus along a band with a flap to a strand

A band `k` runs once through a box in a 3-manifold, and a strand of a framed link runs through the
box beside it.  An annulus is embedded so that its inner ring is the middle part of the band and its
flap reaches the strand.

## Main definitions

* `FurtherNotions.KirbySlide.IsBox q J r h`: the map `q` parametrises an open set by a box.
* `FurtherNotions.KirbySlide.IsThrough q J r h d w c k`: the band `k` runs through the box once.
* `FurtherNotions.KirbySlide.flapMap q k γ c δ`: the map of the annulus.
-/

open Set Function Real Skein FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]

/-- The box of the points `((x, y), z)` with `x ∈ J`, `|y| < r` and `|z| < h`. -/
def box (J : Set ℝ) (r h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (J ×ˢ Ioo (-r) r) ×ˢ Ioo (-h) h

/-- The map `q` parametrises an open subset of `M` by a box. -/
structure IsBox (q : (ℝ × ℝ) × ℝ → M) (J : Set ℝ) (r h : ℝ) : Prop where
  isOpen : IsOpen J
  ordConnected : J.OrdConnected
  isLocalDiffeomorphAt : ∀ p ∈ box J r h, IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ q p
  injOn : InjOn q (box J r h)

/-- A box in a manifold has an open set of parameters. -/
theorem IsBox.isOpen_box {q : (ℝ × ℝ) × ℝ → M} {J : Set ℝ} {r h : ℝ} (hq : IsBox q J r h) :
    IsOpen (box J r h) :=
  (hq.isOpen.prod isOpen_Ioo).prod isOpen_Ioo

/-- The band `k` runs through the box once, straight up over the place `x = d`, with speed `c` and
half width `w`. -/
structure IsThrough (q : (ℝ × ℝ) × ℝ → M) (J : Set ℝ) (r h : ℝ) (d w c : ℝ) (k : ℝ × ℝ → M) :
    Prop where
  isBandFamily : IsBandFamily (𝓡 3) fun _ : Fin 1 => k
  mem : d ∈ J
  width_pos : 0 < w
  width_lt : w < r
  pos : 0 < h
  two_mul_lt : 2 * h < c
  eq : ∀ s t, |c * s| < h → |t| ≤ 1 → k (s, t) = q ((d, w * t), c * s)
  exists_int : ∀ s t, |t| ≤ 1 → k (s, t) ∈ q '' box J r h → ∃ n : ℤ, |c * (s - n)| < h

/-- A map that agrees near a point with a composite of immersions is an immersion there. -/
theorem immersion_of_eventuallyEq {F : ℝ × ℝ → M} {G : ℂ → ℝ × ℝ} {e : ℂ → M} {z : ℂ}
    (hG : ContDiffAt ℝ ∞ G z) (hG' : Injective (fderiv ℝ G z))
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F (G z))
    (hF' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (G z))) (h : e =ᶠ[𝓝 z] F ∘ G) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ e z ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e z) := by
  refine ⟨(hF.comp z hG.contMDiffAt).congr_of_eventuallyEq h, ?_⟩
  rw [h.mfderiv_eq, mfderiv_comp z (hF.mdifferentiableAt (by simp))
    (hG.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hF'.comp hG'

variable {q : (ℝ × ℝ) × ℝ → M} {J : Set ℝ} {r h d w c : ℝ} {k : ℝ × ℝ → M} {γ : ℝ → ℝ × ℝ}

/-- The surface swept out by a plane curve moved upwards is immersed. -/
theorem IsBox.immersion_curve (hq : IsBox q J r h) (hγ : ContDiff ℝ ∞ γ) (hc : c ≠ 0) {s t : ℝ}
    (hγt : deriv γ t ≠ 0) (hp : (γ t, c * s) ∈ box J r h) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => q (γ p.2, c * p.1)) (s, t) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p : ℝ × ℝ => q (γ p.2, c * p.1)) (s, t)) := by
  have h1 := hq.isLocalDiffeomorphAt _ hp
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (γ p.2, c * p.1) :=
    (hγ.comp contDiff_snd).prodMk (contDiff_const.mul contDiff_fst)
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => (γ p.2, c * p.1))
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ t)).comp (.snd ℝ ℝ ℝ)).prod
        (c • .fst ℝ ℝ ℝ)) (s, t) :=
    (((hγ.differentiable (by simp) t).hasDerivAt.hasFDerivAt).comp (s, t) hasFDerivAt_snd).prodMk
      (hasFDerivAt_fst.const_mul c)
  refine ⟨h1.contMDiffAt.comp (s, t) h2.contMDiff.contMDiffAt, ?_⟩
  have h4 := mfderiv_comp (s, t) (g := q) (f := fun p : ℝ × ℝ => (γ p.2, c * p.1))
    (h1.mdifferentiableAt (by simp)) (h2.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, h3.fderiv] at h4
  rw [show (fun p : ℝ × ℝ => q (γ p.2, c * p.1)) = q ∘ fun p : ℝ × ℝ => (γ p.2, c * p.1) from rfl,
    h4]
  have h5 : Injective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) q (γ t, c * s)) := by
    rw [← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  refine h5.comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  obtain ⟨h6, h7⟩ := Prod.mk.inj hv
  exact Prod.ext ((mul_eq_zero.1 h7).resolve_left hc) ((smul_eq_zero.1 h6).resolve_right hγt)

/-! ### The map of the annulus -/

/-- On the annulus between the radii `9 / 10` and `8` the height lies between `-2` and `8`. -/
theorem height_mem_Ioo {z : ℂ} (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8) : height z ∈ Ioo (-2) 8 := by
  have h3 := profile_lt_profile (by norm_num) h1
  have h4 : (-2 : ℝ) < profile (9 / 10) := by norm_num [profile]
  obtain h5 | h5 := le_or_gt (-z.im) (5 / 2)
  · rw [height_of_neg_im_le h5]
    exact ⟨h4.trans h3, (profile_lt (by linarith)).trans (by norm_num)⟩
  · have h6 := height_mem_Icc h5
    exact ⟨(h4.trans h3).trans_le h6.1, h6.2.trans_lt ((neg_im_le_norm z).trans_lt h2)⟩

/-- Outside the lower half-plane the height is small. -/
theorem im_neg_of_two_le_height {z : ℂ} (h : 2 ≤ height z) : z.im < 0 := by
  by_contra h1
  rw [height_of_neg_im_le (by linarith)] at h
  obtain h2 | h2 := (norm_nonneg z).eq_or_lt
  · norm_num [← h2, profile] at h
  · linarith [profile_lt h2]

/-- The annulus along the band `k` with a flap along the curve `γ`. -/
def flapMap (q : (ℝ × ℝ) × ℝ → M) (k : ℝ × ℝ → M) (γ : ℝ → ℝ × ℝ) (c δ : ℝ) (z : ℂ) : M :=
  if height z ≤ 2 then k (turn δ z, 1 / 4 * height z) else q (γ (height z), c * turn δ z)

namespace IsThrough

variable (hk : IsThrough q J r h d w c k)

include hk

/-- A band that runs through a box has positive speed. -/
theorem speed_pos : 0 < c := by
  linarith [hk.pos, hk.two_mul_lt]

/-- A band needs a positive time for half of its way through a box. -/
theorem window_pos : 0 < h / c :=
  div_pos hk.pos hk.speed_pos

/-- A band needs at most half a period for half of its way through a box. -/
theorem window_le : h / c ≤ 1 / 2 := by
  rw [div_le_iff₀ hk.speed_pos]
  linarith [hk.two_mul_lt]

/-- In the lower half-plane the annulus stays in the middle half of the box. -/
theorem abs_mul_turn_lt {z : ℂ} (hz : z.im < 0) : |c * turn (h / c) z| < h / 2 := by
  have h1 := abs_turn_lt hk.window_pos hz
  rw [abs_mul, abs_of_pos hk.speed_pos]
  calc c * |turn (h / c) z| < c * (h / c / 2) := mul_lt_mul_of_pos_left h1 hk.speed_pos
    _ = h / 2 := by rw [← mul_div_assoc, mul_div_cancel₀ _ hk.speed_pos.ne']

/-- The parameters of the passage of a band lie in the box. -/
theorem band_mem_box {s t : ℝ} (hs : |c * s| < h) (ht : |t| ≤ 1) :
    ((d, w * t), c * s) ∈ box J r h := by
  refine ⟨⟨hk.mem, abs_lt.1 ?_⟩, abs_lt.1 hs⟩
  rw [abs_mul, abs_of_pos hk.width_pos]
  exact (mul_le_of_le_one_right hk.width_pos.le ht).trans_lt hk.width_lt

/-- In the lower half-plane the annulus follows the curve. -/
theorem flapMap_of_im_neg (hγ : IsReach J r d w γ) {z : ℂ} (hz : z.im < 0) (hz' : -2 < height z) :
    flapMap q k γ c (h / c) z = q (γ (height z), c * turn (h / c) z) := by
  rw [flapMap]
  split_ifs with h1
  · rw [hk.eq _ _ ((hk.abs_mul_turn_lt hz).trans (half_lt_self hk.pos))
      (abs_le.2 ⟨by linarith, by linarith⟩), hγ.eq _ h1]
    congr 3
    ring
  · rfl

/-- A point of the lower half-plane of height above `-2` has its parameters in the box. -/
theorem mem_box (hγ : IsReach J r d w γ) {z : ℂ} (hz : z.im < 0) (hz' : -2 < height z) :
    (γ (height z), c * turn (h / c) z) ∈ box J r h :=
  ⟨hγ.mem _ hz', abs_lt.1 ((hk.abs_mul_turn_lt hz).trans (half_lt_self hk.pos))⟩

end IsThrough

/-- In the lower half-plane the first parameter is followed without jumps. -/
theorem flapLift_eventuallyEq (δ : ℝ) {z₀ : ℂ} (hz₀ : z₀.im < 0) :
    flapLift δ z₀ =ᶠ[𝓝 z₀] fun z => (turn δ z, height z) := by
  have h0 : z₀ ≠ 0 := fun h => by simp [h] at hz₀
  have h1 : ContinuousAt (fun z => (flapLift δ z₀ z).1 - turn δ z) z₀ := by
    refine (contDiffAt_flapLift δ h0).continuousAt.fst.sub (continuousAt_const.add ?_)
    exact (Skein.contDiff_lateParam δ).continuous.continuousAt.comp
      ((Complex.continuousAt_arg (Or.inr hz₀.ne)).div_const _)
  have h2 := h1.eventually_mem (Ioo_mem_nhds (a := -1) (b := 1) (by simp [flapLift_self δ h0])
    (by simp [flapLift_self δ h0]))
  filter_upwards [h2, isOpen_ne.mem_nhds h0] with z hz hz0
  obtain ⟨n, hn⟩ := exists_int_flapLift δ h0 hz0
  rw [hn, add_sub_cancel_left] at hz
  have h3 : (-1 : ℤ) < n := by exact_mod_cast hz.1
  have h4 : n < 1 := by exact_mod_cast hz.2
  rw [hn, show n = 0 by omega, Int.cast_zero, add_zero]

/-- In the lower half-plane the two parameters are an open map. -/
theorem map_nhds_turn_height {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {z₀ : ℂ} (hz₀ : z₀.im < 0) :
    Filter.map (fun z => (turn δ z, height z)) (𝓝 z₀) = 𝓝 (turn δ z₀, height z₀) := by
  have h2 : z₀ ≠ 0 := fun h => by simp [h] at hz₀
  rw [← Filter.map_congr (flapLift_eventuallyEq δ hz₀), ← flapLift_self δ h2]
  refine ((contDiffAt_flapLift δ h2).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (injective_fderiv_flapLift h0 h1 h2)))
  simp [Complex.finrank_real_complex]

/-- The map of the annulus is immersed. -/
theorem immersion_flapMap (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) {z : ℂ} (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (flapMap q k γ c (h / c)) z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (flapMap q k γ c (h / c)) z) := by
  have h0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h3 := height_mem_Ioo h1 h2
  have h4 := contDiffAt_flapLift (h / c) h0
  have h5 := injective_fderiv_flapLift hk.window_pos hk.window_le h0
  have h6 := (contDiffAt_height h0).continuousAt
  obtain h7 | h7 := lt_or_ge z.im 0
  · obtain ⟨h8, h9⟩ := hq.immersion_curve hγ.contDiff hk.speed_pos.ne' (hγ.deriv_ne_zero _)
      (hk.mem_box hγ h7 h3.1)
    rw [← flapLift_self (h / c) h0] at h8 h9
    refine immersion_of_eventuallyEq h4 h5 h8 h9 ?_
    filter_upwards [flapLift_eventuallyEq (h / c) h7, h6.eventually_mem (Ioi_mem_nhds h3.1),
      Complex.continuous_im.continuousAt.eventually_mem (Iio_mem_nhds h7)] with y e hy hy'
    rw [hk.flapMap_of_im_neg hγ hy' hy, comp_apply, e]
  · have h8 : height z < 2 := not_le.1 fun h => h7.not_gt (im_neg_of_two_le_height h)
    have h9 := hk.isBandFamily
    refine immersion_of_eventuallyEq (F := thinBand (1 / 4) (fun _ : Fin 1 => k) 0) h4 h5
      (((h9.1 0).comp (contDiff_widthAffine 0 (1 / 4)).contMDiff).contMDiffAt)
      (injective_mfderiv_comp_widthAffine (h9.1 0) 0 (by norm_num) _ ?_) ?_
    · rw [flapLift_self _ h0, widthAffine_apply]
      exact h9.2.2.1 0 _ _ (abs_le.2 ⟨by linarith [h3.1], by linarith⟩)
    · filter_upwards [h6.eventually_mem (Iio_mem_nhds h8), isOpen_ne.mem_nhds h0] with y hy hy0
      obtain ⟨n, hn⟩ := exists_int_flapLift (h / c) h0 hy0
      rw [flapMap, if_pos (le_of_lt hy), comp_apply, hn, thinBand_apply,
        apply_add_int_of_periodic (h9.2.1 0)]

/-- A point of the band on the annulus has the parameters given by the annulus. -/
theorem exists_int_of_eq_flapMap (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) {z : ℂ} (h1 : 9 / 10 < ‖z‖) (h2 : ‖z‖ < 8) {s t : ℝ} (ht : |t| ≤ 1)
    (e : k (s, t) = flapMap q k γ c (h / c) z) :
    ∃ n : ℤ, s = turn (h / c) z + n ∧ t = 1 / 4 * height z := by
  have h3 := height_mem_Ioo h1 h2
  have h4 := hk.isBandFamily
  obtain h5 | h5 := le_or_gt (height z) 2
  · rw [flapMap, if_pos h5] at e
    obtain ⟨-, h6, n, h7⟩ := h4.2.2.2.1 0 0 _ _ _ _
      (abs_le.2 ⟨by linarith [h3.1], by linarith⟩) ht e.symm
    exact ⟨n, h7, h6.symm⟩
  · have h6 := im_neg_of_two_le_height h5.le
    rw [hk.flapMap_of_im_neg hγ h6 h3.1] at e
    obtain ⟨n, hn⟩ := hk.exists_int s t ht ⟨_, hk.mem_box hγ h6 h3.1, e.symm⟩
    have h7 := apply_add_int_of_periodic (h4.2.1 0) n (s - n) t
    rw [sub_add_cancel] at h7
    rw [h7, hk.eq _ _ hn ht] at e
    exact (hγ.ne _ h5 (congrArg (fun p => p.1.1) (hq.injOn (hk.band_mem_box hn ht)
      (hk.mem_box hγ h6 h3.1) e)).symm).elim

/-- The map of the annulus is injective. -/
theorem injOn_flapMap (hq : IsBox q J r h) (hk : IsThrough q J r h d w c k)
    (hγ : IsReach J r d w γ) :
    InjOn (flapMap q k γ c (h / c)) {z | 9 / 10 < ‖z‖ ∧ ‖z‖ < 8} := by
  have key : ∀ z ∈ {z : ℂ | 9 / 10 < ‖z‖ ∧ ‖z‖ < 8}, ∀ y ∈ {z : ℂ | 9 / 10 < ‖z‖ ∧ ‖z‖ < 8},
      height z ≤ 2 → flapMap q k γ c (h / c) z = flapMap q k γ c (h / c) y → z = y :=
    fun z hz y hy h1 e => by
      have h2 := height_mem_Ioo hz.1 hz.2
      rw [flapMap, if_pos h1] at e
      obtain ⟨n, h3, h4⟩ := exists_int_of_eq_flapMap hq hk hγ hy.1 hy.2
        (abs_le.2 ⟨by linarith [h2.1], by linarith⟩) e
      exact (eq_of_turn_of_height hk.window_pos hk.window_le (norm_pos_iff.1 (by linarith [hy.1]))
        (norm_pos_iff.1 (by linarith [hz.1])) h3 (by linarith)).symm
  intro z hz y hy e
  obtain h1 | h1 := le_or_gt (height z) 2
  · exact key z hz y hy h1 e
  obtain h2 | h2 := le_or_gt (height y) 2
  · exact (key y hy z hz h2 e.symm).symm
  have h3 := im_neg_of_two_le_height h1.le
  have h4 := im_neg_of_two_le_height h2.le
  rw [hk.flapMap_of_im_neg hγ h3 (by linarith), hk.flapMap_of_im_neg hγ h4 (by linarith)] at e
  obtain ⟨h5, h6⟩ := Prod.mk.inj (hq.injOn (hk.mem_box hγ h3 (by linarith))
    (hk.mem_box hγ h4 (by linarith)) e)
  refine eq_of_turn_of_height hk.window_pos hk.window_le (norm_pos_iff.1 (by linarith [hz.1]))
    (norm_pos_iff.1 (by linarith [hy.1])) (k := 0) ?_ (hγ.injective h5)
  rw [Int.cast_zero, add_zero]
  exact (mul_left_cancel₀ hk.speed_pos.ne' h6).symm

end FurtherNotions.KirbySlide

end
