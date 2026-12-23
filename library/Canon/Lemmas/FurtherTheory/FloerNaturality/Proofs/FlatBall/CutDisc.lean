/-
Surfaces of space which meet the unit ball in a disc, and a function which separates the disc from
the rest of them.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.FlatBall.NormalCoordinates
import Mathlib.Data.Sign.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Surfaces which meet the unit ball in a disc

The zeros of a function `k` meet the closed unit ball in a smooth disc, which may touch the unit
sphere from inside, and a second function `k'` has the same signs outside the ball.  A smooth
function is positive on the zeros of both in the ball, except for the rim of the disc, and not
positive on the zeros outside.

## Main definitions

* `FloerNaturality.FlatBall.IsCutInDisc`.

## Main results

* `FloerNaturality.FlatBall.IsCutInDisc.exists_separating`.
-/

open scoped ContDiff Topology Manifold
open Set Metric Module Function Filter

noncomputable section

namespace FloerNaturality.FlatBall

/-- Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The zeros of `k` in the open set `T` of space are regular and meet the closed unit ball in the
closed unit disc of the smooth disc `d`; the zeros of `k'` in `T` are regular, and outside the ball
the two functions have the same signs. -/
structure IsCutInDisc (T : Set (EuclideanSpace ℝ (Fin 3))) (k k' : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : ℝ) (d : ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  isOpen : IsOpen T
  closedBall_subset : closedBall 0 1 ⊆ T
  contDiffOn_left : ContDiffOn ℝ ∞ k T
  contDiffOn_right : ContDiffOn ℝ ∞ k' T
  regular_left : ∀ y ∈ T, k y = 0 → fderiv ℝ k y ≠ 0
  regular_right : ∀ y ∈ T, k' y = 0 → fderiv ℝ k' y ≠ 0
  sign_eq : ∀ y ∈ T, 1 < ‖y‖ → SignType.sign (k y) = SignType.sign (k' y)
  one_lt : 1 < r
  contDiffOn : ContDiffOn ℝ ∞ d (ball 0 r)
  injOn : InjOn d (ball 0 r)
  injective_fderiv : ∀ z ∈ ball (0 : ℂ) r, Injective (fderiv ℝ d z)
  mapsTo : MapsTo d (ball 0 r) T
  map_eq_zero : ∀ z ∈ ball (0 : ℂ) r, k (d z) = 0
  inter_eq : closedBall 0 1 ∩ {y | k y = 0} = d '' closedBall 0 1

/-- The points of the unit circle are limits of points outside. -/
theorem neBot_outside {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1) :
    (𝓝[{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < r}] z).NeBot := by
  have hm : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝[>] 1) (𝓝 z) := by
    have h : ContinuousAt (fun t : ℝ => (t : ℂ) * z) 1 := by fun_prop
    rw [ContinuousAt, Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (tendsto_nhdsWithin_iff.2 ⟨hm, ?_⟩).neBot
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr)] with t (ht : 1 < t)
    (htr : t < r)
  have hn : ‖(t : ℂ) * z‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
  exact ⟨by rwa [hn], by rwa [hn]⟩

/-- A function of the plane which is continuous at a point of the unit circle and vanishes outside
vanishes there. -/
theorem eq_zero_of_outside {F : Type*} [NormedAddCommGroup F] {φ : ℂ → F} {r : ℝ} (hr : 1 < r)
    {z : ℂ} (hz : ‖z‖ = 1) (hφ : ContinuousAt φ z) (h0 : ∀ w, 1 < ‖w‖ → ‖w‖ < r → φ w = 0) :
    φ z = 0 := by
  have := neBot_outside hr hz
  refine tendsto_nhds_unique (hφ.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (l₁ := 𝓝[{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < r}] z) ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw using (h0 w hw.1 hw.2).symm

/-- A function of the plane which is continuous at a point of the unit circle and not positive
outside is not positive there. -/
theorem nonpos_of_outside {φ : ℂ → ℝ} {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : ‖z‖ = 1)
    (hφ : ContinuousAt φ z) (h0 : ∀ w, 1 < ‖w‖ → ‖w‖ < r → φ w ≤ 0) : φ z ≤ 0 := by
  have := neBot_outside hr hz
  refine le_of_tendsto (x := 𝓝[{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < r}] z)
    (hφ.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using h0 w hw.1 hw.2

namespace IsCutInDisc

variable {T : Set (EuclideanSpace ℝ (Fin 3))} {k k' : EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ}
  {d : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The points of the disc inside the unit circle are in the ball, those outside are not. -/
theorem norm_le_iff (h : IsCutInDisc T k k' r d) {z : ℂ} (hz : ‖z‖ < r) :
    ‖d z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  constructor
  · intro h1
    obtain ⟨w, hw, hwz⟩ : d z ∈ d '' closedBall 0 1 := h.inter_eq ▸
      ⟨mem_closedBall_zero_iff.2 h1, h.map_eq_zero z (mem_ball_zero_iff.2 hz)⟩
    rw [mem_closedBall_zero_iff] at hw
    rwa [← h.injOn (mem_ball_zero_iff.2 (hw.trans_lt h.one_lt)) (mem_ball_zero_iff.2 hz) hwz]
  · intro h1
    have : d z ∈ closedBall (0 : E3) 1 ∩ {y | k y = 0} :=
      h.inter_eq ▸ mem_image_of_mem d (mem_closedBall_zero_iff.2 h1)
    exact mem_closedBall_zero_iff.1 this.1

/-- The disc outside the unit circle consists of zeros of the second function, too. -/
theorem right_eq_zero (h : IsCutInDisc T k k' r d) {z : ℂ} (h1 : 1 ≤ ‖z‖) (hz : ‖z‖ < r) :
    k' (d z) = 0 := by
  have hout : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r → k' (d w) = 0 := fun w hw hwr => by
    have hwr' := mem_ball_zero_iff.2 hwr
    have h2 := h.sign_eq _ (h.mapsTo hwr') (not_le.1 fun h' => hw.not_ge ((h.norm_le_iff hwr).1 h'))
    rw [h.map_eq_zero w hwr', sign_zero] at h2
    exact sign_eq_zero_iff.1 h2.symm
  rcases h1.eq_or_lt with h1 | h1
  · have hz' := mem_ball_zero_iff.2 hz
    exact eq_zero_of_outside h.one_lt h1.symm (φ := fun w => k' (d w)) (ContinuousAt.comp (g := k')
      (h.contDiffOn_right.continuousOn.continuousAt (h.isOpen.mem_nhds (h.mapsTo hz')))
      (h.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hz'))) hout
  · exact hout z h1 hz

/-- At the rim of the disc the differential of the second function vanishes along the disc. -/
theorem fderiv_right_comp (h : IsCutInDisc T k k' r d) {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    fderiv ℝ k' (d z) (fderiv ℝ d z w) = 0 := by
  have hzr : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (hz ▸ h.one_lt)
  have hG : ContDiffOn ℝ ∞ (k' ∘ d) (ball 0 r) := h.contDiffOn_right.comp h.contDiffOn h.mapsTo
  have h0 : fderiv ℝ (k' ∘ d) z = 0 := by
    refine eq_zero_of_outside h.one_lt hz
      ((hG.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
        (isOpen_ball.mem_nhds hzr)) fun u h1 hu => ?_
    have hev : k' ∘ d =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1,
        (isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv hvr
      exact h.right_eq_zero (le_of_lt hv) hvr
    rw [hev.fderiv_eq]
    exact fderiv_const_apply 0
  rw [fderiv_comp z ((h.contDiffOn_right.contDiffAt (h.isOpen.mem_nhds
      (h.mapsTo hzr))).differentiableAt (by simp))
    ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hzr)).differentiableAt (by simp))] at h0
  exact DFunLike.congr_fun h0 w

/-- Coordinates about the disc: near a point of it the zeros of `k` are points of the disc. -/
theorem exists_coordinates (h : IsCutInDisc T k k' r d) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (π : EuclideanSpace ℝ (Fin 3) → ℂ), IsOpen U ∧
      d z₀ ∈ U ∧ ContDiffOn ℝ ∞ π U ∧ π (d z₀) = z₀ ∧ MapsTo π U (ball 0 r) ∧
      (∀ᶠ y in 𝓝 (d z₀), k y = 0 → y = d (π y)) ∧
      (‖z₀‖ = 1 → ∀ᶠ y in 𝓝 (d z₀), k' y = 0 → 1 ≤ ‖π y‖ → y = d (π y)) := by
  have hzr : z₀ ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (hz₀.trans_lt h.one_lt)
  obtain ⟨U, π, hU, hdU, hπ, hπ0, hπr, hg⟩ :=
    exists_normal_coordinates isOpen_ball h.contDiffOn hzr (h.injective_fderiv z₀ hzr)
  have hT := h.mapsTo hzr
  have hTn := h.isOpen.mem_nhds hT
  refine ⟨U, π, hU, hdU, hπ, hπ0, hπr, ?_, fun h1 => ?_⟩
  · have hd0 : ∀ w, fderiv ℝ k (d z₀) (fderiv ℝ d z₀ w) = 0 := fun w => by
      have hev : k ∘ d =ᶠ[𝓝 z₀] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hzr] with v hv using h.map_eq_zero v hv
      have h0 : fderiv ℝ (k ∘ d) z₀ = 0 := hev.fderiv_eq.trans (fderiv_const_apply 0)
      rw [fderiv_comp z₀ ((h.contDiffOn_left.contDiffAt hTn).differentiableAt (by simp))
        ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hzr)).differentiableAt (by simp))] at h0
      exact DFunLike.congr_fun h0 w
    filter_upwards [hg k (h.contDiffOn_left.contDiffAt hTn)
      (h.regular_left _ hT (h.map_eq_zero _ hzr)) hd0, hU.mem_nhds hdU] with y hy hyU hy0
    exact hy hy0 (h.map_eq_zero _ (hπr hyU))
  · filter_upwards [hg k' (h.contDiffOn_right.contDiffAt hTn)
      (h.regular_right _ hT (h.right_eq_zero h1.ge (mem_ball_zero_iff.1 hzr)))
      (h.fderiv_right_comp h1), hU.mem_nhds hdU] with y hy hyU hy0 hπ1
    exact hy hy0 (h.right_eq_zero hπ1 (mem_ball_zero_iff.1 (hπr hyU)))

/-- **A function which separates the disc from the rest of the surfaces.** -/
theorem exists_separating (h : IsCutInDisc T k k' r d) :
    ∃ η : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ η ∧
      (∀ z, ‖z‖ ≤ 1 → (1 - ‖z‖ ^ 2) / 2 ≤ η (d z)) ∧
      (∀ y, ‖y‖ ≤ 1 → k' y = 0 → y ∉ d '' sphere 0 1 → 0 < η y) ∧
      ∀ y ∈ T, 1 < ‖y‖ → k y = 0 → η y ≤ 0 := by
  obtain ⟨η, hη⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, E3)
    (t := fun y => {s : ℝ | (∀ z, ‖z‖ ≤ 1 → d z = y → (1 - ‖z‖ ^ 2) / 2 ≤ s) ∧
      (‖y‖ ≤ 1 → k' y = 0 → y ∉ d '' sphere 0 1 → 0 < s) ∧
      (y ∈ T → 1 < ‖y‖ → k y = 0 → s ≤ 0)})
    (fun y a ha b hb u v hu hv huv => by
      refine ⟨fun z hz e => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (ha.1 z hz e) hu
        have h2 := mul_le_mul_of_nonneg_left (hb.1 z hz e) hv
        have h3 : (1 - ‖z‖ ^ 2) / 2 = u * ((1 - ‖z‖ ^ 2) / 2) + v * ((1 - ‖z‖ ^ 2) / 2) := by
          rw [← add_mul, huv, one_mul]
        rw [h3]
        exact add_le_add h1 h2
      · have h4 := ha.2.1 h1 h2 h3
        have h5 := hb.2.1 h1 h2 h3
        show 0 < u * a + v * b
        rcases hu.eq_or_lt with rfl | hu
        · rw [zero_add] at huv
          rw [huv]
          linarith
        · nlinarith [mul_pos hu h4, mul_nonneg hv h5.le]
      · have h4 := mul_nonpos_of_nonneg_of_nonpos hu (ha.2.2 h1 h2 h3)
        have h5 := mul_nonpos_of_nonneg_of_nonpos hv (hb.2.2 h1 h2 h3)
        exact add_nonpos h4 h5)
    fun y₀ => by
      rcases lt_or_ge 1 ‖y₀‖ with h1 | h1
      · -- outside the ball
        refine ⟨{y | 1 < ‖y‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds h1, fun _ => 0,
          contMDiffOn_const, fun y hy => ⟨fun z hz e => ?_, fun h' => absurd hy h'.not_gt,
            fun _ _ _ => le_rfl⟩⟩
        have h2 := (h.norm_le_iff (hz.trans_lt h.one_lt)).2 hz
        rw [e] at h2
        exact absurd hy h2.not_gt
      by_cases hC : y₀ ∈ d '' sphere 0 1
      · -- at the rim
        obtain ⟨z₀, hz₀, rfl⟩ := hC
        rw [mem_sphere_zero_iff_norm] at hz₀
        obtain ⟨U, π, hU, hdU, hπ, -, hπr, hk, hk'⟩ := h.exists_coordinates hz₀.le
        refine ⟨_, inter_mem (hU.mem_nhds hdU) (hk.and (hk' hz₀)), fun y => 1 - ‖π y‖ ^ 2,
          ((contDiffOn_const.sub (hπ.norm_sq ℝ)).mono inter_subset_left).contMDiffOn,
          fun y ⟨hyU, hy1, hy2⟩ => ⟨fun z hz e => ?_, fun h3 h4 h5 => ?_, fun _ h3 h4 => ?_⟩⟩
        · have hzr := mem_ball_zero_iff.2 (hz.trans_lt h.one_lt)
          have h3 : z = π y := h.injOn hzr (hπr hyU)
            (e.trans (hy1 (e ▸ h.map_eq_zero z hzr)))
          have h4 := pow_le_one₀ (n := 2) (norm_nonneg z) hz
          show (1 - ‖z‖ ^ 2) / 2 ≤ 1 - ‖π y‖ ^ 2
          rw [← h3]
          linarith
        · have h6 : ‖π y‖ < 1 := by
            by_contra h6
            have h7 := hy2 h4 (not_lt.1 h6)
            refine h5 ⟨π y, mem_sphere_zero_iff_norm.2 (le_antisymm ?_ (not_lt.1 h6)), h7.symm⟩
            exact (h.norm_le_iff (mem_ball_zero_iff.1 (hπr hyU))).1 (h7 ▸ h3)
          have := pow_lt_one₀ (norm_nonneg (π y)) h6 two_ne_zero
          linarith
        · have h6 : 1 < ‖π y‖ := by
            by_contra h6
            have h7 := (h.norm_le_iff (mem_ball_zero_iff.1 (hπr hyU))).2 (not_lt.1 h6)
            rw [← hy1 h4] at h7
            exact h7.not_gt h3
          have := one_lt_pow₀ h6 two_ne_zero
          linarith
      · -- elsewhere in the ball
        have hev : ∀ᶠ y in 𝓝 y₀, k y = 0 → ‖y‖ ≤ 1 := by
          by_cases hk : k y₀ = 0
          · obtain ⟨z₀, hz₀, rfl⟩ : y₀ ∈ d '' closedBall 0 1 :=
              h.inter_eq ▸ ⟨mem_closedBall_zero_iff.2 h1, hk⟩
            rw [mem_closedBall_zero_iff] at hz₀
            have hz1 : ‖z₀‖ < 1 := lt_of_le_of_ne hz₀ fun e =>
              hC ⟨z₀, mem_sphere_zero_iff_norm.2 e, rfl⟩
            obtain ⟨U, π, hU, hdU, hπ, hπ0, hπr, hk, -⟩ := h.exists_coordinates hz₀
            have hπ1 : ∀ᶠ y in 𝓝 (d z₀), ‖π y‖ < 1 :=
              (hπ.continuousOn.continuousAt (hU.mem_nhds hdU)).norm.eventually_lt
                continuousAt_const (by rwa [hπ0])
            filter_upwards [hk, hπ1, hU.mem_nhds hdU] with y h2 h3 h4 h5
            rw [h2 h5]
            exact (h.norm_le_iff (mem_ball_zero_iff.1 (hπr h4))).2 h3.le
          · have hc : ContinuousAt k y₀ := h.contDiffOn_left.continuousOn.continuousAt
              (h.isOpen.mem_nhds (h.closedBall_subset (mem_closedBall_zero_iff.2 h1)))
            filter_upwards [hc.eventually_ne hk] with y hy h2 using absurd h2 hy
        refine ⟨_, hev, fun _ => 1, contMDiffOn_const, fun y hy => ⟨fun z _ _ => ?_,
          fun _ _ _ => one_pos, fun _ h2 h3 => absurd h2 (hy h3).not_gt⟩⟩
        have := sq_nonneg ‖z‖
        linarith
  exact ⟨η, η.contMDiff.contDiff, fun z hz => (hη (d z)).1 z hz rfl, fun y => (hη y).2.1,
    fun y => (hη y).2.2⟩

end IsCutInDisc

end FloerNaturality.FlatBall

end
