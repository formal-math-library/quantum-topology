/-
The part of a pushed handle that lies in the four-ball.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.HandlePieces
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.TubeFraming

/-!
# The part of a pushed handle in the ball

A straightening of a tube `T` with framing `n` consists of a thickened disc for the untwisted
tube, its width, a bound for the distance from the centre away from the rim, and a radius from
which the second coordinate is spread out.  It determines the map `toBall` of the part of a
handle whose depth is less than `1` into the open ball.

## Main results

* `Kirby.ExoticTrace.exists_straightening_of_thickDisc`: thickened discs give straightenings.
* `Kirby.ExoticTrace.Straightening.injOn_toBall`: the map into the ball is injective.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The cone over a tube at rescaled coordinates. -/
theorem radialTube_div_norm_smul (T : Knot.Tube K) {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r)
    (b : ℂ) : radialTube T ((r / ‖w‖) • w, b) =
      r • (T 0 (Complex.arg w, b) : EuclideanSpace ℝ (Fin 4)) := by
  rw [radialTube, norm_div_norm_smul hw hr.le, arg_div_norm_smul hw hr]

/-- Over the thickened disc the cone over the untwisted tube is the cone over the tube. -/
theorem radialTube_twist_spun (T : Knot.Tube K) {s δ : ℝ} (hs : 0 < s) (hs1 : s < 1) (n : ℤ)
    {q : ℂ × ℂ} (hq : q.1 ≠ 0) (hq2 : ‖q.1‖ < 2) :
    radialTube (T.twist fun _ => -n) (spun s δ n q) =
      (s / depth s ‖q.1‖) • (T 0 (Complex.arg q.1, ((δ * (s / depth s ‖q.1‖) : ℝ) : ℂ) * q.2) :
        EuclideanSpace ℝ (Fin 4)) := by
  have hρ : 0 < s / depth s ‖q.1‖ := div_pos hs (depth_pos hs hs1 hq2)
  have hu : (s / depth s ‖q.1‖ / ‖q.1‖) • q.1 / ((s / depth s ‖q.1‖ : ℝ) : ℂ) =
      Complex.exp (Complex.arg q.1 * Complex.I) := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 hρ.ne'), Complex.real_smul, Complex.ofReal_div]
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I q.1]
    rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)),
      mul_comm]
  simp only [spun]
  rw [radialTube_div_norm_smul _ hq hρ, norm_div_norm_smul hq hρ.le, hu, Knot.Tube.twist_apply,
    ← Complex.exp_int_mul]
  congr 4
  rw [← mul_assoc, ← mul_assoc, mul_comm (Complex.exp _) ((δ * (s / depth s ‖q.1‖) : ℝ) : ℂ),
    mul_assoc ((δ * (s / depth s ‖q.1‖) : ℝ) : ℂ), ← Complex.exp_add]
  rw [show ((-n : ℤ) : ℂ) * (Complex.arg q.1 : ℂ) * Complex.I +
    (n : ℂ) * ((Complex.arg q.1 : ℂ) * Complex.I) = 0 by push_cast; ring, Complex.exp_zero,
    mul_one]

/-- The data that push a handle along a tube of framing `n` into the trace of the unknot. -/
structure Straightening (T : Knot.Tube K) (n : ℤ) where
  /-- The thickened disc. -/
  disc : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)
  /-- The width of the disc and of its rim. -/
  width : ℝ
  /-- A bound for the distance from the centre away from the rim. -/
  top : ℝ
  /-- The radius from which the second coordinate is spread out. -/
  radius : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 2
  contDiff_disc : ContDiff ℝ ∞ disc
  injOn_disc : InjOn disc (closedBall 0 1 ×ˢ closedBall 0 width)
  bijective_fderiv_disc :
    ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) width, Bijective (fderiv ℝ disc q)
  norm_disc_lt : ∀ z b, ‖z‖ < 1 → ‖b‖ ≤ width → ‖disc (z, b)‖ < 1
  disc_rim : ∀ z b, |‖z‖ - 1| ≤ width → ‖b‖ ≤ width →
    disc (z, b) = radialTube (T.twist fun _ => -n) (z, b)
  disc_centre : ∀ z b, ‖z‖ ≤ width → ‖b‖ ≤ width → disc (z, b) = toR4 (z, b)
  norm_disc_le_top : ∀ z b, ‖z‖ ≤ 1 - width → ‖b‖ ≤ width → ‖disc (z, b)‖ ≤ top
  le_top : 1 - width ≤ top
  radius_lt : radius < 1
  depth_radius : depth (width / 16) radius < width / 16 / top

/-- A thickened disc for the untwisted tube gives straightenings of any small width. -/
theorem exists_straightening_of_thickDisc (T : Knot.Tube K) (n : ℤ)
    {Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hΔ : ContDiff ℝ ∞ Δ)
    (hΔi : InjOn Δ (closedBall 0 1 ×ˢ closedBall 0 ε₀))
    (hΔd : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε₀, Bijective (fderiv ℝ Δ q))
    (hΔin : ∀ z b, ‖z‖ < 1 → ‖b‖ ≤ ε₀ → ‖Δ (z, b)‖ < 1)
    (hrim : ∀ z b, |‖z‖ - 1| ≤ ε₀ → ‖b‖ ≤ ε₀ →
      Δ (z, b) = radialTube (T.twist fun _ => -n) (z, b))
    (hcen : ∀ z b, ‖z‖ ≤ ε₀ → ‖b‖ ≤ ε₀ → Δ (z, b) = toR4 (z, b)) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ∃ P : Straightening T n, P.disc = Δ ∧ P.width ≤ w₀ := by
  set ε := min ε₀ (min w₀ (1 / 2))
  have hε : 0 < ε := lt_min hε₀ (lt_min hw₀ (by norm_num))
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεw : ε ≤ w₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x₀, hx₀, hmax⟩ := ((isCompact_closedBall (0 : ℂ) (1 - ε)).prod
    (isCompact_closedBall (0 : ℂ) ε)).exists_isMaxOn (Set.Nonempty.prod
      (nonempty_closedBall.2 (by linarith)) (nonempty_closedBall.2 hε.le))
    hΔ.continuous.norm.continuousOn
  set M := max ‖Δ x₀‖ (1 - ε)
  have hM1 : M < 1 := max_lt (hΔin x₀.1 x₀.2
    ((mem_closedBall_zero_iff.1 hx₀.1).trans_lt (by linarith))
    ((mem_closedBall_zero_iff.1 hx₀.2).trans hεle)) (by linarith)
  have hMε : 1 - ε ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  obtain ⟨a, ha, ha1⟩ : ∃ a, depth (ε / 16) a < ε / 16 / M ∧ a < 1 := by
    have h : depth (ε / 16) 1 < ε / 16 / M := by
      rw [depth_of_ge _ le_rfl, show ε / 16 * (2 - 1) = ε / 16 by ring, lt_div_iff₀ hM0]
      nlinarith
    exact (((contDiff_depth _).continuous.continuousAt.eventually_lt continuousAt_const h
      ).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Iio (1 : ℝ)))).exists
  have hsub := prod_mono_right (s := closedBall (0 : ℂ) 1)
    (closedBall_subset_closedBall (x := (0 : ℂ)) hεle)
  exact ⟨⟨Δ, ε, M, a, hε, hε2, hΔ, hΔi.mono hsub, fun q hq => hΔd q (hsub hq),
    fun z b hz hb => hΔin z b hz (hb.trans hεle),
    fun z b hz hb => hrim z b (hz.trans hεle) (hb.trans hεle),
    fun z b hz hb => hcen z b (hz.trans hεle) (hb.trans hεle),
    fun z b hz hb => (hmax ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 hb⟩).trans
      (le_max_left _ _), hMε, ha1, ha⟩, rfl, hεw⟩

namespace Straightening

variable {T : Knot.Tube K} {n : ℤ} (P : Straightening T n)

/-- The radius of the small ball onto which the 0-handle is shrunk. -/
def scale : ℝ := P.width / 16

open Classical in
/-- The map into the ball. -/
def toBall (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  if ‖q.1‖ < P.radius then inversion P.scale (P.disc (spun P.scale P.width n q))
  else radialTube T (faded P.scale P.width P.radius q)

/-- The small ball has positive radius. -/
theorem scale_pos : 0 < P.scale := div_pos P.width_pos (by norm_num)

/-- The small ball is small. -/
theorem scale_lt_one : P.scale < 1 := by
  unfold scale
  linarith [P.width_le]

/-- Sixteen radii of the small ball make the width. -/
theorem mul_scale : 16 * P.scale = P.width := by
  unfold scale
  ring

/-- The bound away from the rim is positive. -/
theorem top_pos : 0 < P.top := by linarith [P.le_top, P.width_le, P.width_pos]

/-- The depths of the rim are small. -/
theorem scale_div_top_le : P.scale / P.top ≤ 1 / 16 := by
  rw [div_le_iff₀ P.top_pos]
  nlinarith [P.mul_scale, P.le_top, P.width_le]

/-- Points of the domain at depth less than `1` are off the axis. -/
theorem fst_ne_zero {q : ℂ × ℂ} (hq : depth P.scale ‖q.1‖ < 1) : q.1 ≠ 0 := fun h => by
  rw [h, norm_zero, depth_of_le _ (by norm_num)] at hq
  norm_num at hq

/-- Inside the unit disc the depth exceeds the small radius. -/
theorem scale_lt_depth {r : ℝ} (hr : r < 1) : P.scale < depth P.scale r := by
  have h := strictAntiOn_depth P.scale_pos P.scale_lt_one
    (show r ∈ Iio (2 : ℝ) from hr.trans one_lt_two) (show (1 : ℝ) ∈ Iio (2 : ℝ) by simp) hr
  rwa [depth_of_ge _ le_rfl, show P.scale * (2 - 1) = P.scale by ring] at h

/-- Outside the radius the depth is that of the rim. -/
theorem depth_lt {r : ℝ} (hr : r < 2) (h : P.radius ≤ r) :
    depth P.scale r < P.scale / P.top :=
  ((strictAntiOn_depth P.scale_pos P.scale_lt_one).antitoneOn
    (show P.radius ∈ Iio (2 : ℝ) from P.radius_lt.trans one_lt_two) hr h).trans_lt P.depth_radius

variable {q : ℂ × ℂ}

/-- The coordinates in the thickened disc. -/
theorem norm_spun (hq : q.1 ≠ 0) (hr : ‖q.1‖ < 1) (hb : ‖q.2‖ < 1) :
    ‖(spun P.scale P.width n q).1‖ = P.scale / depth P.scale ‖q.1‖ ∧
      P.scale / depth P.scale ‖q.1‖ < 1 ∧
      ‖(spun P.scale P.width n q).2‖ ≤ P.width * (P.scale / depth P.scale ‖q.1‖) := by
  have hL := depth_pos P.scale_pos P.scale_lt_one (hr.trans one_lt_two)
  have hρ : 0 < P.scale / depth P.scale ‖q.1‖ := div_pos P.scale_pos hL
  have h1 := norm_div_norm_smul hq hρ.le
  refine ⟨h1, (div_lt_one hL).2 (P.scale_lt_depth hr), ?_⟩
  simp only [spun]
  rw [norm_mul, norm_mul, norm_zpow, norm_div, Complex.norm_real, Complex.norm_real,
    norm_norm, h1, div_self hρ.ne', one_zpow, mul_one,
    Real.norm_of_nonneg (mul_nonneg P.width_pos.le hρ.le)]
  exact mul_le_of_le_one_right (mul_nonneg P.width_pos.le hρ.le) hb.le

/-- The coordinates lie in the domain of the thickened disc. -/
theorem spun_mem (hq : q.1 ≠ 0) (hr : ‖q.1‖ < 1) (hb : ‖q.2‖ < 1) :
    spun P.scale P.width n q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) P.width := by
  obtain ⟨h1, h2, h3⟩ := P.norm_spun hq hr hb
  exact ⟨mem_closedBall_zero_iff.2 (h1 ▸ h2.le),
    mem_closedBall_zero_iff.2 (h3.trans (mul_le_of_le_one_right P.width_pos.le h2.le))⟩

/-- At the rim the middle piece is the cone over the tube. -/
theorem disc_spun_eq (hq : q.1 ≠ 0) (hr : ‖q.1‖ < 1) (hb : ‖q.2‖ < 1)
    (hle : 1 - P.width ≤ P.scale / depth P.scale ‖q.1‖) :
    P.disc (spun P.scale P.width n q) = (P.scale / depth P.scale ‖q.1‖) •
      (T 0 (Complex.arg q.1, ((P.width * (P.scale / depth P.scale ‖q.1‖) : ℝ) : ℂ) * q.2) :
        EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨h1, h2, h3⟩ := P.norm_spun hq hr hb
  rw [← radialTube_twist_spun T P.scale_pos P.scale_lt_one n hq (hr.trans one_lt_two)]
  refine P.disc_rim _ _ ?_ (h3.trans (mul_le_of_le_one_right P.width_pos.le h2.le))
  show |‖(spun P.scale P.width n q).1‖ - 1| ≤ P.width
  rw [h1, abs_le]
  constructor <;> linarith [P.width_pos]

/-- At the depths of the rim the map into the ball is the cone over the tube. -/
theorem toBall_eq (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1) (hq : q.1 ≠ 0)
    (hL : depth P.scale ‖q.1‖ < P.scale / P.top) :
    P.toBall q = depth P.scale ‖q.1‖ •
      (T 0 (Complex.arg q.1, (fade P.scale P.width P.radius ‖q.1‖ : ℂ) * q.2) :
        EuclideanSpace ℝ (Fin 4)) := by
  have hLp := depth_pos P.scale_pos P.scale_lt_one hr
  by_cases h : ‖q.1‖ < P.radius
  · have hM : P.top < P.scale / depth P.scale ‖q.1‖ := by
      rw [lt_div_iff₀ P.top_pos] at hL
      rw [lt_div_iff₀ hLp]
      linarith
    simp only [toBall, if_pos h]
    rw [P.disc_spun_eq hq (h.trans P.radius_lt) hb (P.le_top.trans hM.le), inversion_smul P.scale
      (norm_eq_of_mem_sphere _), div_div_cancel₀ P.scale_pos.ne', fade,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith [P.radius_lt]))]
    simp
  · simp only [toBall, if_neg h]
    rw [faded, radialTube_div_norm_smul T hq hLp]

/-- At the depths of the rim the distance from the centre is the depth. -/
theorem norm_toBall (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1) (hq : q.1 ≠ 0)
    (hL : depth P.scale ‖q.1‖ < P.scale / P.top) : ‖P.toBall q‖ = depth P.scale ‖q.1‖ := by
  rw [P.toBall_eq hr hb hq hL, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (depth_pos P.scale_pos P.scale_lt_one hr).le]

/-- Away from the rim the disc is bounded away from the sphere. -/
theorem norm_disc_spun_le (hq : q.1 ≠ 0) (hr : ‖q.1‖ < 1) (hb : ‖q.2‖ < 1)
    (hL : P.scale / P.top ≤ depth P.scale ‖q.1‖) :
    ‖P.disc (spun P.scale P.width n q)‖ ≤ P.top := by
  obtain ⟨h1, h2, h3⟩ := P.norm_spun hq hr hb
  have hLp := depth_pos P.scale_pos P.scale_lt_one (hr.trans one_lt_two)
  by_cases hle : 1 - P.width ≤ P.scale / depth P.scale ‖q.1‖
  · rw [P.disc_spun_eq hq hr hb hle, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (div_nonneg P.scale_pos.le hLp.le), div_le_iff₀ hLp]
    rw [div_le_iff₀ P.top_pos] at hL
    linarith
  · exact P.norm_disc_le_top _ _ (h1.trans_le (not_le.1 hle).le)
      (h3.trans (mul_le_of_le_one_right P.width_pos.le h2.le))

/-- The disc stays out of the small ball at depth less than `1`. -/
theorem scale_lt_norm_disc_spun (hA : depth P.scale ‖q.1‖ < 1) (hr : ‖q.1‖ < 1)
    (hb : ‖q.2‖ < 1) : P.scale < ‖P.disc (spun P.scale P.width n q)‖ := by
  by_contra hle
  have hq := P.fst_ne_zero hA
  obtain ⟨h1, -, -⟩ := P.norm_spun hq hr hb
  have hs := P.scale_pos
  have hw : P.scale ≤ P.width := by linarith [P.mul_scale]
  set y := toR4.symm (P.disc (spun P.scale P.width n q)) with hy
  have hys : ‖toR4 y‖ ^ 2 ≤ P.scale ^ 2 := by
    rw [hy, toR4.apply_symm_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hle) 2
  rw [norm_toR4_sq] at hys
  have hy1 : ‖y.1‖ ≤ P.scale := by nlinarith [norm_nonneg y.1, norm_nonneg y.2]
  have hy2 : ‖y.2‖ ≤ P.scale := by nlinarith [norm_nonneg y.1, norm_nonneg y.2]
  have he : spun P.scale P.width n q = y := P.injOn_disc (P.spun_mem hq hr hb)
    ⟨mem_closedBall_zero_iff.2 (by linarith [P.scale_lt_one]),
      mem_closedBall_zero_iff.2 (hy2.trans hw)⟩
    (by rw [P.disc_centre y.1 y.2 (hy1.trans hw) (hy2.trans hw), hy, toR4.apply_symm_apply])
  rw [← he, h1, div_le_iff₀ (depth_pos hs P.scale_lt_one (hr.trans one_lt_two))] at hy1
  nlinarith

/-- The map into the ball is smooth with bijective differential, and outside the small ball
inside the unit disc. -/
theorem toBall_spec (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hA : depth P.scale ‖q.1‖ < 1) (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1) :
    ContDiffAt ℝ ∞ P.toBall q ∧ Bijective (fderiv ℝ P.toBall q) ∧ ‖P.toBall q‖ < 1 ∧
      (‖q.1‖ ≤ 1 → P.scale ≤ ‖P.toBall q‖) := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq := P.fst_ne_zero hA
  by_cases h : ‖q.1‖ < P.radius
  · have hr1 : ‖q.1‖ < 1 := h.trans P.radius_lt
    have he : P.toBall =ᶠ[𝓝 q] inversion P.scale ∘ P.disc ∘ spun P.scale P.width n := by
      filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const h]
        with p hp
      simp [toBall, hp]
    have hlt := P.scale_lt_norm_disc_spun hA hr1 hb
    have hne : P.disc (spun P.scale P.width n q) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hlt
      linarith
    have hsp := contDiffAt_spun hs hs1 P.width n hq hr
    have hc : ContDiffAt ℝ ∞ (P.disc ∘ spun P.scale P.width n) q :=
      P.contDiff_disc.contDiffAt.comp q hsp
    refine ⟨((contDiffAt_inversion _ hne).comp q hc).congr_of_eventuallyEq he, ?_, ?_,
      fun _ => ?_⟩
    · rw [he.fderiv_eq, fderiv_comp q
        ((contDiffAt_inversion _ hne).differentiableAt (by simp)) (hc.differentiableAt (by simp)),
        fderiv_comp q (P.contDiff_disc.differentiable (by simp) _)
          (hsp.differentiableAt (by simp))]
      exact (bijective_fderiv_inversion hs hne).comp
        ((P.bijective_fderiv_disc _ (P.spun_mem hq hr1 hb)).comp
          (bijective_fderiv_spun hs hs1 P.width_pos n hq hr))
    · simp only [toBall, if_pos h, norm_inversion hs.le]
      exact (div_lt_one (norm_pos_iff.2 hne)).2 hlt
    · simp only [toBall, if_pos h, norm_inversion hs.le]
      rw [le_div_iff₀ (norm_pos_iff.2 hne)]
      obtain ⟨h1, h2, -⟩ := P.norm_spun hq hr1 hb
      exact mul_le_of_le_one_right hs.le (P.norm_disc_lt (spun P.scale P.width n q).1
        (spun P.scale P.width n q).2 (h1 ▸ h2)
        (mem_closedBall_zero_iff.1 (P.spun_mem hq hr1 hb).2)).le
  · have hL := P.depth_lt hr (not_lt.1 h)
    have he : P.toBall =ᶠ[𝓝 q] radialTube T ∘ faded P.scale P.width P.radius := by
      filter_upwards [((contDiff_depth P.scale).continuous.comp
        continuous_fst.norm).continuousAt.eventually_lt continuousAt_const hL,
        continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hr,
        continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hb,
        (isOpen_ne.preimage continuous_fst).mem_nhds hq] with p hp hp1 hp2 hp0
      rw [P.toBall_eq hp1 hp2 hp0 hp, comp_apply, faded,
        radialTube_div_norm_smul T hp0 (depth_pos hs hs1 hp1)]
    have hf := contDiffAt_faded hs hs1 P.width P.radius hq hr
    have hf0 : (faded P.scale P.width P.radius q).1 ≠ 0 :=
      smul_ne_zero (div_ne_zero (depth_pos hs hs1 hr).ne' (norm_ne_zero_iff.2 hq)) hq
    refine ⟨((contDiffAt_radialTube T hf0).comp q hf).congr_of_eventuallyEq he, ?_, ?_,
      fun h1 => ?_⟩
    · rw [he.fderiv_eq, fderiv_comp q
        ((contDiffAt_radialTube T hf0).differentiableAt (by simp)) (hf.differentiableAt (by simp))]
      exact (bijective_fderiv_radialTube T hT hf0).comp
        (bijective_fderiv_faded hs hs1 P.width_pos P.radius hq hr)
    · rwa [P.norm_toBall hr hb hq hL]
    · rw [P.norm_toBall hr hb hq hL]
      rcases h1.lt_or_eq with h1 | h1
      · exact (P.scale_lt_depth h1).le
      · rw [h1, depth_of_ge _ le_rfl]
        linarith

/-- The map into the ball separates the rim from the rest. -/
theorem toBall_ne {x y : ℂ × ℂ} (hx : depth P.scale ‖x.1‖ < P.scale / P.top) (hx2 : ‖x.1‖ < 2)
    (hxb : ‖x.2‖ < 1) (hy : P.scale / P.top ≤ depth P.scale ‖y.1‖)
    (hyA : depth P.scale ‖y.1‖ < 1) (hy2 : ‖y.1‖ < 2) (hyb : ‖y.2‖ < 1) :
    P.toBall x ≠ P.toBall y := fun h => by
  have hs := P.scale_pos
  have hya : ‖y.1‖ < P.radius := lt_of_not_ge fun hge => (P.depth_lt hy2 hge).not_ge hy
  have hx0 := P.fst_ne_zero (hx.trans (P.scale_div_top_le.trans_lt (by norm_num)))
  have h' := congrArg norm h
  rw [P.norm_toBall hx2 hxb hx0 hx, show P.toBall y = _ from if_pos hya,
    norm_inversion hs.le] at h'
  have h1 := P.scale_lt_norm_disc_spun hyA (hya.trans P.radius_lt) hyb
  have h2 := P.norm_disc_spun_le (P.fst_ne_zero hyA) (hya.trans P.radius_lt) hyb hy
  rw [h'] at hx
  exact (div_le_div_of_nonneg_left hs.le (hs.trans h1) h2).not_gt hx

/-- **The map into the ball is injective.** -/
theorem injOn_toBall :
    InjOn P.toBall ({q | depth P.scale ‖q.1‖ < 1} ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1) := by
  rintro q ⟨hA, hr, hb⟩ p ⟨hA', hr', hb'⟩ he
  rw [mem_ball_zero_iff] at hr hb hr' hb'
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq0 := P.fst_ne_zero hA
  have hp0 := P.fst_ne_zero hA'
  have hmono := strictAntiOn_depth hs hs1
  rcases lt_or_ge (depth P.scale ‖q.1‖) (P.scale / P.top) with hq | hq <;>
    rcases lt_or_ge (depth P.scale ‖p.1‖) (P.scale / P.top) with hp | hp
  · have hL : depth P.scale ‖q.1‖ = depth P.scale ‖p.1‖ := by
      have h := congrArg norm he
      rwa [P.norm_toBall hr hb hq0 hq, P.norm_toBall hr' hb' hp0 hp] at h
    have hrr : ‖q.1‖ = ‖p.1‖ := hmono.injOn hr hr' hL
    rw [P.toBall_eq hr hb hq0 hq, P.toBall_eq hr' hb' hp0 hp, hrr] at he
    obtain ⟨-, hw, k, hk⟩ :=
      T.injective (Subtype.ext (smul_right_injective _ (depth_pos hs hs1 hr').ne' he))
    refine Prod.ext ?_ (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (fade_pos hs hs1 P.width_pos P.radius hr').ne') hw)
    have hexp : Circle.exp (Complex.arg q.1) = Circle.exp (Complex.arg p.1) :=
      Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    rw [← Complex.norm_mul_exp_arg_mul_I q.1, ← Complex.norm_mul_exp_arg_mul_I p.1, hrr,
      ← Circle.coe_exp, ← Circle.coe_exp, hexp]
  · exact absurd he (P.toBall_ne hq hr hb hp hA' hr' hb')
  · exact absurd he.symm (P.toBall_ne hp hr' hb' hq hA hr hb)
  · have hqa : ‖q.1‖ < P.radius := lt_of_not_ge fun h => (P.depth_lt hr h).not_ge hq
    have hpa : ‖p.1‖ < P.radius := lt_of_not_ge fun h => (P.depth_lt hr' h).not_ge hp
    simp only [toBall, if_pos hqa, if_pos hpa] at he
    have h := congrArg (inversion P.scale) he
    rw [inversion_inversion hs, inversion_inversion hs] at h
    have hq1 := hqa.trans P.radius_lt
    have hp1 := hpa.trans P.radius_lt
    have he' := P.injOn_disc (P.spun_mem hq0 hq1 hb) (P.spun_mem hp0 hp1 hb') h
    have hL : depth P.scale ‖q.1‖ = depth P.scale ‖p.1‖ := by
      have hn := congrArg (fun x : ℂ × ℂ => ‖x.1‖) he'
      rw [(P.norm_spun hq0 hq1 hb).1, (P.norm_spun hp0 hp1 hb').1] at hn
      exact inv_injective (mul_left_cancel₀ hs.ne' (by simpa only [div_eq_mul_inv] using hn))
    have hfst := congrArg Prod.fst he'
    have hsnd := congrArg Prod.snd he'
    simp only [spun] at hfst hsnd
    have hρ := (div_pos hs (depth_pos hs hs1 hr)).ne'
    refine Prod.ext (eq_of_div_norm_smul hq0 hρ (by rw [hL]) (hmono.injOn hr hr' hL) hfst) ?_
    rw [← hfst] at hsnd
    refine mul_left_cancel₀ ?_ hsnd
    have hz : (P.scale / depth P.scale ‖q.1‖ / ‖q.1‖) • q.1 ≠ 0 :=
      smul_ne_zero (div_ne_zero hρ (norm_ne_zero_iff.2 hq0)) hq0
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.2 (mul_ne_zero P.width_pos.ne' (norm_ne_zero_iff.2 hz)))
      (zpow_ne_zero _ (div_ne_zero hz (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))))

/-- Outside the unit disc the map into the ball is the shrunk cone over the tube. -/
theorem toBall_of_ge {w b : ℂ} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ < 2) (hb : ‖b‖ < 1) :
    P.toBall (w, b) =
      P.scale • ((2 - ‖w‖) • (T 0 (Complex.arg w, b) : EuclideanSpace ℝ (Fin 4))) := by
  have hw : w ≠ 0 := fun h => by norm_num [h] at h1
  have ha := P.radius_lt
  rw [P.toBall_eq (q := (w, b)) h2 hb hw (P.depth_lt h2 (ha.le.trans h1)), fade,
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  simp [depth_of_ge P.scale h1, smul_smul]

end Straightening

end Kirby.ExoticTrace

end
