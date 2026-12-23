/-
A copy of the core of a pushed handle inside the four-ball.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.PushedHandle
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RibbonStable
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# A copy of the core in the ball

A parallel copy `w ↦ (w, b)` of the core of a handle is carried into the ball by the map of a
straightening.  Where it is a third of the way out or more it is the cone over the standard tube,
and if the tilted copy of the disc that it follows is ribbon, the squared distance from the
centre on it is Morse without minima.

## Main results

* `Kirby.ExoticTrace.Straightening.norm_toBall_lt_third`: shallow points are near the centre.
* `Kirby.ExoticTrace.Straightening.toBall_eq_rounded`: deep points are on the cone.
* `Kirby.ExoticTrace.Straightening.injective_and_exists_neg_of_fderiv_eq_zero`: the critical
  points of the distance.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- At a critical point the second derivative of `c / k` is a negative multiple of that of `k`. -/
theorem fderiv_fderiv_const_div {k : ℂ → ℝ} {z : ℂ} {c : ℝ} (hk : ContDiffAt ℝ 2 k z)
    (h : k z ≠ 0) (h0 : fderiv ℝ k z = 0) :
    fderiv ℝ (fderiv ℝ fun y => c / k y) z = (-c / k z ^ 2) • fderiv ℝ (fderiv ℝ k) z := by
  have hev : ∀ᶠ y in 𝓝 z, k y ≠ 0 ∧ DifferentiableAt ℝ k y :=
    Eventually.and (hk.continuousAt.eventually_ne h)
      ((hk.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num))
  have he : fderiv ℝ (fun y => c / k y) =ᶠ[𝓝 z] fun y => (-c / k y ^ 2) • fderiv ℝ k y := by
    filter_upwards [hev] with y ⟨hy, hd⟩
    have h' : HasFDerivAt (fun y => c / k y) ((-c / k y ^ 2) • fderiv ℝ k y) y :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => c / t) y
        (((hasDerivAt_const (k y) c).div (hasDerivAt_id (k y)) hy).congr_deriv (by simp))
        hd.hasFDerivAt
    exact h'.fderiv
  have hD : DifferentiableAt ℝ (fderiv ℝ k) z :=
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφ : DifferentiableAt ℝ (fun y => -c / k y ^ 2) z := by
    simp only [div_eq_mul_inv]
    exact (((hk.differentiableAt (by norm_num)).fun_pow 2).fun_inv
      (pow_ne_zero 2 h)).const_mul (-c)
  rw [he.fderiv_eq, fderiv_fun_smul hφ hD, h0]
  ext u v
  simp

namespace Straightening

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {n : ℤ} (P : Straightening T n) {q : ℂ × ℂ}

/-- The height of the standard tube over the shrunk second coordinate is close to `1`. -/
theorem four_fifths_lt_inv_sqrt {b : ℂ} (hb : ‖b‖ < 1) :
    4 / 5 < (√(1 + ‖P.width • b‖ ^ 2))⁻¹ := by
  have hx : ‖P.width • b‖ ≤ 1 / 2 := (P.norm_width_smul_le hb).trans P.width_le
  rw [lt_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_lt' (by norm_num)]
  nlinarith [norm_nonneg (P.width • b)]

/-- At depth at most a quarter the copy is less than a third of the way out. -/
theorem norm_toBall_lt_third (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1)
    (hA : depth P.scale ‖q.1‖ ≤ 1 / 4) : ‖P.toBall q‖ < 1 / 3 := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq := P.fst_ne_zero (hA.trans_lt (by norm_num))
  by_cases hlt : ‖q.1‖ < P.radius
  · have hr1 := hlt.trans P.radius_lt
    obtain ⟨h1, h2, h3⟩ := P.norm_spun hq hr1 hb
    have hd := P.scale_lt_norm_disc_spun (hA.trans_lt (by norm_num)) hr1 hb
    by_contra hge
    rw [not_lt] at hge
    simp only [toBall, if_pos hlt, norm_inversion hs.le] at hge
    rw [le_div_iff₀ (hs.trans hd)] at hge
    set y := toR4.symm (P.disc (spun P.scale P.width n q)) with hy
    have hys : ‖toR4 y‖ ^ 2 ≤ (3 * P.scale) ^ 2 := by
      rw [hy, toR4.apply_symm_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    rw [norm_toR4_sq] at hys
    have hy1 : ‖y.1‖ ≤ 3 * P.scale := by nlinarith [norm_nonneg y.1, norm_nonneg y.2]
    have hy2 : ‖y.2‖ ≤ 3 * P.scale := by nlinarith [norm_nonneg y.1, norm_nonneg y.2]
    have hw : 3 * P.scale ≤ P.width := by linarith [P.mul_scale]
    have he : spun P.scale P.width n q = y := P.injOn_disc (P.spun_mem hq hr1 hb)
      ⟨mem_closedBall_zero_iff.2 (by linarith [P.width_le]),
        mem_closedBall_zero_iff.2 (hy2.trans hw)⟩
      (by rw [P.disc_centre y.1 y.2 (hy1.trans hw) (hy2.trans hw), hy, toR4.apply_symm_apply])
    rw [← he, h1, div_le_iff₀ (depth_pos hs hs1 hr)] at hy1
    nlinarith
  · have hL := P.depth_lt hr (not_lt.1 hlt)
    rw [P.norm_toBall hr hb hq hL]
    linarith

/-- Between depth a quarter and `1` the copy is on the cone over the standard tube. -/
theorem toBall_eq_rounded (hA : depth P.scale ‖q.1‖ < 1) (hB : 1 / 4 < depth P.scale ‖q.1‖)
    (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1) :
    P.toBall q = (depth P.scale ‖q.1‖ * (√(1 + ‖P.width • q.2‖ ^ 2))⁻¹) •
      (Knot.SphereTube.tube n 0 (Complex.arg q.1, P.width • q.2) :
        EuclideanSpace ℝ (Fin 4)) := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq := P.fst_ne_zero hA
  obtain ⟨-, h⟩ := P.toBall_eq_tube hA hB hr hb
  rw [h, norm_core_fst hs hs1 _ hr, sub_sub_cancel, rounding_of_le _ hA.le]
  congr 4
  exact arg_div_norm_smul hq (sub_pos.2 (rounding_depth_lt hs hs1 _ hq hr))

/-- Along a copy of the core the map into the ball is smooth and immersive. -/
theorem contDiffAt_toBall_copy (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {w b : ℂ} (hA : depth P.scale ‖w‖ < 1) (hr : ‖w‖ < 2) (hb : ‖b‖ < 1) :
    ContDiffAt ℝ ∞ (fun y => P.toBall (y, b)) w ∧
      Injective (fderiv ℝ (fun y => P.toBall (y, b)) w) := by
  obtain ⟨hc, hd, -, -⟩ := P.toBall_spec hT (q := (w, b)) hA hr hb
  have h : HasFDerivAt (fun y => P.toBall (y, b))
      ((fderiv ℝ P.toBall (w, b)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) w :=
    HasFDerivAt.comp (g := P.toBall) w (hc.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) w b)
  refine ⟨hc.comp w (contDiffAt_id.prodMk contDiffAt_const), ?_⟩
  rw [h.fderiv]
  exact hd.1.comp LinearMap.inl_injective

/-- **The critical points of the distance.**  On a copy of the core following ribbon copies of
the disc the squared distance from the centre is, where critical, non-degenerate and negative on
some vector. -/
theorem injective_and_exists_neg_of_fderiv_eq_zero {b : ℂ}
    (hrib : ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt (fun y => P.disc (tilt P.width n b y)) z)
    {w : ℂ} (hA : depth P.scale ‖w‖ < 1) (hr : ‖w‖ < 2) (hb : ‖b‖ < 1)
    (h0 : fderiv ℝ (fun y => ‖P.toBall (y, b)‖ ^ 2) w = 0) :
    Injective (fderiv ℝ (fderiv ℝ fun y => ‖P.toBall (y, b)‖ ^ 2) w) ∧
      ∃ v, fderiv ℝ (fderiv ℝ fun y => ‖P.toBall (y, b)‖ ^ 2) w v v < 0 := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hw : w ≠ 0 := P.fst_ne_zero (q := (w, b)) hA
  have hdc : Continuous fun y : ℂ => depth P.scale ‖y‖ :=
    (contDiff_depth P.scale).continuous.comp continuous_norm
  rcases lt_or_ge (depth P.scale ‖w‖) (P.scale / P.top) with hL | hL
  · -- at the depths of the rim the distance is the depth
    exfalso
    have he : (fun y => ‖P.toBall (y, b)‖ ^ 2) =ᶠ[𝓝 w] fun y => depth P.scale ‖y‖ ^ 2 := by
      filter_upwards [hdc.continuousAt.eventually_lt continuousAt_const hL,
        continuous_norm.continuousAt.eventually_lt continuousAt_const hr,
        isOpen_ne.mem_nhds hw] with y hy hy2 hy0
      rw [P.norm_toBall (q := (y, b)) hy2 hb hy0 hy]
    rw [he.fderiv_eq] at h0
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_depth hs hs1 hr
    have hn : DifferentiableAt ℝ (fun y : ℂ => ‖y‖) w := differentiableAt_id.norm ℝ hw
    have h : HasFDerivAt (fun y : ℂ => depth P.scale ‖y‖ ^ 2)
        ((2 * depth P.scale ‖w‖ * c) • fderiv ℝ (fun y : ℂ => ‖y‖) w) w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun r => depth P.scale r ^ 2) w
        ((hcd.fun_pow 2).congr_deriv (by simp)) hn.hasFDerivAt
    have h' := DFunLike.congr_fun (h.fderiv.symm.trans h0) w
    simp [hn.fderiv_norm_self, (depth_pos hs hs1 hr).ne', hc.ne, hw] at h'
  have hlt : ‖w‖ < P.radius := lt_of_not_ge fun h => (P.depth_lt hr h).not_ge hL
  have hr1 := hlt.trans P.radius_lt
  -- the parameter of the tilted copy
  set σ : ℂ → ℂ := fun y => (P.scale / depth P.scale ‖y‖ / ‖y‖) • y
  obtain ⟨h1, h2, -⟩ := P.norm_spun (q := (w, b)) hw hr1 hb
  have hσ1 : ‖σ w‖ < 1 := h1.trans_lt h2
  have hσ0 : σ w ≠ 0 := norm_ne_zero_iff.1
    (h1.trans_ne (div_pos hs (depth_pos hs hs1 hr)).ne')
  have hsp0 := contDiffAt_spun hs hs1 P.width n (q := (w, 0)) hw hr
  have hin : ContDiffAt ℝ ∞ (fun y : ℂ => (y, (0 : ℂ))) w := contDiffAt_id.prodMk contDiffAt_const
  have hσ : ContDiffAt ℝ ∞ σ w :=
    ContDiffAt.comp (g := Prod.fst) w contDiffAt_fst
      (ContDiffAt.comp (g := spun P.scale P.width n) w hsp0 hin)
  have hσi : Injective (fderiv ℝ σ w) := by
    have h : HasFDerivAt (fun y => spun P.scale P.width n (y, 0))
        ((fderiv ℝ (spun P.scale P.width n) (w, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) w :=
      HasFDerivAt.comp (g := spun P.scale P.width n) w
        (hsp0.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) w 0)
    have h' : HasFDerivAt (fun y => spun P.scale P.width n (y, 0))
        ((ContinuousLinearMap.inl ℝ ℂ ℂ).comp (fderiv ℝ σ w)) w := by
      refine ((ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.comp w
        (hσ.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp [spun, σ]
    intro u u' huu
    refine LinearMap.inl_injective (R := ℝ) (M₂ := ℂ)
      ((bijective_fderiv_spun hs hs1 P.width_pos n (q := (w, 0)) hw hr).1 ?_)
    have e := DFunLike.congr_fun (h.unique h') u
    have e' := DFunLike.congr_fun (h.unique h') u'
    simp only [ContinuousLinearMap.comp_apply, huu] at e e'
    exact e.trans e'.symm
  have hσb : Bijective (fderiv ℝ σ w) :=
    ⟨hσi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ σ w).toLinearMap)).1 hσi⟩
  set d : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => P.disc (tilt P.width n b z)
  have hd : ContDiffAt ℝ ∞ d (σ w) := P.contDiff_disc.contDiffAt.comp (σ w)
    ((contDiffAt_tilt n b (p := (P.width, σ w)) hσ0).comp (σ w)
      (contDiffAt_const.prodMk contDiffAt_id))
  have hk : IsRibbonAt (d ∘ σ) w :=
    (hrib _ hσ0 hσ1).comp (hd.of_le (WithTop.coe_le_coe.2 _root_.le_top))
      (hσ.of_le (WithTop.coe_le_coe.2 _root_.le_top)) hσb
  -- the distance is the inverted one
  set k : ℂ → ℝ := fun y => ‖(d ∘ σ) y‖ ^ 2
  have hkc : ContDiffAt ℝ 2 k w := ((hd.comp w hσ).norm_sq ℝ).of_le
    (WithTop.coe_le_coe.2 _root_.le_top)
  have hk0 : k w ≠ 0 := pow_ne_zero 2
    (hs.trans (P.scale_lt_norm_disc_spun (q := (w, b)) hA hr1 hb)).ne'
  have he : (fun y => ‖P.toBall (y, b)‖ ^ 2) =ᶠ[𝓝 w] fun y => P.scale ^ 2 / k y := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hlt] with y hy
    simp only [toBall, if_pos hy, norm_inversion hs.le, div_pow]
    rfl
  have hk1 : fderiv ℝ k w = 0 := by
    have h : HasFDerivAt (fun y => P.scale ^ 2 / k y)
        ((-P.scale ^ 2 / k w ^ 2) • fderiv ℝ k w) w :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => P.scale ^ 2 / t) w
        (((hasDerivAt_const (k w) _).div (hasDerivAt_id (k w)) hk0).congr_deriv (by simp))
        (hkc.differentiableAt (by norm_num)).hasFDerivAt
    rw [he.fderiv_eq, h.fderiv, smul_eq_zero] at h0
    exact h0.resolve_left (div_ne_zero (by simp [hs.ne']) (pow_ne_zero 2 hk0))
  obtain ⟨hi, v, hv⟩ := hk hk1
  have hc : -P.scale ^ 2 / k w ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  rw [he.fderiv.fderiv_eq, fderiv_fderiv_const_div hkc hk0 hk1]
  refine ⟨fun u u' huu => hi (smul_right_injective _ hc.ne huu), v, ?_⟩
  simp only [smul_apply, smul_eq_mul]
  exact mul_neg_of_neg_of_pos hc hv

end Straightening

end Kirby.ExoticTrace

end
