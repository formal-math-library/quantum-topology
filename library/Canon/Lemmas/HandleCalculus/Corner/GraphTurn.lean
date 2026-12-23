/-
The half plane turned slowly onto the smoothed sector.
-/
import Canon.Lemmas.HandleCalculus.Corner.Graph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The half plane turned onto the smoothed sector

`graphTurn ε a` turns the half plane rigidly below the scale `ε`, closes it linearly to the sector
`[4π/3, 2π]` above the scale `ε · exp graphSlowness` and rests far beyond `exp a`.  It is a
diffeomorphism of the plane; up to the radius `exp a` its image of the half plane is the region
above the scaled `graphFun` in upright coordinates.

## Main definitions and results

* `HandleCalculus.closeFamily`: the closing up to the radius `exp a`.
* `HandleCalculus.graphTurn`, `HandleCalculus.graphTurnDiffeo`: the turn.
* `HandleCalculus.sharpenFamily`: the bending which takes the region to the sector; it rests
  outside the radius `ε · exp graphSlowness`.
* `HandleCalculus.bendPlane_sharpenFamily_mem_iff`: its image.
* `HandleCalculus.upright_graphTurn_line`: the image of the line.
-/

open Set Function Real Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace HandleCalculus

variable {ε a : ℝ}

/-- The closing of the half plane to the sector `2`, up to the radius `exp a`. -/
def closeFamily (a : ℝ) : AngleFamily :=
  AngleFamily.ofProfile (isProfile_sectorProfile 2) a

theorem closeFamily_apply {s θ : ℝ} (hs : s ≤ a) (hθ : θ ∈ Icc 0 π) :
    closeFamily a (s, θ) = 4 * π / 3 + 2 * θ / 3 := by
  rw [closeFamily, AngleFamily.ofProfile_of_le _ hs, sectorProfile_eq 2 hθ]
  norm_num
  ring

theorem bendPlane_closeFamily_polar {r θ : ℝ} (hr : 0 ≤ r) (hra : r ≤ Real.exp a)
    (hθ : θ ∈ Icc 0 π) :
    (closeFamily a).bendPlane (Trisection.polar r θ) =
      Trisection.polar r (4 * π / 3 + 2 * θ / 3) := by
  rw [AngleFamily.bendPlane_polar _ hr]
  rcases hr.eq_or_lt with rfl | hr'
  · ext i; fin_cases i <;> simp [Trisection.polar]
  · rw [closeFamily_apply ((Real.log_le_iff_le_exp hr').2 hra) hθ]

theorem mem_arcCone_zero_pi {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ arcCone 0 π ↔ 0 ≤ w 1 := by
  rw [show π = π - 0 by ring, mem_arcCone_symm_iff le_rfl (by positivity)]
  simp

/-- Up to the radius `exp a` the half plane is what closes to the sector. -/
theorem bendPlane_closeFamily_mem_iff {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ Real.exp a) :
    (closeFamily a).bendPlane w ∈ Trisection.sector 2 ↔ 0 ≤ w 1 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · refine iff_of_true ⟨0, 4 * π / 3, le_rfl, by norm_num; linarith [Real.pi_pos],
      by norm_num; linarith [Real.pi_pos], ?_⟩
      le_rfl
    rw [norm_eq_zero.1 (show ‖(closeFamily a).bendPlane 0‖ = 0 by
      rw [AngleFamily.norm_bendPlane, norm_zero])]
    ext i; fin_cases i <;> simp [Trisection.polar]
  have hs : Real.log ‖w‖ ≤ a := (Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)).2 hw
  rw [← mem_arcCone_zero_pi, sector_eq_arcCone, bendPlane_mem_arcCone
    (a := 0) (b := π) ?_ ?_]
  · rw [closeFamily_apply hs ⟨le_rfl, Real.pi_pos.le⟩]; norm_num; ring
  · rw [closeFamily_apply hs ⟨Real.pi_pos.le, le_rfl⟩]; norm_num; ring

/-- The turn of the half plane onto the smoothed sector. -/
def graphTurn (ε a : ℝ) : AngleFamily where
  toFun p := p.2 + (1 - Real.smoothTransition ((p.1 - Real.log ε) / graphSlowness)) * (7 * π / 6) +
    Real.smoothTransition ((p.1 - Real.log ε) / graphSlowness) *
      (1 - Real.smoothTransition (p.1 - a)) * (sectorProfile 2 p.2 - p.2)
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        Real.smoothTransition ((p.1 - Real.log ε) / graphSlowness) :=
      Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)
    exact (contDiff_snd.add ((contDiff_const.sub h1).mul contDiff_const)).add
      ((h1.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_fst.sub contDiff_const)))).mul
        (((isProfile_sectorProfile 2).contDiff.comp contDiff_snd).sub contDiff_snd))
  deriv_pos s θ := by
    set l := Real.smoothTransition ((s - Real.log ε) / graphSlowness)
    set m := Real.smoothTransition (s - a)
    have hψ := isProfile_sectorProfile 2
    have hd : HasDerivAt
        (fun x => x + (1 - l) * (7 * π / 6) + l * (1 - m) * (sectorProfile 2 x - x))
        (1 + l * (1 - m) * (deriv (sectorProfile 2) θ - 1)) θ :=
      ((hasDerivAt_id θ).add_const _).add
        (((hψ.contDiff.differentiable (by simp) θ).hasDerivAt.sub (hasDerivAt_id θ)).const_mul _)
    rw [hd.deriv]
    have hl0 := Real.smoothTransition.nonneg ((s - Real.log ε) / graphSlowness)
    have hl1 := Real.smoothTransition.le_one ((s - Real.log ε) / graphSlowness)
    have hm0 := Real.smoothTransition.nonneg (s - a)
    have hm1 := Real.smoothTransition.le_one (s - a)
    have hle : l * (1 - m) ≤ 1 := mul_le_one₀ hl1 (sub_nonneg.2 hm1) (sub_le_self 1 hm0)
    rcases hle.lt_or_eq with h | h
    · nlinarith [mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hm1)) (hψ.deriv_pos θ).le]
    · rw [h]; linarith [hψ.deriv_pos θ]
  periodic s θ := by simp only [(isProfile_sectorProfile 2).periodic]; ring
  eventually_id := ⟨max (Real.log ε + graphSlowness) (a + 1), fun s hs θ => by
    have h1 : Real.smoothTransition ((s - Real.log ε) / graphSlowness) = 1 :=
      Real.smoothTransition.one_of_one_le
        ((one_le_div graphSlowness_pos).2 (by linarith [(max_le_iff.1 hs).1]))
    have h2 : Real.smoothTransition (s - a) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [(max_le_iff.1 hs).2])
    simp [h1, h2]⟩

theorem graphTurn_of_le {s : ℝ} (hs : s ≤ Real.log ε) (θ : ℝ) :
    graphTurn ε a (s, θ) = θ + 7 * π / 6 := by
  simp [graphTurn, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) graphSlowness_pos.le)]

theorem graphTurn_of_ge {s : ℝ} (hs : Real.log ε + graphSlowness ≤ s) (θ : ℝ) :
    graphTurn ε a (s, θ) = closeFamily a (s, θ) := by
  simp [graphTurn, closeFamily, AngleFamily.ofProfile, Real.smoothTransition.one_of_one_le
    ((one_le_div graphSlowness_pos).2 (by linarith : graphSlowness ≤ s - Real.log ε))]

/-- The ends of the half turn go to the two rays. -/
theorem graphTurn_ends {s : ℝ} (hs : s ≤ a) :
    graphTurn ε a (s, 0) = rayAngle (s - Real.log ε) + 7 * π / 6 ∧
      graphTurn ε a (s, π) = π - rayAngle (s - Real.log ε) + 7 * π / 6 := by
  have hm : Real.smoothTransition (s - a) = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)
  have h0 := sectorProfile_eq 2 (θ := 0) ⟨le_rfl, Real.pi_pos.le⟩
  have h1 := sectorProfile_eq 2 (θ := π) ⟨Real.pi_pos.le, le_rfl⟩
  norm_num at h0 h1
  constructor <;> simp only [graphTurn, hm, h0, h1, rayAngle] <;> ring

/-- The bending which takes the smoothed sector to the sector. -/
def sharpenFamily (ε a : ℝ) : AngleFamily :=
  (graphTurn ε a).symm.trans (closeFamily a)

theorem bendPlane_sharpenFamily_graphTurn (w : EuclideanSpace ℝ (Fin 2)) :
    (sharpenFamily ε a).bendPlane ((graphTurn ε a).bendPlane w) =
      (closeFamily a).bendPlane w := by
  rw [sharpenFamily, ← AngleFamily.bendPlane_bendPlane, AngleFamily.symm_bendPlane_bendPlane]

theorem sharpenFamily_of_ge {s : ℝ} (hs : Real.log ε + graphSlowness ≤ s) (θ : ℝ) :
    sharpenFamily ε a (s, θ) = θ := by
  show closeFamily a (s, (graphTurn ε a).symm (s, θ)) = θ
  rw [← graphTurn_of_ge hs, AngleFamily.apply_symm_apply]

/-- The bending rests outside a small disc. -/
theorem bendPlane_sharpenFamily_eq_self (hε : 0 < ε) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ε * Real.exp graphSlowness ≤ ‖w‖) : (sharpenFamily ε a).bendPlane w = w := by
  obtain ⟨θ, -, e⟩ := exists_eq_polar w 0
  have hn : 0 < ‖w‖ := (by positivity : 0 < ε * Real.exp graphSlowness).trans_le hw
  rw [e, AngleFamily.bendPlane_polar _ (norm_nonneg w), sharpenFamily_of_ge]
  rw [Real.le_log_iff_exp_le hn, Real.exp_add, Real.exp_log hε]
  exact hw

theorem mem_arcCone_smul_iff {t b c : ℝ} (ht : 0 < t) {w : EuclideanSpace ℝ (Fin 2)} :
    t • w ∈ arcCone b c ↔ w ∈ arcCone b c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, θ, hr, h1, h2, e⟩
    exact ⟨t⁻¹ * r, θ, by positivity, h1, h2, by rw [← smul_polar, ← e, inv_smul_smul₀ ht.ne']⟩
  · rintro ⟨r, θ, hr, h1, h2, rfl⟩
    exact ⟨t * r, θ, by positivity, h1, h2, smul_polar t r θ⟩

/-- **The bending takes the region above the scaled graph to the sector.** -/
theorem bendPlane_sharpenFamily_mem_iff (hε : 0 < ε) (ha : Real.log ε + graphSlowness ≤ a)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (sharpenFamily ε a).bendPlane w ∈ Trisection.sector 2 ↔
      ε * graphFun (upright 2 w 0 / ε) ≤ upright 2 w 1 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · refine iff_of_true ⟨0, 4 * π / 3, le_rfl, by norm_num; linarith [Real.pi_pos],
      by norm_num; linarith [Real.pi_pos], ?_⟩
      (by rw [show upright 2 0 = 0 by simp [upright]]; simp [graphFun_zero])
    rw [norm_eq_zero.1 (show ‖(sharpenFamily ε a).bendPlane 0‖ = 0 by
      rw [AngleFamily.norm_bendPlane, norm_zero])]
    ext i; fin_cases i <;> simp [Trisection.polar]
  have hπ := Real.pi_pos
  set s := Real.log ‖w‖ with hs
  have hup : uprightAngle 2 = -(7 * π / 6) := by simp [uprightAngle]; ring
  have hends : sharpenFamily ε a (s, rayAngle (s - Real.log ε) + 7 * π / 6) = 4 * π / 3 ∧
      sharpenFamily ε a (s, π - rayAngle (s - Real.log ε) + 7 * π / 6) = 2 * π := by
    rcases le_or_gt s a with h | h
    · rw [← (graphTurn_ends h).1, ← (graphTurn_ends h).2]
      simp only [sharpenFamily, AngleFamily.trans_apply, AngleFamily.symm_apply_apply]
      rw [closeFamily_apply h ⟨le_rfl, hπ.le⟩, closeFamily_apply h ⟨hπ.le, le_rfl⟩]
      constructor <;> ring
    · rw [sharpenFamily_of_ge (by linarith), sharpenFamily_of_ge (by linarith),
        rayAngle_of_ge (by linarith)]
      constructor <;> ring
  have hn : ‖ε⁻¹ • upright 2 w‖ = ‖w‖ / ε := by
    rw [norm_smul, norm_upright, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hlog : Real.log ‖ε⁻¹ • upright 2 w‖ = s - Real.log ε := by
    rw [hn, Real.log_div (norm_ne_zero_iff.2 hw0) hε.ne']
  have key := mem_arcCone_rayAngle_iff (ε⁻¹ • upright 2 w)
  rw [hlog, mem_arcCone_smul_iff (inv_pos.2 hε)] at key
  rw [sector_eq_arcCone, bendPlane_mem_arcCone (hends.1.trans (by norm_num; ring))
    (hends.2.trans (by norm_num)), ← upright_mem_arcCone 2, hup]
  simp only [add_neg_cancel_right]
  rw [key, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_eq_div,
    inv_mul_eq_div, le_div_iff₀' hε]

/-- The turn is smooth: near the origin it is a rotation. -/
theorem contDiff_bendPlane_of_rotation {P : AngleFamily} {s₀ c : ℝ}
    (h : ∀ s ≤ s₀, ∀ θ, P (s, θ) = θ + c) : ContDiff ℝ ∞ P.bendPlane := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · have hlin : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
        planeEquiv (Complex.exp ((c : ℂ) * Complex.I) * planeEquiv.symm w) :=
      planeEquiv.contDiff.comp (contDiff_const.mul planeEquiv.symm.contDiff)
    refine hlin.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp_pos s₀)]
      with v hv
    rw [mem_ball_zero_iff] at hv
    obtain ⟨θ, -, e⟩ := exists_eq_polar v 0
    rw [e, P.bendPlane_polar (norm_nonneg v), ← planeEquiv_exp, ← planeEquiv_exp,
      LinearIsometryEquiv.symm_apply_apply]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [h _ ((Real.log_le_iff_le_exp (norm_pos_iff.2 hv0)).2 hv.le), Complex.ofReal_add, add_mul,
      Complex.exp_add]
    congr 1
    ring
  · exact P.contDiffAt_bendPlane hw

/-- The turn as a diffeomorphism of the plane. -/
def graphTurnDiffeo (ε a : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toFun := (graphTurn ε a).bendPlane
  invFun := (graphTurn ε a).symm.bendPlane
  left_inv := (graphTurn ε a).symm_bendPlane_bendPlane
  right_inv := (graphTurn ε a).bendPlane_symm_bendPlane
  contMDiff_toFun := (contDiff_bendPlane_of_rotation (s₀ := Real.log ε) (c := 7 * π / 6)
    fun _ hs θ => graphTurn_of_le hs θ).contMDiff
  contMDiff_invFun := (contDiff_bendPlane_of_rotation (s₀ := Real.log ε) (c := -(7 * π / 6))
    fun s hs θ => ((graphTurn ε a).bijective s).1 (by
      show graphTurn ε a (s, (graphTurn ε a).symm (s, θ)) = graphTurn ε a (s, θ + -(7 * π / 6))
      rw [AngleFamily.apply_symm_apply, graphTurn_of_le hs, neg_add_cancel_right])).contMDiff

@[simp] theorem coe_graphTurnDiffeo (ε a : ℝ) :
    ⇑(graphTurnDiffeo ε a) = (graphTurn ε a).bendPlane := rfl

/-- The turned line lies on the graph, its positive half on the right. -/
theorem upright_graphTurn_line (hε : 0 < ε) {x : ℝ} (hx : |x| ≤ Real.exp a) :
    let U := upright 2 ((graphTurn ε a).bendPlane !₂[x, 0])
    (0 < U 0 ↔ 0 < x) ∧ (U 0 = 0 ↔ x = 0) ∧ ε * graphFun (U 0 / ε) = U 1 := by
  intro U
  have hπ := Real.pi_pos
  rcases eq_or_ne x 0 with rfl | hx0
  · have h0 : U = 0 := by
      have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp
      exact norm_eq_zero.1 (by
        simp only [U, norm_upright, AngleFamily.norm_bendPlane, hz, norm_zero])
    simp [h0, graphFun_zero]
  have hs : Real.log |x| ≤ a := (Real.log_le_iff_le_exp (abs_pos.2 hx0)).2 hx
  set A := rayAngle (Real.log |x| - Real.log ε) with hA
  obtain ⟨hA0, hA1⟩ := rayAngle_mem (Real.log |x| - Real.log ε)
  have hcos := cos_rayAngle_pos (Real.log |x| - Real.log ε)
  rw [← hA] at hA0 hA1 hcos
  have hU : U 0 = x * cos A ∧ U 1 = |x| * sin A := by
    obtain ⟨h0, h1⟩ := graphTurn_ends (ε := ε) hs
    have hup : uprightAngle 2 = -(7 * π / 6) := by simp [uprightAngle]; ring
    rcases hx0.lt_or_gt with hneg | hpos
    · have e : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = Trisection.polar |x| π := by
        ext i; fin_cases i <;> simp [Trisection.polar, abs_of_neg hneg]
      simp only [U]
      rw [e, AngleFamily.bendPlane_polar _ (abs_nonneg x), h1, upright_polar, hup, ← hA,
        add_neg_cancel_right]
      simp [Trisection.polar, abs_of_neg hneg]
    · have e : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = Trisection.polar |x| 0 := by
        ext i; fin_cases i <;> simp [Trisection.polar, abs_of_pos hpos]
      simp only [U]
      rw [e, AngleFamily.bendPlane_polar _ (abs_nonneg x), h0, upright_polar, hup, ← hA,
        add_neg_cancel_right]
      simp [Trisection.polar, abs_of_pos hpos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hU.1, mul_pos_iff_of_pos_right hcos]
  · simp [hU.1, hcos.ne']
  · have hlog : rayLogInv (Real.log |U 0 / ε|) = Real.log |x| - Real.log ε := by
      rw [← rayLogInv_rayLog (Real.log |x| - Real.log ε), rayLog, ← hA, hU.1, abs_div, abs_mul,
        abs_of_pos hcos, abs_of_pos hε, Real.log_div (by positivity) hε.ne',
        Real.log_mul (abs_ne_zero.2 hx0) hcos.ne']
      congr 1
      ring
    rw [graphFun, hlog, ← hA, hU.1, hU.2, abs_div, abs_mul, abs_of_pos hcos, abs_of_pos hε,
      Real.tan_eq_sin_div_cos]
    field_simp

end HandleCalculus

end
