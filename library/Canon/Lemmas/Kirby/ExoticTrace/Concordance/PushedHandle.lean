/-
A handle along a slice knot, pushed into the 0-handle and the handle of the unknot.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.BallPart
import Canon.Lemmas.Knot.TubeScale

/-!
# The pushed handle

For a straightening of a tube of framing `n` the domain of a handle chart is covered by a part
`A`, mapped into the open four-ball, and a part `B`, mapped into the domain of a handle chart of a
thinned standard `n`-twisted tube of the great circle.  The two maps fit together, outside the
unit disc the first is the cone over the tube shrunk by a factor `s`, and the image lies outside
the ball of radius `s` otherwise.  The second map keeps the second coordinate.

## Main results

* `Kirby.ExoticTrace.Straightening.exists_pushedHandle`: the pushed handle.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The inner coordinates of the first factor lie at distance `2` less the rounded depth. -/
theorem norm_core_fst {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (δ : ℝ) {q : ℂ × ℂ}
    (hq2 : ‖q.1‖ < 2) :
    ‖(core s δ q).1‖ = 2 - rounding (depth s ‖q.1‖) (δ • q.2) := by
  rcases eq_or_ne q.1 0 with h | h
  · rw [core_of_le s δ (by simp [h]), h, norm_zero, depth_of_le s (by norm_num),
      rounding_of_ge _ (by norm_num), sub_zero, sub_self]
  · refine norm_div_norm_smul h (sub_nonneg.2 ((rounding_le _ (depth_pos hs hs1 hq2).le).trans ?_))
    have h0 := strictAntiOn_depth hs hs1 (show (0 : ℝ) ∈ Iio (2 : ℝ) by simp) hq2
      (norm_pos_iff.2 h)
    rw [depth_of_le s (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at h0
    linarith

/-- Off the axis the rounded depth is less than `2`. -/
theorem rounding_depth_lt {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (δ : ℝ) {q : ℂ × ℂ}
    (hq : q.1 ≠ 0) (hq2 : ‖q.1‖ < 2) : rounding (depth s ‖q.1‖) (δ • q.2) < 2 := by
  have h := strictAntiOn_depth hs hs1 (show (0 : ℝ) ∈ Iio (2 : ℝ) by simp) hq2 (norm_pos_iff.2 hq)
  rw [depth_of_le s (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at h
  linarith [rounding_le (δ • q.2) (depth_pos hs hs1 hq2).le]

namespace Straightening

variable {T : Knot.Tube K} {n : ℤ} (P : Straightening T n) {q : ℂ × ℂ}

/-- The shrunk second coordinate is at most the width. -/
theorem norm_width_smul_le {b : ℂ} (hb : ‖b‖ < 1) : ‖P.width • b‖ ≤ P.width := by
  rw [norm_smul, Real.norm_of_nonneg P.width_pos.le]
  exact mul_le_of_le_one_right P.width_pos.le hb.le

/-- The inner coordinates are smooth with bijective differential and stay in the chart. -/
theorem core_spec (hB : 1 / 4 < depth P.scale ‖q.1‖) (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1) :
    ContDiffAt ℝ ∞ (core P.scale P.width) q ∧
      Bijective (fderiv ℝ (core P.scale P.width) q) ∧
      core P.scale P.width q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1 ∧ ‖q.1‖ < 1 ∧
      (1 < ‖(core P.scale P.width q).1‖ → P.scale ≤ 2 - ‖(core P.scale P.width q).1‖) := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hbδ : ‖P.width • q.2‖ < 1 := (P.norm_width_smul_le hb).trans_lt (by linarith [P.width_le])
  have hJ := half_le_rounding (depth_pos hs hs1 hr).le hbδ.le
  refine ⟨contDiffAt_core _ _ q, bijective_fderiv_core hs hs1 P.width_pos hr,
    ⟨mem_ball_zero_iff.2 (by rw [norm_core_fst hs hs1 _ hr]; linarith),
      mem_ball_zero_iff.2 hbδ⟩, ?_, fun _ => ?_⟩
  · by_contra h
    rw [depth_of_ge _ (not_lt.1 h)] at hB
    nlinarith [norm_nonneg q.1, P.mul_scale, P.width_le]
  · rw [norm_core_fst hs hs1 _ hr]
    linarith [P.mul_scale, P.width_le]

/-- The inner coordinates are injective. -/
theorem injOn_core : InjOn (core P.scale P.width)
    ({q | 1 / 4 < depth P.scale ‖q.1‖} ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1) := by
  rintro q ⟨-, hr, -⟩ p ⟨-, hr', -⟩ he
  rw [mem_ball_zero_iff] at hr hr'
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hb : q.2 = p.2 := smul_right_injective ℂ P.width_pos.ne' (congrArg Prod.snd he)
  have hn := congrArg (fun x : ℂ × ℂ => ‖x.1‖) he
  rw [norm_core_fst hs hs1 _ hr, norm_core_fst hs hs1 _ hr', hb, sub_right_inj] at hn
  have hrr : ‖q.1‖ = ‖p.1‖ := (strictAntiOn_depth hs hs1).injOn hr hr'
    ((strictMonoOn_rounding _).injOn (depth_pos hs hs1 hr).le (depth_pos hs hs1 hr').le hn)
  refine Prod.ext ?_ hb
  rcases eq_or_ne q.1 0 with h | h
  · rw [h, eq_comm, ← norm_eq_zero, ← hrr, h, norm_zero]
  · exact eq_of_div_norm_smul h (sub_pos.2 (rounding_depth_lt hs hs1 _ h hr)).ne'
      (by rw [hrr, hb]) hrr (congrArg Prod.fst he)

/-- On the overlap the map into the ball is the cone over the standard tube. -/
theorem toBall_eq_tube (hA : depth P.scale ‖q.1‖ < 1) (hB : 1 / 4 < depth P.scale ‖q.1‖)
    (hr : ‖q.1‖ < 2) (hb : ‖q.2‖ < 1) :
    1 < ‖(core P.scale P.width q).1‖ ∧
      P.toBall q = (2 - ‖(core P.scale P.width q).1‖) •
        (Knot.SphereTube.tube n 0 (Complex.arg (core P.scale P.width q).1,
          (core P.scale P.width q).2) : EuclideanSpace ℝ (Fin 4)) := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq := P.fst_ne_zero hA
  have hlt : ‖q.1‖ < P.radius := lt_of_not_ge fun h => by
    linarith [P.depth_lt hr h, P.scale_div_top_le]
  obtain ⟨h1, h2, h3⟩ := P.norm_spun hq (hlt.trans P.radius_lt) hb
  have hρε : P.scale / depth P.scale ‖q.1‖ ≤ P.width := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [P.mul_scale]
  have hnorm : ‖(core P.scale P.width q).1‖ =
      2 - depth P.scale ‖q.1‖ * (√(1 + ‖P.width • q.2‖ ^ 2))⁻¹ := by
    rw [norm_core_fst hs hs1 _ hr, rounding_of_le _ hA.le]
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    nlinarith [(inv_sqrt_mem (P.width • q.2)).1, (inv_sqrt_mem (P.width • q.2)).2]
  · simp only [toBall, if_pos hlt]
    rw [P.disc_centre _ _ (h1 ▸ hρε) (h3.trans (mul_le_of_le_one_right P.width_pos.le h2.le)),
      inversion_toR4_spun hs hs1 n hq hr, hnorm, sub_sub_cancel]
    congr 4
    exact (arg_div_norm_smul hq (sub_pos.2 (rounding_depth_lt hs hs1 _ hq hr))).symm

/-- The map into the ball meets the cone over the standard tube only on the overlap. -/
theorem depth_of_toBall_eq {q' : ℂ × ℂ} (hA : depth P.scale ‖q.1‖ < 1) (hr : ‖q.1‖ < 2)
    (hb : ‖q.2‖ < 1) (hB' : 1 / 4 < depth P.scale ‖q'.1‖) (hr' : ‖q'.1‖ < 2) (hb' : ‖q'.2‖ < 1)
    (he : P.toBall q = (2 - ‖(core P.scale P.width q').1‖) •
      (Knot.SphereTube.tube n 0 (Complex.arg (core P.scale P.width q').1,
        (core P.scale P.width q').2) : EuclideanSpace ℝ (Fin 4))) :
    1 / 4 < depth P.scale ‖q.1‖ := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq := P.fst_ne_zero hA
  have hsw := P.mul_scale
  have hw2 := P.width_le
  have hL' := depth_pos hs hs1 hr'
  have hx : ‖P.width • q'.2‖ ≤ P.width := P.norm_width_smul_le hb'
  rw [norm_core_fst hs hs1 _ hr', sub_sub_cancel,
    show (core P.scale P.width q').2 = P.width • q'.2 from rfl] at he
  generalize Complex.arg (core P.scale P.width q').1 = t at he
  set x := P.width • q'.2
  set J := rounding (depth P.scale ‖q'.1‖) x with hJdef
  set μ := (√(1 + ‖x‖ ^ 2))⁻¹ with hμdef
  obtain ⟨hμ0, hμ1⟩ : μ ∈ Ioc (0 : ℝ) 1 := inv_sqrt_mem _
  have hJ2 : depth P.scale ‖q'.1‖ / 2 ≤ J := half_le_rounding hL'.le (hx.trans (by linarith))
  have hJ : depth P.scale ‖q'.1‖ * μ ≤ J := mul_le_mul_of_nonneg_left (by
    nlinarith [Real.smoothTransition.le_one (3 - 2 * depth P.scale ‖q'.1‖)]) hL'.le
  have hJ0 : 0 < J := by linarith
  rcases lt_or_ge (depth P.scale ‖q.1‖) (P.scale / P.top) with h | h
  · have hn := congrArg norm he
    rw [P.norm_toBall hr hb hq h, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hJ0.le] at hn
    linarith [P.scale_div_top_le]
  · have hlt : ‖q.1‖ < P.radius := lt_of_not_ge fun hge => (P.depth_lt hr hge).not_ge h
    simp only [toBall, if_pos hlt] at he
    have hd := congrArg (inversion P.scale) he
    rw [inversion_inversion hs, inversion_smul P.scale (norm_eq_of_mem_sphere _),
      coe_tube_eq_toR4, smul_smul, ← map_smul, ← hμdef] at hd
    set e := Complex.exp (t * Complex.I)
    have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    set c := P.scale / J * μ with hcdef
    have hc0 : 0 < c := by positivity
    have hc4 : c < 4 * P.scale := by
      rw [hcdef, div_mul_eq_mul_div, div_lt_iff₀ hJ0]
      nlinarith [mul_lt_mul_of_pos_right hB' hμ0]
    set y : ℂ × ℂ := c • ((e, e ^ n * x) : ℂ × ℂ)
    have hy1 : ‖y.1‖ = c := by
      show ‖c • e‖ = c
      rw [norm_smul c, hne, mul_one, Real.norm_of_nonneg hc0.le]
    have hy2 : ‖y.2‖ ≤ c := by
      show ‖c • (e ^ n * x)‖ ≤ c
      rw [norm_smul c, Real.norm_of_nonneg hc0.le, norm_mul (e ^ n), norm_zpow, hne, one_zpow,
        one_mul]
      exact mul_le_of_le_one_right hc0.le (hx.trans (by linarith))
    have hcw : c ≤ P.width := by linarith
    have hq1 := hlt.trans P.radius_lt
    have hsp : spun P.scale P.width n q = y := P.injOn_disc (P.spun_mem hq hq1 hb)
      ⟨mem_closedBall_zero_iff.2 (by linarith), mem_closedBall_zero_iff.2 (hy2.trans hcw)⟩
      (hd.trans (P.disc_centre y.1 y.2 (hy1.trans_le hcw) (hy2.trans hcw)).symm)
    rw [← hsp, (P.norm_spun hq hq1 hb).1] at hy1
    rw [← hy1, div_lt_iff₀ (depth_pos hs hs1 hr)] at hc4
    nlinarith

/-- **The pushed handle.**  The part `A` of depth less than `1` goes into the ball by `toBall`,
the part `B` of depth more than `1/4` into the handle of the unknot by the rounded coordinates,
with the second coordinate stretched back. -/
theorem exists_pushedHandle (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (A B : Set (ℂ × ℂ)) (G : ℂ × ℂ → ℂ × ℂ),
      A = {q | depth P.scale ‖q.1‖ < 1} ∧ B = {q | 1 / 4 < depth P.scale ‖q.1‖} ∧
      (∀ q, G q = ((core P.scale P.width q).1, q.2)) ∧ IsOpen A ∧ IsOpen B ∧
      ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1 ⊆ A ∪ B ∧
      (∀ q ∈ A ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ P.toBall q ∧
        Bijective (fderiv ℝ P.toBall q) ∧ ‖P.toBall q‖ < 1 ∧
        (‖q.1‖ ≤ 1 → P.scale ≤ ‖P.toBall q‖)) ∧
      InjOn P.toBall (A ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ q ∈ B ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ G q ∧
        Bijective (fderiv ℝ G q) ∧ G q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1 ∧ ‖q.1‖ < 1 ∧
        (1 < ‖(G q).1‖ → P.scale ≤ 2 - ‖(G q).1‖)) ∧
      InjOn G (B ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ q ∈ A ∩ B ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1, 1 < ‖(G q).1‖ ∧
        P.toBall q = (2 - ‖(G q).1‖) • ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne' 0
          (Complex.arg (G q).1, (G q).2) : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ q ∈ A ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1,
        ∀ q' ∈ B ∩ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1,
        P.toBall q = (2 - ‖(G q').1‖) • ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne' 0
          (Complex.arg (G q').1, (G q').2) : EuclideanSpace ℝ (Fin 4)) → q ∈ B) ∧
      ∀ w b, 1 ≤ ‖w‖ → ‖w‖ < 2 → ‖b‖ < 1 → (w, b) ∈ A ∧ (w, b) ∉ B ∧
        P.toBall (w, b) =
          P.scale • ((2 - ‖w‖) • (T 0 (Complex.arg w, b) : EuclideanSpace ℝ (Fin 4))) := by
  have hw := P.width_pos
  have hdc : Continuous fun q : ℂ × ℂ => depth P.scale ‖q.1‖ :=
    (contDiff_depth P.scale).continuous.comp continuous_fst.norm
  -- the second coordinate is stretched back
  let e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 P.width⁻¹ (inv_ne_zero hw.ne')))
  have hG : ∀ q : ℂ × ℂ, e (core P.scale P.width q) = ((core P.scale P.width q).1, q.2) :=
    fun q => Prod.ext rfl (inv_smul_smul₀ hw.ne' q.2)
  have htube : ∀ (t : ℝ) (x : ℂ),
      ((Knot.SphereTube.tube n).scale P.width hw.ne' 0 (t, x) : EuclideanSpace ℝ (Fin 4)) =
        Knot.SphereTube.tube n 0 (t, P.width • x) := fun t x => by
    rw [Knot.Tube.scale_apply, Complex.real_smul]
  refine ⟨{q | depth P.scale ‖q.1‖ < 1}, {q | 1 / 4 < depth P.scale ‖q.1‖},
    e ∘ core P.scale P.width, rfl, rfl, hG, isOpen_lt hdc continuous_const,
    isOpen_lt continuous_const hdc, fun q _ => ?_,
    fun q hq => P.toBall_spec hT hq.1 (mem_ball_zero_iff.1 hq.2.1) (mem_ball_zero_iff.1 hq.2.2),
    P.injOn_toBall, fun q hq => ?_, e.injective.comp_injOn P.injOn_core,
    fun q hq => ?_, fun q hq q' hq' he => ?_, fun w b h1 h2 hb => ?_⟩
  · rcases lt_or_ge (depth P.scale ‖q.1‖) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (show (1 / 4 : ℝ) < depth P.scale ‖q.1‖ by linarith)
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      P.core_spec hq.1 (mem_ball_zero_iff.1 hq.2.1) (mem_ball_zero_iff.1 hq.2.2)
    refine ⟨e.contDiff.contDiffAt.comp q h1, ?_, ?_, h4, h5⟩
    · rw [e.comp_fderiv]
      exact e.bijective.comp h2
    · rw [comp_apply, hG]
      exact ⟨h3.1, hq.2.2⟩
  · obtain ⟨h1, h2⟩ :=
      P.toBall_eq_tube hq.1.1 hq.1.2 (mem_ball_zero_iff.1 hq.2.1) (mem_ball_zero_iff.1 hq.2.2)
    refine ⟨h1, ?_⟩
    rw [comp_apply, hG, htube]
    exact h2
  · rw [comp_apply, hG, htube] at he
    exact P.depth_of_toBall_eq hq.1 (mem_ball_zero_iff.1 hq.2.1) (mem_ball_zero_iff.1 hq.2.2)
      hq'.1 (mem_ball_zero_iff.1 hq'.2.1) (mem_ball_zero_iff.1 hq'.2.2) he
  · have hL : depth P.scale ‖w‖ = P.scale * (2 - ‖w‖) := depth_of_ge _ h1
    have hs := P.scale_pos
    have hle : P.scale * (2 - ‖w‖) ≤ P.scale := mul_le_of_le_one_right hs.le (by linarith)
    have hsw : P.scale < 1 / 16 := by linarith [P.mul_scale, P.width_le]
    exact ⟨show depth P.scale ‖w‖ < 1 by linarith,
      show ¬ (1 / 4 < depth P.scale ‖w‖) by linarith, P.toBall_of_ge h1 h2 hb⟩

end Straightening

end Kirby.ExoticTrace

end
