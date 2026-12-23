/-
The complex equation of three rays in space.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerCoordinate
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange

/-!
# The equation of three rays

The model map of space to its quotient by the even sign changes of the three coordinates is, away
from the origin, the double cover which is branched along the three rays under the axes.

## Main results

* `FoamBifolds.rayCoord_eq_zero_iff`: the zeros of the equation are the rays.
* `FoamBifolds.exists_isRootAt_corner`: the equation has smooth roots upstairs.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas FurtherProofs.Orbifold

noncomputable section

namespace FoamBifolds

theorem stereoInverse_stereo {p : Space} (hp : p ∈ rayCoordDomain) :
    stereoInverse ‖p‖ (stereo p) = p := by
  obtain ⟨h0, h1⟩ := hp
  have hn : 0 < ‖p‖ := norm_pos_iff.2 h0
  have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := norm_sq_eq p
  have hre : (stereo p).re = p 0 / (‖p‖ + p 2) := by
    rw [stereo, Complex.div_ofReal_re]
    simp
  have him : (stereo p).im = -(p 1 / (‖p‖ + p 2)) := by
    rw [stereo, Complex.div_ofReal_im, ← neg_div]
    simp
  have h3 : (stereo p).re ^ 2 + (stereo p).im ^ 2 = (‖p‖ - p 2) / (‖p‖ + p 2) := by
    rw [hre, him]
    field_simp
    linear_combination -h2
  have h4 : 1 + (‖p‖ - p 2) / (‖p‖ + p 2) = 2 * ‖p‖ / (‖p‖ + p 2) := by
    field_simp
    ring
  have h5 : 1 - (‖p‖ - p 2) / (‖p‖ + p 2) = 2 * p 2 / (‖p‖ + p 2) := by
    field_simp
    ring
  rw [stereoInverse, h3, h4, h5, hre, him]
  refine coord_ext fun k => ?_
  fin_cases k <;> simp <;> field_simp

/-- The zeros of the equation are the points of the rays. -/
theorem rayCoord_eq_zero_iff {p : Space} (hp : p ∈ rayCoordDomain) :
    rayCoord p = 0 ↔ p ∈ rays modelDirections := by
  have hn : 0 < ‖p‖ := norm_pos_iff.2 hp.1
  constructor
  · intro h
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, stereo p = ![0, 1, -1] k := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact ⟨0, h1⟩
      · rcases sq_eq_one_iff.1 (sub_eq_zero.1 h1).symm with h2 | h2
        · exact ⟨1, h2⟩
        · exact ⟨2, h2⟩
    refine ⟨k, ‖p‖, hn.le, ?_⟩
    rw [← (rayCoord_ray k hn).2, ← hk, stereoInverse_stereo hp]
  · rintro ⟨k, t, ht, rfl⟩
    exact (rayCoord_ray k (ht.lt_of_ne fun h => hp.1 (by rw [← h, zero_smul]))).1

/-- **The equation has smooth roots** on the double cover, also with a parameter. -/
theorem exists_isRootAt_corner (s : ℝ) {v : Space} (hv : v ≠ 0)
    (hs : ¬ IsFree (Finset.univ : Finset (Fin 3)) v) :
    ∃ w : SpaceTime → ℂ, IsRootAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime)
      (fun q => ((q.1, corner q.2) : SpaceTime)) (fun q => rayCoord q.2) w (s, v) := by
  obtain ⟨η, k, hη, hk, hη0, hηs, hk0, hsq⟩ := exists_square_rayCoord hv hs
  obtain ⟨j, hj⟩ := exists_axis_of_not_isFree hs
  obtain ⟨b, hb, hb0, hbk⟩ := exists_sqrt (J := 𝓘(ℝ, Space)) (hk.mono fun r hr => hr.contMDiffAt)
    hk0
  have hc : Tendsto Prod.snd (𝓝 ((s, v) : SpaceTime)) (𝓝 v) := continuous_snd.tendsto _
  refine ⟨fun q => b q.2 * η q.2, ?_, ?_, ?_, fun (u : SpaceTime) hu hu' => ?_⟩
  · filter_upwards [hc.eventually (smoothNear_corner hv)] with q hq
    exact (contDiffAt_fst.prodMk (hq.comp q contDiffAt_snd)).contMDiffAt
  · filter_upwards [hc.eventually hb, hc.eventually hη] with q h1 h2
    exact ((h1.contDiffAt.comp q contDiffAt_snd).mul (h2.comp q contDiffAt_snd)).contMDiffAt
  · filter_upwards [hc.eventually hsq, hc.eventually hbk] with q h1 h2
    rw [mul_pow, h2, h1]
  -- the axis through `v`
  let e : Space := EuclideanSpace.single j 1
  have hvj : v j ≠ 0 := fun h => hv (by rw [hj, h, zero_smul])
  have he : HasDerivAt (fun t : ℝ => t • e) e (v j) := by
    simpa using (hasDerivAt_id (v j)).smul_const e
  have hev : v j • e = v := hj.symm
  have hC : HasFDerivAt corner (fderiv ℝ corner v) v :=
    (smoothNear_corner hv).differentiableAt.hasFDerivAt
  have hηd : HasFDerivAt η (fderiv ℝ η v) v := hη.differentiableAt.hasFDerivAt
  have h1 : fderiv ℝ corner v e = (2 * v j) • modelDirections j := by
    have h2 := (show HasFDerivAt corner _ (v j • e) by rwa [hev]).comp_hasDerivAt (v j) he
    refine h2.unique ?_
    simp only [Function.comp_def, e, corner_axis]
    simpa using ((hasDerivAt_id (v j)).pow 2).smul_const (modelDirections j)
  have h2 : fderiv ℝ η v e = 0 := by
    have h3 := (show HasFDerivAt η _ (v j • e) by rwa [hev]).comp_hasDerivAt (v j) he
    refine h3.unique ((hasDerivAt_const (v j) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have h4 : Tendsto (fun t : ℝ => t • e) (𝓝 (v j)) (𝓝 v) := by
      simpa only [ContinuousAt, hev] using he.continuousAt
    filter_upwards [h4.eventually hsq,
      h4.eventually (hk.contDiffAt.continuousAt.eventually_ne hk0), eventually_ne_nhds hvj]
      with t h5 h6 h7
    rw [corner_axis, (rayCoord_ray j (by positivity)).1, eq_comm, mul_eq_zero] at h5
    exact (pow_eq_zero_iff two_ne_zero).1 (h5.resolve_left h6)
  have hp : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ Space) (s, v) := hasFDerivAt_snd
  have h3 : u.1 = 0 ∧ fderiv ℝ corner v u.2 = 0 := by
    have h4 := hasFDerivAt_fst.prodMk (hC.comp (s, v) hp)
    rw [mfderiv_eq_fderiv] at hu
    exact Prod.mk.inj ((DFunLike.congr_fun h4.fderiv u).symm.trans hu)
  have h4 : fderiv ℝ η v u.2 = 0 := by
    have h5 := ((hb.self_of_nhds.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp (s, v)
      hp).mul (hηd.comp (s, v) hp)
    rw [mfderiv_eq_fderiv] at hu'
    have h6 : b v * fderiv ℝ η v u.2 + η v * fderiv ℝ b v u.2 = 0 :=
      (DFunLike.congr_fun h5.fderiv u).symm.trans hu'
    rw [hη0, zero_mul, add_zero] at h6
    exact (mul_eq_zero.1 h6).resolve_left hb0
  -- the kernel of the derivative of `η` is the axis
  obtain ⟨c, hcu⟩ : ∃ c : ℝ, c • e = u.2 := by
    let L : Space →ₗ[ℝ] ℂ := (fderiv ℝ η v).toLinearMap
    have h5 : Module.finrank ℝ (LinearMap.ker L) = 1 := by
      have h6 := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hηs, finrank_top, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin] at h6
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, h2⟩ : LinearMap.ker L)
      fun h => by simpa [e] using congrArg Subtype.val h).1 h5 ⟨u.2, h4⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have h5 : modelDirections j ≠ 0 := by simpa using (modelDirections_mem j one_pos).1
  have h6 := h3.2
  rw [← hcu, map_smul, h1, smul_eq_zero_iff_left (smul_ne_zero (by simpa using hvj) h5)] at h6
  exact Prod.ext h3.1 (by rw [← hcu, h6, zero_smul]; rfl)

end FoamBifolds
