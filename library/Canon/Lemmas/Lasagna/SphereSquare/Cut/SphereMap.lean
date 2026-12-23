/-
The rounded bidisc ball in the coordinates of the plain chart.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Cut.BidiscBall
import Canon.Lemmas.Lasagna.SphereSquare.UnitPoint

/-!
# The bidisc ball in plain coordinates

In the plain coordinates the ball of radius `R` is where the gauge of the rounded bidisc is at most
`R`, and its sphere is reached from `unitPoint` by scaling.

## Main results

* `Lasagna.SphereSquare.mem_image_bidiscBall_iff` and its two companions: the ball and sphere.
* `Lasagna.SphereSquare.bidiscBall_sphereMap_unitPoint`: the parametrisation of the sphere.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.SphereSquare

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The gauge of the rounded bidisc in complex coordinates. -/
def bidiscRadius (z : ℂ × ℂ) : ℝ := RoundedBidisc.gauge (complexCoords.symm z)

private theorem fstSq_symm (z : ℂ × ℂ) :
    RoundedBidisc.fstSq (complexCoords.symm z) = ‖z.1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  show z.1.re ^ 2 + z.1.im ^ 2 = _
  ring

private theorem sndSq_symm (z : ℂ × ℂ) :
    RoundedBidisc.sndSq (complexCoords.symm z) = ‖z.2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  show z.2.re ^ 2 + z.2.im ^ 2 = _
  ring

/-- The gauge is positively homogeneous. -/
theorem bidiscRadius_smul {t : ℝ} (ht : 0 ≤ t) (z : ℂ × ℂ) :
    bidiscRadius (t • z) = t * bidiscRadius z := by
  rw [bidiscRadius, map_smul, RoundedBidisc.gauge_smul ht, bidiscRadius]

/-- Where the first coordinate dominates the gauge is its absolute value. -/
theorem bidiscRadius_eq_fst {z : ℂ × ℂ} (h : 2 * ‖z.2‖ ≤ ‖z.1‖) : bidiscRadius z = ‖z.1‖ := by
  rw [bidiscRadius, RoundedBidisc.gauge_eq_fst, fstSq_symm, Real.sqrt_sq (norm_nonneg _)]
  rw [fstSq_symm, sndSq_symm]
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

/-- Where the second coordinate dominates the gauge is its absolute value. -/
theorem bidiscRadius_eq_snd {z : ℂ × ℂ} (h : 2 * ‖z.1‖ ≤ ‖z.2‖) : bidiscRadius z = ‖z.2‖ := by
  rw [bidiscRadius, RoundedBidisc.gauge_eq_snd, sndSq_symm, Real.sqrt_sq (norm_nonneg _)]
  rw [fstSq_symm, sndSq_symm]
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

/-- The gauge is positive off the origin. -/
theorem bidiscRadius_pos {z : ℂ × ℂ} (hz : z ≠ 0) : 0 < bidiscRadius z :=
  RoundedBidisc.gauge_pos fun h => hz (complexCoords.symm.map_eq_zero_iff.1 h)

/-- The gauge is at most the larger of the two absolute values. -/
theorem bidiscRadius_le_max (z : ℂ × ℂ) : bidiscRadius z ≤ max ‖z.1‖ ‖z.2‖ := by
  rw [bidiscRadius, RoundedBidisc.gauge, fstSq_symm, sndSq_symm, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  set w := RoundedBidisc.weight (complexCoords.symm z)
  calc w * ‖z.1‖ + (1 - w) * ‖z.2‖
      ≤ w * max ‖z.1‖ ‖z.2‖ + (1 - w) * max ‖z.1‖ ‖z.2‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.smoothTransition.nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _)
            (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    _ = _ := by ring

/-- The ball on a point, with its gauge. -/
private theorem exists_bidiscPoint_eq {R : ℝ} (hR : 0 < R) (z : ℂ × ℂ) :
    ∃ p : E4, bidiscPoint R p = plainChart z ∧
      bidiscRadius z = R * RoundedBidisc.gauge (RoundedBidisc.bidiscMap p) := by
  obtain ⟨p, hp⟩ := RoundedBidisc.surjective_bidiscMap (R⁻¹ • complexCoords.symm z)
  refine ⟨p, ?_, ?_⟩
  · rw [bidiscPoint, hp, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [hp, RoundedBidisc.gauge_smul (inv_nonneg.2 hR.le), ← mul_assoc, mul_inv_cancel₀ hR.ne',
      one_mul, bidiscRadius]

private theorem bidiscPoint_injective {R : ℝ} (hR : 0 < R) : Injective (bidiscPoint R) :=
  fun _ _ h => RoundedBidisc.injective_bidiscMap (smul_right_injective E4 hR.ne'
    (complexCoords.injective (plainChart_injective h)))

/-- The closed ball in plain coordinates. -/
theorem mem_image_bidiscBall_iff {R : ℝ} (hR : 0 < R) (z : ℂ × ℂ) :
    plainChart z ∈ (bidiscBall R hR).image ↔ bidiscRadius z ≤ R := by
  obtain ⟨p, hp, hg⟩ := exists_bidiscPoint_eq hR z
  rw [Ball.image, ← hp, show (bidiscBall R hR).toFun = bidiscPoint R from rfl,
    (bidiscPoint_injective hR).mem_set_image, mem_closedBall_zero_iff, hg,
    mul_le_iff_le_one_right hR, RoundedBidisc.gauge_bidiscMap_le_one_iff]

/-- The open ball in plain coordinates. -/
theorem mem_image_bidiscBall_ball_iff {R : ℝ} (hR : 0 < R) (z : ℂ × ℂ) :
    plainChart z ∈ (bidiscBall R hR).toFun '' Metric.ball 0 1 ↔ bidiscRadius z < R := by
  obtain ⟨p, hp, hg⟩ := exists_bidiscPoint_eq hR z
  rw [← hp, show (bidiscBall R hR).toFun = bidiscPoint R from rfl,
    (bidiscPoint_injective hR).mem_set_image, mem_ball_zero_iff, hg,
    mul_lt_iff_lt_one_right hR, lt_iff_le_and_ne, lt_iff_le_and_ne,
    RoundedBidisc.gauge_bidiscMap_le_one_iff, ne_eq, ne_eq,
    RoundedBidisc.gauge_bidiscMap_eq_one_iff]

/-- The sphere in plain coordinates. -/
theorem mem_range_bidiscBall_sphereMap_iff {R : ℝ} (hR : 0 < R) (z : ℂ × ℂ) :
    plainChart z ∈ range (bidiscBall R hR).sphereMap ↔ bidiscRadius z = R := by
  obtain ⟨p, hp, hg⟩ := exists_bidiscPoint_eq hR z
  rw [hg, mul_eq_left₀ hR.ne', RoundedBidisc.gauge_bidiscMap_eq_one_iff, ← hp]
  constructor
  · rintro ⟨q, hq⟩
    rw [← bidiscPoint_injective hR hq]
    exact norm_eq_of_mem_sphere q
  · exact fun h => ⟨⟨p, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

/-- The ball lies in the image of the plain chart. -/
theorem image_bidiscBall_subset {R : ℝ} (hR : 0 < R) :
    (bidiscBall R hR).image ⊆ range plainChart := by
  rintro _ ⟨p, -, rfl⟩
  exact mem_range_self _

/-- The ball along the ray of a point of the sphere. -/
theorem bidiscBall_toFun_smul_unitPoint {R : ℝ} (hR : 0 < R) {u : ℝ} (hu : 1 / 2 ≤ u)
    {z : ℂ × ℂ} (hz : z ≠ 0) :
    (bidiscBall R hR).toFun (u • (unitPoint z : E4)) =
      plainChart ((u * R / bidiscRadius z) • z) := by
  set w := complexCoords.symm z with hw
  have h0 : w ≠ 0 := fun h => hz (complexCoords.symm.map_eq_zero_iff.1 h)
  have hn := norm_ne_zero_iff.2 h0
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have h1 : ‖u • (‖w‖⁻¹ • w)‖ = u := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, mul_one,
      Real.norm_of_nonneg hu0.le]
  show plainChart (complexCoords (R • RoundedBidisc.bidiscMap (u • (unitPoint z : E4)))) = _
  rw [coe_unitPoint_eq hz, ← hw, RoundedBidisc.bidiscMap,
    RoundedBidisc.scale_eq_of_half_le (by rw [h1]; exact hu), h1,
    RoundedBidisc.gauge_smul hu0.le, RoundedBidisc.gauge_smul (by positivity),
    show RoundedBidisc.gauge w = bidiscRadius z from rfl, smul_smul, smul_smul, smul_smul, hw,
    map_smul, ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  field_simp [(bidiscRadius_pos hz).ne']
  exact div_self (hw ▸ hn)

/-- The sphere of the ball through `unitPoint`. -/
theorem bidiscBall_sphereMap_unitPoint {R : ℝ} (hR : 0 < R) {z : ℂ × ℂ} (hz : z ≠ 0) :
    (bidiscBall R hR).sphereMap (unitPoint z) = plainChart ((R / bidiscRadius z) • z) := by
  have h := bidiscBall_toFun_smul_unitPoint hR (u := 1) (by norm_num) hz
  rwa [one_smul, one_mul] at h

end Lasagna.SphereSquare

end
