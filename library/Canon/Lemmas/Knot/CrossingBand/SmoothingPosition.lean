/-
Band position of a Seifert surface, seen through the chart of the band position.
-/
import Canon.Lemmas.Knot.BandChart
import Canon.Lemmas.Knot.CrossingBand.BandNormalSign
import Canon.Lemmas.Knot.CrossingBand.Position

/-!
# Band position is smoothing position in the chart

A surface in band position, pulled back by `Knot.bandChart`, is in smoothing position: in the
standard ball it is the corner region of the standard smoothing.  Its positive unit normal,
pulled back, is `e_z` on the corner with `y - x > 0` and `-e_z` on the other corner.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The inverse of the chart of the band position undoes the image under the chart. -/
theorem bandChartInv_image_bandChart_image (s : Set (EuclideanSpace ℝ (Fin 3))) :
    bandChartInv '' (bandChart '' s) = s := by
  rw [image_image]
  simp only [bandChartInv_bandChart, image_id']

/-- Band position, seen through `bandChart`, is smoothing position. -/
theorem IsBandPosition.isSmoothingPosition {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n} (hpos : IsBandPosition L F i j) :
    IsSmoothingPosition (L.mapDiffeo bandChartDiffeo.symm) (bandChartDiffeo.symm '' F) i j := by
  have hinj : Function.Injective bandChartInv :=
    Function.LeftInverse.injective bandChart_bandChartInv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coe_bandChartDiffeo_symm, ← bandChartInv_image_bandChart_image Skein.standardBall,
      ← image_inter hinj, hpos.inter_image_standardBall, bandChartInv_image_bandChart_image,
      bandChartInv_image_bandChart_image]
  · rw [Link.carrier_mapDiffeo, coe_bandChartDiffeo_symm,
      ← bandChartInv_image_bandChart_image Skein.standardBall, ← image_inter hinj,
      hpos.carrier_inter_image_standardBall, bandChartInv_image_bandChart_image,
      bandChartInv_image_bandChart_image]
  · obtain ⟨a, c, hc, h⟩ := hpos.upper
    refine ⟨a, c, hc, fun t ht => ?_⟩
    rw [Link.mapDiffeo_apply, h t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      coe_bandChartDiffeo_symm, bandChartInv_upper]
  · obtain ⟨b, d, hd, h⟩ := hpos.lower
    refine ⟨b, d, hd, fun t ht => ?_⟩
    rw [Link.mapDiffeo_apply, h t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      coe_bandChartDiffeo_symm, bandChartInv_lower]

/-- The positive normal of a surface in band position, pulled back by `bandChart`, is `e_z` on
the corner with `y - x > 0` and `-e_z` on the corner with `y - x < 0`. -/
theorem IsBandPosition.transportUnitNormal_symm_eq
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin n}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cornerRegion ∩ Skein.standardBall) :
    (0 < p 1 - p 0 → transportUnitNormal bandChartDiffeo.symm ν p =
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      (p 1 - p 0 < 0 → transportUnitNormal bandChartDiffeo.symm ν p =
        -EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hk := Skein.smoothAbs_pos (p 0 + p 1)
  have hcube : ∀ k, |bandChart p k| ≤ 7 := fun k =>
    (abs_bandChart_le hp.2 k).trans (by norm_num)
  obtain ⟨h1, h2⟩ := hpos.normal_eq hF (p := bandChart p) hp.1.1 hcube
  have key : ∀ s : ℝ, |s| = 1 →
      ν (bandChart p) = s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) →
      transportUnitNormal bandChartDiffeo.symm ν p =
        s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    intro s hs hν
    have hN : transportNormal bandChartDiffeo.symm ν p =
        s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      refine ext_inner_right ℝ fun w => ?_
      rw [inner_transportNormal]
      change inner ℝ (ν (bandChart p)) (fderiv ℝ bandChart p w) = _
      rw [hν, inner_smul_left, inner_smul_left, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left, fderiv_bandChart_apply_two]
    have hnorm : ‖ν (bandChartDiffeo.symm.symm p)‖ = 1 := by
      change ‖ν (bandChart p)‖ = 1
      rw [hν, norm_smul, Real.norm_eq_abs, hs]
      simp
    rw [transportUnitNormal_eq _ hnorm, hN, norm_smul, Real.norm_eq_abs, hs]
    simp
  constructor
  · intro h
    have h3 : 1 ≤ bandChart p 1 := by
      rw [bandChart_one, le_div_iff₀ hk, one_mul]
      have h4 := hp.1.2
      rwa [abs_of_pos h] at h4
    simpa using key 1 (by simp) (by simpa using h1 h3)
  · intro h
    have h3 : bandChart p 1 ≤ -1 := by
      rw [bandChart_one, div_le_iff₀ hk]
      have h4 := hp.1.2
      rw [abs_of_neg h] at h4
      linarith
    simpa using key (-1) (by simp) (by simpa using h2 h3)

end Knot
