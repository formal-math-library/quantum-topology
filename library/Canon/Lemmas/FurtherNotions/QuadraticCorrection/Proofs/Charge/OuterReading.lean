/-
The part of space outside the tubes of a reading, in the 3-sphere.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorRim
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.DiscField

/-!
# The outer part of a reading

A reading of a tube in space is a chart of the 3-sphere that preserves orientation.  The points
outside the tubes of radius `r` in space are outside the tubes of the compressed radius in the sphere.

## Main results

* `Knot.Tube.SpaceReading.preserves_spaceMap`
* `Knot.Tube.SpaceReading.apply_ne_spaceMap`
* `Knot.Tube.SpaceReading.solid_ne`: the new solid tori miss the part outside the tubes.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Function Metric FurtherNotions.QuadraticCorrection

namespace Knot.Tube

/-- The compression takes every value of norm below a compressed radius inside the radius. -/
theorem exists_norm_lt_compressDisc_eq {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ < compressRadius r) :
    ∃ z, ‖z‖ < r ∧ compressDisc z = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨0, by simpa using hr, compressDisc_zero⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc hr.le
    (show ContinuousOn compressRadius (Icc 0 r) by
      unfold compressRadius
      exact (continuous_const.mul continuous_id).continuousOn.div
        (Continuous.continuousOn (by fun_prop)) fun r _ => (Real.sqrt_pos.2 (by positivity)).ne')
    (show ‖w‖ ∈ Icc (compressRadius 0) (compressRadius r) by
      rw [show compressRadius 0 = 0 by simp [compressRadius]]
      exact ⟨hn.le, hw.le⟩)
  have h1 : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hn.ne']
  refine ⟨(s : ℂ) * (w / (‖w‖ : ℂ)), ?_, ?_⟩
  · rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_ne hs.2 fun e => hw.ne (by rw [← hsw, e])
  · rw [compressDisc_mul h1 hs.1, hsw]
    field_simp [Complex.ofReal_ne_zero.2 hn.ne']

/-- The circles of radius `1 / 4` become circles of radius more than `3 / 2`. -/
theorem lt_compressRadius_quarter : 3 / 2 < compressRadius (1 / 4) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h7 : √(7 / 3 : ℝ) * √3 = √7 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [compressRadius, compressScale, show (1 : ℝ) + 64 / 3 * (1 / 4) ^ 2 = 7 / 3 by norm_num,
    lt_div_iff₀ (by positivity), show 16 / √3 * (1 / 4) = 4 / √3 by ring, lt_div_iff₀ h3, mul_assoc,
    h7]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num), Real.sqrt_nonneg 7]

namespace SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  (S : T.SpaceReading)

theorem contMDiff_spaceMap : ContMDiff (𝓡 3) (𝓡 3) ∞ S.spaceMap := fun y =>
  (S.isLocalDiffeomorphAt_spaceMap y).contMDiffAt

theorem spaceMap_injective : Injective S.spaceMap :=
  S.toDiffeo.symm.injective.comp Canon.toSphereThree_injective

/-- A reading is a chart that preserves orientation. -/
theorem preserves_spaceMap : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.sphereOrientation 3) S.spaceMap := fun x => by
  have h1 : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3)
      (S.toDiffeo.symm ∘ S.toDiffeo) (S.toDiffeo.symm (stereoInv x)) := by
    rw [show S.toDiffeo.symm ∘ S.toDiffeo = id from funext S.toDiffeo.symm_apply_apply]
    exact Manifold.Orientation.preservesAt_id _ _
  have h2 := Manifold.Orientation.PreservesAt.of_comp_right (S.preserves _) h1
    (S.toDiffeo.symm.contMDiff.mdifferentiableAt (by simp))
    (S.toDiffeo.contMDiff.mdifferentiableAt (by simp))
  rw [Diffeomorph.apply_symm_apply] at h2
  have e : S.spaceMap = S.toDiffeo.symm ∘ stereoInv := funext fun y => by
    rw [spaceMap, Knot.toSphereThree_eq_stereoInv]
    rfl
  rw [e]
  exact h2.comp (preserves_stereoInv x) (S.toDiffeo.symm.contMDiff.mdifferentiableAt (by simp))
    (contMDiff_stereoInv.mdifferentiableAt (by simp))

/-- **The outer part of space in the sphere.** -/
theorem apply_ne_spaceMap {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ outerSpace S.tube r) (i : Fin n) {p : ℝ × ℂ} (hp : ‖p.2‖ < compressRadius r) :
    T i p ≠ S.spaceMap x := fun h => by
  obtain ⟨z, hz, e⟩ := exists_norm_lt_compressDisc_eq hr hp
  refine hx (S.index i) ((2 * π)⁻¹ * p.1, z) hz (S.spaceMap_injective ?_)
  rw [S.spaceMap_tube, ← h, e, mul_inv_cancel_left₀ (by positivity)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Canon.ManifoldOrientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {σ : Fin S.link.numComponents → ℝ × ℂ → M}
  (G : S.link.toLink.IsSurgeryGluing o S.tube (g ∘ S.toDiffeo.symm) σ)
include G

/-- The longitudes outside the tubes in the sphere. -/
theorem spaceMap_outerLongitude (i : Fin n) {r : ℝ} (hr : 0 < r) (z : Circle) :
    S.spaceMap (outerLongitude G (S.index i) hr z) = T i (Complex.arg z, (compressRadius r : ℂ)) := by
  show S.spaceMap (S.tube (S.index i) (Complex.arg z / (2 * π), ((r : ℝ) : ℂ))) = _
  rw [S.spaceMap_tube, ← mul_one (r : ℂ), compressDisc_mul norm_one hr.le, mul_one,
    mul_div_cancel₀ _ (by positivity)]

/-- The new solid tori of a radius miss the part of the sphere outside the tubes. -/
theorem solid_ne {r : ℝ} {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : ∀ (k : Fin n) (t : ℝ) (w : ℂ), ‖w‖ ≤ compressRadius r → T k (t, w) ≠ p)
    (l : Fin S.link.numComponents) (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ r) : σ l (t, z) ≠ g p := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hin : ∀ (l : Fin S.link.numComponents) (u : ℝ) (w : ℂ), ‖w‖ ≤ r →
      Canon.toSphereThree (S.tube l (u, w)) ≠ S.toDiffeo p := fun l u w hw e => by
    obtain ⟨i, rfl⟩ := S.index.surjective l
    refine hp i (2 * π * u) (compressDisc w) ?_ ?_
    · rw [norm_compressDisc]
      exact compressRadius_strictMono.monotoneOn (norm_nonneg w) hr hw
    · rw [← S.spaceMap_tube, spaceMap, e, Diffeomorph.symm_apply_apply]
  have hpL : S.toDiffeo p ∉ S.link.toLink.sphereImage := fun h => by
    obtain ⟨i, a, e⟩ := G.tubes.mem_sphereImage_iff.1 h
    exact hin i _ 0 (by simpa using hr) e
  intro h
  rcases eq_or_ne z 0 with rfl | hz0
  · exact G.core_notMem l t ⟨S.toDiffeo p, hpL, by simp [h]⟩
  · have hn := norm_pos_iff.2 hz0
    obtain ⟨u, hu⟩ : ∃ u, z = (‖z‖ : ℂ) * Canon.unitPoint u := by
      refine ⟨Complex.arg z / (2 * π), ?_⟩
      rw [Canon.unitPoint, mul_div_cancel₀ _ (by positivity), Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
    have h1 := G.gluing l t u ‖z‖ hn
    rw [← hu, h] at h1
    have hw : ‖(‖z‖ : ℂ) * Canon.unitPoint t‖ = ‖z‖ := by
      rw [Canon.unitPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    refine hin l u ((‖z‖ : ℂ) * Canon.unitPoint t) (hw.trans_le hz)
      (G.exterior_injective hpL (fun hm => ?_) (by simpa using h1)).symm
    obtain ⟨x, hx, e⟩ := hm
    exact G.tubes.apply_notMem_image u (norm_pos_iff.1 (hw.symm ▸ hn))
      (Canon.toSphereThree_injective e ▸ hx)

end SpaceReading

end Knot.Tube

end
