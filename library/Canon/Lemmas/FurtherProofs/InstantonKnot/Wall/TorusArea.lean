/-
The area of the flat torus in the coordinates of the unit square.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# The area of the flat torus

## Main results

* `FurtherProofs.InstantonKnot.volume_squareTorus_eq_smul`: the area is `π` times the invariant
  measure of mass one.
* `FurtherProofs.InstantonKnot.map_proj_restrict_unitSquare`: the latter is the image of the
  measure of the unit square.
-/

open scoped ENNReal
open Set MeasureTheory Real Manifold

namespace FurtherProofs.InstantonKnot

/-- **The area** of the torus is `π` times the invariant measure of mass one. -/
theorem volume_squareTorus_eq_smul :
    squareTorus.volume = ENNReal.ofReal π • FlatTorus.haar 2 := by
  have h2 : squareTorus.frame = fun i q => ∑ j, ((√π)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j •
      FlatTorus.torusFrame j q := by
    funext i q
    simp [frame_squareTorus, Matrix.one_apply, ite_smul]
  have h3 : ((√π)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = π⁻¹ := by
    simp [sq_sqrt pi_pos.le]
  rw [MetricFrame.volume, h2, frameVolume_matrix_smul FlatTorus.isLocalFrameOn_torusFrame
    (h3 ▸ (inv_pos.2 pi_pos).ne'.isUnit), FlatTorus.frameVolume_torusFrame_eq_haar, h3,
    abs_of_pos (inv_pos.2 pi_pos), ENNReal.ofReal_inv_of_pos pi_pos, inv_inv]

/-- **The unit square covers the torus** once. -/
theorem map_proj_restrict_unitSquare :
    (volume.restrict (Icc (0 : ℝ × ℝ) 1)).map (fun z => FlatTorus.proj !₂[z.1, z.2]) =
      FlatTorus.haar 2 := by
  let f : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hf : MeasurePreserving f :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have h1 : f ⁻¹' FlatTorus.unitBox 2 = Ico 0 1 ×ˢ Ico 0 1 := by
    ext z
    simp [FlatTorus.unitBox, Fin.forall_fin_two, f]
  have h2 : volume.restrict (Icc (0 : ℝ × ℝ) 1) = volume.restrict (f ⁻¹' FlatTorus.unitBox 2) := by
    rw [h1, Icc_prod_eq]
    exact Measure.restrict_congr_set (Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc).symm
  have h3 : (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2]) = FlatTorus.proj ∘ f := by
    funext z
    refine congrArg FlatTorus.proj (PiLp.ext fun i => ?_)
    fin_cases i <;> rfl
  rw [h2, h3, ← Measure.map_map FlatTorus.continuous_proj.measurable f.measurable,
    (hf.restrict_preimage_emb f.measurableEmbedding _).map_eq, FlatTorus.map_proj_restrict_unitBox]

end FurtherProofs.InstantonKnot
