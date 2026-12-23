/-
Frames with their rows at time zero moved.
-/
import Canon.Lemmas.HigherFusion.Ribbon.FrameExtension

/-!
# Moving the first two rows of a frame at time zero

A path of matrices of positive determinant whose first two rows at time zero are aligned with a
map onto the plane is multiplied by the straight path from the correction of these rows to the
unit: the new path has the given rows at time zero, the same end and positive determinants.

## Main definitions

* `HigherFusion.movedFrame L G`: the moved path.
-/

open scoped Matrix unitInterval

open Set

noncomputable section

namespace HigherFusion

/-- The path `G` with the rows at time zero moved to `L`. -/
def movedFrame (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (G : I → Matrix (Fin 3) (Fin 3) ℝ) (t : I) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - (t : ℝ)) • (setPlaneRows (G 0) L * (G 0)⁻¹ * G t) + (t : ℝ) • G t

variable {L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} {G : I → Matrix (Fin 3) (Fin 3) ℝ}

/-- At time one nothing moves. -/
@[simp]
theorem movedFrame_one : movedFrame L G 1 = G 1 := by simp [movedFrame]

/-- At time zero the rows are the prescribed ones. -/
theorem planeRows_movedFrame_zero (h : (G 0).det ≠ 0) : planeRows (movedFrame L G 0) = L := by
  simp [movedFrame, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit h)]

/-- Moving the rows to where they are changes nothing. -/
theorem movedFrame_self (h : (G 0).det ≠ 0) : movedFrame (planeRows (G 0)) G = G := by
  funext t
  rw [movedFrame, setPlaneRows_planeRows, Matrix.mul_nonsing_inv _ (Ne.isUnit h), Matrix.one_mul]
  module

/-- The moved path has positive determinants when the rows are aligned with the old ones. -/
theorem det_movedFrame_pos (hG : ∀ t, 0 < (G t).det) (h : AreAligned L (planeRows (G 0)))
    (t : I) : 0 < (movedFrame L G t).det := by
  have hc : (1 - (t : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩
  have e : movedFrame L G t = setPlaneRows (G 0)
      ((1 - (1 - (t : ℝ))) • planeRows (G 0) + (1 - (t : ℝ)) • L) * (G 0)⁻¹ * G t := by
    rw [setPlaneRows_combination, setPlaneRows_planeRows]
    simp only [movedFrame, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ (Ne.isUnit (hG 0).ne'), Matrix.one_mul]
    module
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (mul_pos (det_setPlaneRows_pos (hG 0) (h.combination hc.1 hc.2).1)
    (inv_pos.2 (hG 0))) (hG t)

/-- The moved paths of a continuous family are continuous. -/
theorem continuousOn_movedFrame {X : Type*} [TopologicalSpace X] {S : Set X}
    {L : X → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} {G : X → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hL : ContinuousOn L S) (hG : ContinuousOn (fun p : X × I => G p.1 p.2) (S ×ˢ univ))
    (hdet : ∀ x ∈ S, (G x 0).det ≠ 0) :
    ContinuousOn (fun p : X × I => movedFrame (L p.1) (G p.1) p.2) (S ×ˢ univ) := by
  have h0 : ContinuousOn (fun x => G x 0) S :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, trivial⟩
  have hinv : ContinuousOn (fun x => (G x 0)⁻¹) S := fun x hx => by
    refine ((continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (h0 x hx) :)
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet x hx)
  have hA : ContinuousOn (fun x => setPlaneRows (G x 0) (L x) * (G x 0)⁻¹) S :=
    (continuous_setPlaneRows.comp_continuousOn (h0.prodMk hL)).mul hinv
  have ht : ContinuousOn (fun p : X × I => (p.2 : ℝ)) (S ×ˢ univ) :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  exact ((continuousOn_const.sub ht).smul
    ((hA.comp continuousOn_fst fun p hp => hp.1).mul hG)).add (ht.smul hG)

end HigherFusion

end
