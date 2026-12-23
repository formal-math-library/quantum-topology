import Canon.Bordism.Reverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareTopology.Proofs.Lens
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareTopology.Proofs.Shift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.UnknotSurgeryMirror

/-!
# The lens space of order eight in the triangle of the Poincaré sphere

The surgery on the key chain with coefficients `4/5`, `3`, `1` is `8` surgery on the great
circle, so with the reversed orientation it is `-8` surgery.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.PoincareTopology.exists_surgery_eight_keyChain`: the lens
  space of order eight. -/

open scoped Manifold ContDiff

open Set Metric Manifold3 FurtherProofs.DInvariant.Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareTopology

open FurtherProofs.DInvariant

/-- **The lens space of order eight on the key chain.**  It is a rational homology sphere of
order eight, and reversed it is `-8` surgery on the great circle. -/
theorem exists_surgery_eight_keyChain {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![4, 3, 1] ![5, 1, 1]
      M.orientation) :
    IsRationalHomologySphere (𝓡 3) M.carrier ∧ firstHomologyOrder M.carrier = 8 ∧
      (Knot.SphereTube.tube 0).IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
        (fun _ => -8) (fun _ => 1) M.reverse.orientation := by
  have h₁ : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![-1, 3, 1]
      ![5, 1, 0] M.orientation := by
    convert isOrientedDehnSurgery_keyChain_shift (-1) hM using 1 <;>
      funext i <;> fin_cases i <;> rfl
  have h₂ := isOrientedDehnSurgery_greatCircle_of_keyChain (a := 3) (c := -1) (d := 5)
    (by decide +kernel) h₁
  have h₃ : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => 8) (fun _ => 1) M.orientation :=
    h₂.neg_coefficients fun _ => Or.inr ⟨by norm_num, by norm_num⟩
  have hT₀ : (Knot.SphereTube.tube 0).IsZeroFramed :=
    (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl
  have hdet : (surgeryRelationMatrix (Knot.SphereTube.tube 0) (fun _ : Fin 1 => 8)
      (fun _ => 1)).det = 8 := by
    rw [Matrix.det_fin_one, surgeryRelationMatrix_apply]
    simp [Knot.Link.linkingMatrix,
      (Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair _).1 hT₀ 0]
  refine ⟨(SurgeryChain.isRationalHomologySphere_iff_det_ne_zero h₃).2 (by rw [hdet]; norm_num),
    ?_, hT₀, ?_⟩
  · rw [h₃.firstHomologyOrder_eq_natAbs_det, hdet]
    rfl
  · have h₄ := UnknotSurgery.isOrientedDehnSurgery_tube_neg (k := 0) h₃
    rw [neg_zero] at h₄
    exact h₄

end FurtherProofs.DInvariant.FloerTheory.PoincareTopology

end
