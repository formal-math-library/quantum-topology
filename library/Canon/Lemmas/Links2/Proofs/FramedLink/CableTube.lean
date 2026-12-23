/-
Cables of straight copies and the official cables of a framed link.
-/
import Canon.Lemmas.Kirby.CableSpace.Tube
import Canon.Published2.FramedCable.Tube

/-!
# Cables of straight copies

The proofs about surgery on cables place the copies of each component of a link on the real axis of
the disc of its tube, and the solid tori around them in discs inside the unit disc. These are the
official cable and its tube for these points and discs.

## Main statements

* `Published2.Links.FramedLink.cableLink_eq`: the cables.
* `Published2.Links.FramedLink.cableTube_eq`: their tubes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open Knot.Tube FramedCable

variable {k : ℕ}

/-- The parametrisations of the discs around the copies preserve the orientation of the plane. -/
theorem det_fderiv_cablePlug_pos (j : Fin k) (z : ℂ) : 0 < (fderiv ℝ (cablePlug k j) z).det := by
  have hcont : Continuous fun z => (fderiv ℝ (cablePlug k j) z).det :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_cablePlug j).continuous_fderiv (by simp))
  have h0 : 0 < (fderiv ℝ (cablePlug k j) 0).det := by
    have h := (((Clasper.contDiff_discShrink.differentiable (by simp)) 0).hasFDerivAt.const_smul
      (Real.sqrt 2 * cableRadius k)).const_add (cableCentre k j : ℂ)
    rw [Clasper.fderiv_discShrink_zero] at h
    rw [show fderiv ℝ (cablePlug k j) 0 = _ from h.fderiv, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_id, Complex.finrank_real_complex]
    have := cableRadius_pos j
    positivity
  by_contra! h
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨z, h⟩ ⟨0, h0.le⟩
  exact not_not.2 (LinearMap.ker_eq_bot.2 (injective_fderiv_cablePlug j w))
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 hw)

/-- The discs in which the proofs place the copies. -/
def straightDiscs (k : ℕ) : Discs k where
  toFun := cablePlug k
  contDiff := contDiff_cablePlug
  det_pos := det_fderiv_cablePlug_pos
  injective := cablePlug_injective

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (a : Fin n → ℕ)

/-- The cable of the proofs is the link of the official cable for these discs, whose copies stand on
the real axis. -/
theorem cableLink_eq : T.cableLink a = (cable T fun i => straightDiscs (a i)).1 :=
  rfl

/-- The tube of the cable of the proofs is the official one. -/
theorem cableTube_eq : T.cableTube a = (cable T fun i => straightDiscs (a i)).2 :=
  rfl

end Published2.Links.FramedLink
