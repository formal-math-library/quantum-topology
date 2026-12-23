/-
The phase of the tangent planes along the unit conormal lift of a knot.
-/
import Canon.Lemmas.KnotContact.ChordGrading.LiftTangents
import Canon.Lemmas.KnotContact.ChordGrading.SpherePlanes
import Canon.Lemmas.KnotContact.TorusCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# The phase along the unit conormal lift

The unit conormal lift of a knot is connected, and the phase `spherePhase` of the tangent planes of
its Lagrangian projection is continuous on it.

## Main results

* `KnotContact.isPathConnected_unitConormal`: the lift is path connected.
* `KnotContact.continuousOn_liftPhase`: the phase is continuous.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The unit conormal lift of a knot is path connected. -/
theorem isPathConnected_unitConormal (K : SpaceKnot) : IsPathConnected (unitConormal K) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  have h : (fun a : ℝ × ℝ => torusPoint K N a.1 a.2) '' univ = unitConormal K := by
    refine Subset.antisymm ?_ fun x hx => (exists_torusPoint hN hx).imp fun _ => .intro trivial
    rintro _ ⟨⟨s, θ⟩, -, rfl⟩
    have hu := isUnitPair_unitTangent hN s
    refine ⟨s, rfl, norm_tangent hu θ, ?_⟩
    have hd : deriv (K 0) s = ‖deriv (K 0) s‖ • unitTangent K s := by
      rw [unitTangent, smul_inv_smul₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))]
    rw [hd, real_inner_smul_right]
    simp [torusPoint, inner_add_left, real_inner_smul_left, hu.2.2,
      real_inner_comm (unitTangent K s) (cross _ _), (inner_self_cross (unitTangent K s) (N s)).1]
  rw [← h]
  exact isPathConnected_univ.image hN.continuous_torusPoint

variable {K : SpaceKnot}

/-- The lift of the phase of the tangent plane of the Lagrangian projection. -/
def liftPhase (K : SpaceKnot) (x : Phase) : ℝ :=
  spherePhase (liftCurvature K x) ⟪x.1, x.2⟫

/-- The curvature is continuous on the lift. -/
theorem continuousOn_liftCurvature : ContinuousOn (liftCurvature K) (unitConormal K) := by
  intro x hx
  obtain ⟨s₀, hs₀, -, -⟩ := id hx
  obtain ⟨σ, U, hU, hsU, hσ, -, -, hσK⟩ := Compactness.exists_smooth_parameter K s₀
  rw [hs₀] at hsU
  have h1 : Continuous (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.continuous
  have h2 : Continuous (deriv (deriv (K 0))) := (contDiff_infty_iff_deriv.1
    (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2).2.continuous
  have hσ' : ContinuousAt (fun y : Phase => σ y.1) x :=
    ContinuousAt.comp (f := Prod.fst) (hσ.continuousOn.continuousAt (hU.mem_nhds hsU))
      continuousAt_fst
  have hc : ContinuousAt (fun y : Phase => ⟪y.2, deriv (deriv (K 0)) (σ y.1)⟫ /
      ‖deriv (K 0) (σ y.1)‖ ^ 2) x :=
    (continuousAt_snd.inner (h2.continuousAt.comp hσ')).div ((h1.continuousAt.comp hσ').norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 _)))
  have he {y : Phase} (hy : y ∈ unitConormal K) (hyU : y.1 ∈ U) : liftCurvature K y =
      ⟪y.2, deriv (deriv (K 0)) (σ y.1)⟫ / ‖deriv (K 0) (σ y.1)‖ ^ 2 := by
    obtain ⟨s, hs, -, -⟩ := hy
    have h := deriv_parameter K (σ y.1)
    rw [hσK _ hyU ⟨s, hs⟩] at h
    rw [liftCurvature, h.1, h.2]
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (he hx hsU)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((hU.preimage continuous_fst).mem_nhds hsU)] with y hy hyU using he hy hyU

/-- **The phase is continuous on the lift.** -/
theorem continuousOn_liftPhase : ContinuousOn (liftPhase K) (unitConormal K) := by
  have hz : ContinuousOn (fun x : Phase => ⟪x.1, x.2⟫) (unitConormal K) :=
    (continuous_fst.inner continuous_snd).continuousOn
  have hc : ContinuousOn (fun x : Phase => (1 + ((⟪x.1, x.2⟫ : ℝ) + Complex.I) *
      (liftCurvature K x : ℝ) : ℂ)) (unitConormal K) :=
    continuousOn_const.add (((Complex.continuous_ofReal.comp_continuousOn hz).add
      continuousOn_const).mul (Complex.continuous_ofReal.comp_continuousOn
        continuousOn_liftCurvature))
  exact continuousOn_const.add (((continuousOn_of_forall_continuousAt fun z hz =>
    Complex.continuousAt_arg hz).comp hc fun x _ => one_add_mul_mem_slitPlane _ _).sub
      (Real.continuous_arctan.comp_continuousOn hz) |>.div_const _)

end KnotContact

end
