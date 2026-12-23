/-
The bundle of the odd neck near the ball.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Forms
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Circles
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Shell
import Canon.Lemmas.FurtherProofs.SplitCircles.PoleMap

/-!
# The bundle of the neck near the ball

The bundle of the odd neck belongs to two complex functions.  Near the ball it is also the bundle of
the functions and one-forms.

## Main result

* `FurtherProofs.SingularCube.exists_isCovered_formAlgebra`
-/

open scoped Manifold ContDiff Quaternion Topology
open Manifold Metric Module Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point reflection changes the orientation. -/
private theorem preservesAt_neg (w : EuclideanSpace ℝ (Fin 3)) :
    (-Orientation.euclidean 3).PreservesAt (Orientation.euclidean 3) (fun x => -x) w := by
  have h1 :
      LinearMap.det (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _).toLinearMap < 0 := by
    rw [show (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _).toLinearMap =
      (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => by simp, LinearMap.det_smul]
    norm_num
  refine ⟨LinearEquiv.neg ℝ, fun v => ?_, (Orientation.reindex_finCongr_self _ _).trans
    (((_root_.Orientation.map_eq_neg_iff_det_neg _ _ ((Fintype.card_fin _).trans rfl)).2 h1).trans
      (neg_neg ((Orientation.euclidean 3).toFun w)))⟩
  rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Z : Type*}
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z] [IsManifold I ∞ Z] [OrbifoldSpace I Z]
  {T : MetricFrame I Z 3} {F : QuaternionBundle T} {o : Manifold.Orientation I Z}
  {U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {g : ℝ × ℝ → ℝ}

/-- **The bundle of the neck near the ball** is that of the functions and one-forms. -/
theorem exists_isCovered_formAlgebra (a : Z ≃ₘ^∞⟮I, (𝓡 1).prod (𝓡 2)⟯ (Circle × S2))
    (hF : F.IsHopfBy (fun z => poleMap g (a z)) U) (hψ : IsHopfMap I (fun z => poleMap g (a z)))
    (hψ' : IsHopfSpace I (fun z => poleMap g (a z))) (ho : T.IsOver o) (hZ : IsLocallyDouble I Z) :
    ∃ (A : Set Z) (hA : IsOpen A) (V : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ z, ‖neckCoord (poleTurn (a z))‖ ≤ 1 / 2 → z ∈ A) ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered T.formAlgebra.toMetricBundle (OpenPartialHomeomorph.ofSet A hA) V := by
  let r (z : Z) : EuclideanSpace ℝ (Fin 3) := neckCoord (poleTurn (a z))
  let s (x : EuclideanSpace ℝ (Fin 3)) : Z := a.symm (poleTurn.symm (neckPoint 1 x))
  have hx0 {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 3 / 4) : |1 * x 0| < 1 := by
    rw [one_mul]
    exact (PiLp.norm_apply_le x 0).trans_lt (hx.trans (by norm_num))
  have hrs {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 3 / 4) : r (s x) = x := by
    show neckCoord (poleTurn (a (a.symm (poleTurn.symm (neckPoint 1 x))))) = x
    rw [a.apply_symm_apply, poleTurn.apply_symm_apply,
      (isNeckPoint_neckPoint (hx0 hx)).neckCoord_eq (by rw [one_smul]; linarith), one_smul]
  have hsr {z : Z} (hz : ‖r z‖ < 3 / 4) : s (r z) = z := by
    have h1 := (isNeckPoint_neckCoord (u := poleTurn (a z)) (by linarith)).eq_neckPoint.2
    show a.symm (poleTurn.symm (neckPoint 1 (neckCoord (poleTurn (a z))))) = z
    rw [← h1, poleTurn.symm_apply_apply, a.symm_apply_apply]
  have hr {z : Z} (hz : ‖r z‖ < 3 / 4) :
      IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ r z :=
    ((a.trans poleTurn).isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorphAt_neckCoord hz)
  have hs : ContinuousOn s (ball 0 (3 / 4)) := fun x hx =>
    (a.symm.continuous.continuousAt.comp (poleTurn.symm.continuous.continuousAt.comp
      (contMDiffAt_neckPoint (hx0 (mem_ball_zero_iff.1 hx))).continuousAt)).continuousWithinAt
  have hO {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : ∀ x ∈ A, ‖x‖ < 3 / 4) :
      r ⁻¹' A = s '' A := by
    refine Subset.antisymm (fun z hz => ⟨r z, hz, hsr (hA _ hz)⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (congrArg (· ∈ A) (hrs (hA x hx))).mpr hx
  have hOo : IsOpen (r ⁻¹' ball 0 (3 / 4)) := isOpen_iff_mem_nhds.2 fun z hz =>
    (hr (mem_ball_zero_iff.1 hz)).contMDiffAt.continuousAt (isOpen_ball.mem_nhds hz)
  have hOp : IsPreconnected (r ⁻¹' ball 0 (3 / 4)) := by
    rw [hO fun x => mem_ball_zero_iff.1]
    exact (convex_ball _ _).isPreconnected.image s hs
  obtain ⟨r', hr'⟩ : ∃ r' : Z → EuclideanSpace ℝ (Fin 3), ∀ z ∈ r ⁻¹' ball 0 (3 / 4),
      IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ r' z ∧
        o.PreservesAt (Orientation.euclidean 3) r' z := by
    rcases o.forall_preservesAt_or_forall_neg (Orientation.euclidean 3) (n := ∞) (by simp) hOp
      fun z hz => hr (mem_ball_zero_iff.1 hz) with h | h
    · exact ⟨r, fun z hz => ⟨hr (mem_ball_zero_iff.1 hz), h z hz⟩⟩
    · refine ⟨fun z => -r z, fun z hz => ?_⟩
      have h1 := hr (mem_ball_zero_iff.1 hz)
      have h2 := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ
        (Fin 3))).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (r z)
      exact ⟨h1.comp _ _ h2, (preservesAt_neg _).comp (h z hz) (h2.mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp))⟩
  have hK : IsCompact (r ⁻¹' closedBall 0 (1 / 2)) := by
    have h1 : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ ball 0 (3 / 4) :=
      closedBall_subset_ball (by norm_num)
    rw [hO fun x hx => mem_ball_zero_iff.1 (h1 hx)]
    exact (isCompact_closedBall _ _).image_of_continuousOn (hs.mono h1)
  obtain ⟨A, hA, V, h1, h2, h3⟩ := hF.exists_isCovered_formAlgebra hψ
    hψ' hZ ho hOo (fun z hz => by
      have h1 : ‖Complex.arg ((a z).1 : ℂ)‖ < 3 / 4 :=
        (PiLp.norm_apply_le (r z) 1).trans_lt (mem_ball_zero_iff.1 hz)
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h2 => ?_, (a z).1.coe_ne_zero⟩
      replace h2 : Complex.arg ((a z).1 : ℂ) = Real.pi := h2
      rw [h2, Real.norm_of_nonneg Real.pi_pos.le] at h1
      linarith [Real.two_le_pi]) hr' hK (preimage_mono (closedBall_subset_ball (by norm_num)))
  exact ⟨A, hA, V, fun z hz => h1 (mem_closedBall_zero_iff.2 hz), h2, h3⟩

end FurtherProofs.SingularCube
