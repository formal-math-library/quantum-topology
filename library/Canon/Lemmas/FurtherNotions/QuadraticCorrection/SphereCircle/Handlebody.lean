/-
The product of the 2-sphere and the disc as a 2-handlebody.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Filling

/-!
# `S² × D²` is the 2-handlebody of the unknot with framing zero

The maps of the ball and of the handle to `S² × D²` are local diffeomorphisms off the corner, and
the first one preserves orientation: at the centre of the ball its differential, read in `ℝ⁴`, has
a positive determinant.

## Main results

* `FurtherNotions.SphereDisc.isTwoHandlebodyData`: the maps of the ball and of the handle.
* `FurtherNotions.SphereDisc.exists_isTwoHandlebody`: the 2-handlebody of a framed link.
-/

open Metric Set Function Module Kirby Kirby.UnknotZeroTrace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The place of the image of a point of the ball. -/
theorem place_ballMap {p : R4} (hp : ‖p‖ ≤ 1) :
    place (toFilling (ballMap p)) = placeVec (capVec 1 (uCoord p), vCoord p) := by
  rw [place, Diffeomorph.symm_apply_apply, coords_ballMap hp]

/-- The images of the axes. -/
def axisCurve (s : ℝ) : Fin 4 → R4 :=
  ![!₂[2, 4 * s / (1 + s ^ 2), 0, 2 * (1 - s ^ 2) / (1 + s ^ 2)],
    !₂[2, 0, 4 * s / (1 + s ^ 2), 2 * (1 - s ^ 2) / (1 + s ^ 2)],
    !₂[2 + s, 0, 0, 2], !₂[2, 0, 0, 2 + s]]

/-- The images of the axes in `ℝ⁴`. -/
theorem place_ballMap_single {s : ℝ} (hs : |s| ≤ 1) (j : Fin 4) :
    place (toFilling (ballMap (EuclideanSpace.single j s))) = axisCurve s j := by
  have h1 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  have hn : 1 + s ^ 2 ≠ 0 := by positivity
  have h2 : √((2 + s ^ 2) ^ 2 - 8 * s ^ 2) = 2 - s ^ 2 := by
    rw [show (2 + s ^ 2) ^ 2 - 8 * s ^ 2 = (2 - s ^ 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h3 : √((2 - s ^ 2) ^ 2) = 2 - s ^ 2 := Real.sqrt_sq (by linarith)
  rw [place_ballMap (by simpa using hs)]
  have key : ∀ p : R4, ‖p‖ = |s| → (fstSq p = s ^ 2 ∧ sndSq p = 0 ∨ fstSq p = 0 ∧ sndSq p = s ^ 2) →
      uCoord p = cmk (p 0) (p 1) ∧ vCoord p = !₂[p 2, p 3] := by
    intro p hp h
    rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hv : vSq p = 0 := by
        rw [vSq, disc, hA, hB, sub_zero, h2]
        ring
      have h23 : p 2 = 0 ∧ p 3 = 0 := by
        rw [sndSq] at hB
        exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]),
          pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)])⟩
      refine ⟨by simp [uCoord, hv], ?_⟩
      ext i
      fin_cases i <;> simp [vCoord, toPlane, h23]
    · have hu : uSq p = 0 := by
        rw [uSq, disc, hA, hB, add_zero, mul_zero, sub_zero, h3]
        ring
      have h01 : p 0 = 0 ∧ p 1 = 0 := by
        rw [fstSq] at hA
        exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]),
          pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])⟩
      refine ⟨?_, ?_⟩
      · rw [uCoord, h01.1, h01.2, smul_cmk, mul_zero]
      · ext i
        fin_cases i <;> simp [vCoord, toPlane, hu]
  obtain ⟨hu, hv⟩ := key (EuclideanSpace.single j s) (by simp) (by
    fin_cases j <;> simp [fstSq, sndSq])
  rw [hu, hv]
  fin_cases j <;> ext i <;> fin_cases i <;>
    simp [placeVec, capVec, axisCurve, Complex.sq_norm, Complex.normSq_apply]
  all_goals
    rw [← sq]
    field_simp
  all_goals ring

/-- The velocities of the images of the axes. -/
theorem hasDerivAt_axisCurve (i j : Fin 4) : HasDerivAt (fun s => axisCurve s j i)
    (!![0, 0, 1, 0; 4, 0, 0, 0; 0, 4, 0, 0; 0, 0, 0, 1] i j) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 4 * s / (1 + s ^ 2)) 4 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).const_mul 4).div
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_add 1) (by norm_num)).congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2) / (1 + s ^ 2)) 0 0 := by
    refine (((((hasDerivAt_id' (0 : ℝ)).pow 2).const_sub 1).const_mul 2).div
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_add 1) (by norm_num)).congr_deriv ?_
    norm_num
  have h3 : HasDerivAt (fun s : ℝ => 2 + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 2
  have h4 : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 0 := fun c => hasDerivAt_const 0 c
  fin_cases i <;> fin_cases j
  all_goals first | exact h1 | exact h2 | exact h3 | exact h4 _

/-- **The map of the ball preserves orientation.** -/
theorem preservesAt_ballMap {p : R4} (hp : p ∈ ball (0 : R4) 1) :
    (Manifold.Orientation.euclidean 4).PreservesAt orientation
      (fun p => toFilling (ballMap p)) p := by
  have hd : ∀ p ∈ ball (0 : R4) 1, disc p ≠ 0 := fun p hp h => by
    have hn := mem_ball_zero_iff.1 hp
    have h1 := fstSq_add_sndSq p
    have hlt : ‖p‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hn two_ne_zero
    have hD : disc p = (fstSq p - sndSq p) ^ 2 + 4 * (1 - fstSq p - sndSq p) := by
      unfold disc; ring
    nlinarith [sq_nonneg (fstSq p - sndSq p)]
  have hnh : ∀ p ∈ ball (0 : R4) 1, closedBall (0 : R4) 1 ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hloc : ∀ p ∈ ball (0 : R4) 1, IsLocalDiffeomorphWithinAt (𝓡∂ 4)
      (fun p => toFilling (ballMap p)) (closedBall 0 1) p := fun p hp =>
    (isLocalDiffeomorphWithinAt_ballMap (mem_ball_zero_iff.1 hp).le (hd p hp)).comp_diffeomorph
      toFilling
  have hsm : ∀ p ∈ ball (0 : R4) 1,
      ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ (fun p => toFilling (ballMap p)) p := fun p hp =>
    (hloc p hp).1.contMDiffAt (hnh p hp)
  have hbij : ∀ p ∈ ball (0 : R4) 1,
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (fun p => toFilling (ballMap p)) p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ := hloc p hp
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : R4) ∈ ball (0 : R4) 1 := mem_ball_self one_pos
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (convex_ball _ _).isPreconnected
    (fun x hx => (hsm x hx).of_le (by simp)) hbij h0 ?_ hp
  have hdf := (hsm 0 h0).mdifferentiableAt (by simp)
  have hdg := contMDiff_place.mdifferentiableAt (x := toFilling (ballMap 0)) (by simp)
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_place _) ?_ hdg hdf
  have hf := (mdifferentiableAt_iff_differentiableAt.1 (hdg.comp (0 : R4) hdf)).hasFDerivAt
  let D := fderiv ℝ (place ∘ fun p => toFilling (ballMap p)) 0
  have hD : ∀ i j, D (EuclideanSpace.single j 1) i =
      !![0, 0, 1, 0; 4, 0, 0, 0; 0, 4, 0, 0; 0, 0, 0, 1] i j := fun i j => by
    have hl : HasDerivAt (fun s : ℝ => (EuclideanSpace.single j s : R4))
        (EuclideanSpace.single j 1) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1 : R4)
      rw [one_smul] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      ext k
      simp
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf hl (by ext k; simp)))
    refine hc.unique ((hasDerivAt_axisCurve i j).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
    exact congrArg (fun x : R4 => x i) (place_ballMap_single (by simpa using hs) j)
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (D := D) mfderiv_eq_fderiv ?_
  have hM : LinearMap.toMatrix e e (D : R4 →ₗ[ℝ] R4) =
      !![0, 0, 1, 0; 4, 0, 0, 0; 0, 4, 0, 0; 0, 0, 0, 1] := by
    refine Matrix.ext fun i j => ?_
    rw [LinearMap.toMatrix_apply, ← hD, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [← LinearMap.det_toMatrix e, hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]

/-- **The handlebody.** -/
theorem isTwoHandlebodyData :
    IsTwoHandlebodyData orientation (Knot.SphereTube.tube 0) fillingHomeomorph
      (fun p => toFilling (ballMap p)) (fun _ q => toFilling (handleMap q)) := by
  refine ⟨fun p => rfl, fun i q => ?_, fun p hp => ?_, fun i q hq => ?_, fun p hp =>
    preservesAt_ballMap hp⟩
  · obtain rfl := Subsingleton.elim i 0
    rfl
  · refine (isLocalDiffeomorphWithinAt_ballMap (mem_closedBall_zero_iff.1 hp.1) fun h =>
      hp.2 ?_).comp_diffeomorph toFilling
    exact mem_iUnion.2 ⟨0, mem_boundaryTorus_of_disc_eq_zero (mem_closedBall_zero_iff.1 hp.1) h⟩
  · exact (isLocalDiffeomorphWithinAt_handleMap hq.1).comp_diffeomorph toFilling

/-- `S² × D²` is a 2-handlebody. -/
theorem exists_isTwoHandlebody :
    ∃ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsTwoHandlebody L Filling orientation :=
  ⟨⟨Knot.SphereTube.greatCircle, fun _ => 0⟩, inferInstance, Knot.SphereTube.tube 0, fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact Knot.SphereTube.sphereLinkingNumber_corePair_tube 0, _, _, _, isTwoHandlebodyData⟩

end FurtherNotions.SphereDisc

end
