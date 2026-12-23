import Canon.Bridge.Proofs.Heegaard.Tunnel.KeptBranches
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.QuaternionFrame
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have

/-!
# The three-sphere in the coordinates of space

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.exists_coframe_stereo`: a coframe of the three-sphere
  which is the identity at the origin of space.
* `FurtherProofs.DInvariant.SurgeryFrame.exists_sphere_function`: functions on space that are one
  far away are continuous on the three-sphere. -/

open Set Filter Function Metric

open scoped Manifold Topology ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

/-- Coordinates of space. -/
def coords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

/-- The three-sphere has a coframe. -/
theorem exists_coframe_sphere :
    ∃ Q : Canon.SphereThree → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ p, Injective (Q p)) ∧
      Continuous fun u : TangentBundle (𝓡 3) Canon.SphereThree => Q u.proj u.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hL : Continuous fun u : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) u.proj u.2 :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous).comp
        ((contMDiff_coe_sphere (m := 1)).continuous_tangentMap le_rfl)
  have hi : ∀ i, Continuous fun u : TangentBundle (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        (Manifold.quatFrame u.proj).symm u.2 i := fun i => by
    simp only [Manifold.quatFrame_symm_apply]
    exact hL.inner (Manifold.continuous_quatMul.comp
      ((continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)).prodMk continuous_const))
  refine ⟨fun p => (coords : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).comp
    (LinearMap.toContinuousLinearMap (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)
      from (Manifold.quatFrame p).symm.toLinearMap)), fun p => ?_, ?_⟩
  · exact coords.injective.comp (Manifold.quatFrame p).symm.injective
  · exact coords.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi hi))

/-- The three-sphere, seen from space. -/
def stereo (x : ℝ × ℂ) : Canon.SphereThree := Canon.toSphereThree (coords.symm x)

/-- Points of space are determined by those of the sphere. -/
theorem stereo_injective : Injective stereo :=
  Canon.toSphereThree_injective.comp coords.symm.injective

/-- The map to the sphere is smooth. -/
theorem contMDiff_stereo : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ stereo :=
  Canon.contMDiff_toSphereThree.comp coords.symm.contDiff.contMDiff

/-- The derivatives of the map to the sphere are injective. -/
theorem injective_mfderiv_stereo (x : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo x) := by
  have h := mfderiv_comp x (f := coords.symm) (g := Canon.toSphereThree)
    (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I'' := 𝓡 3)
    (Canon.contMDiff_toSphereThree.mdifferentiable (by simp) _)
    (coords.symm.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) coords.symm x =
      (coords.symm : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [mfderiv_eq_fderiv]
    exact coords.symm.fderiv
  intro v w hvw
  have h3 : ∀ v : ℝ × ℂ, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo x v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) Canon.toSphereThree (coords.symm x)
        (coords.symm v) := fun v => by
    have := congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h
    refine this.trans ?_
    show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) Canon.toSphereThree (coords.symm x))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) coords.symm x v) = _
    rw [h2]
    rfl
  exact coords.symm.injective (Canon.mfderiv_toSphereThree_injective _
    ((h3 v).symm.trans (hvw.trans (h3 w))))

/-- The three-sphere has a coframe that is the identity at the origin of space. -/
theorem exists_coframe_stereo :
    ∃ Q : Canon.SphereThree → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ p, Injective (Q p)) ∧
      Continuous (fun u : TangentBundle (𝓡 3) Canon.SphereThree => Q u.proj u.2) ∧
      (Q (stereo 0)).comp (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo 0) = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨Q, hQ, hQc⟩ := exists_coframe_sphere
  set T : ℝ × ℂ →L[ℝ] ℝ × ℂ := (Q (stereo 0)).comp (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) stereo 0)
  have hT : Injective T := (hQ _).comp (injective_mfderiv_stereo 0)
  let e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hT).toContinuousLinearEquiv
  refine ⟨fun p => (e.symm : ℝ × ℂ →L[ℝ] ℝ × ℂ).comp (Q p), fun p => e.symm.injective.comp (hQ p),
    e.symm.continuous.comp hQc, ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩

/-- A function on space that is one far away is continuous on the sphere. -/
theorem exists_sphere_function {g : ℝ × ℂ → ℂ} (hg : Continuous g)
    (h1 : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → g x = 1) :
    ∃ G : Canon.SphereThree → ℂ, Continuous G ∧ (∀ x, G (stereo x) = g x) ∧
      ∀ p, p ∉ range stereo → G p = 1 := by
  obtain ⟨R, hR⟩ := h1
  have hinv : ∀ p, p ≠ Canon.SphereThree.northPole →
      stereo (coords (Canon.ofSphereThree p)) = p := fun p hp => by
    rw [stereo, coords.symm_apply_apply, Canon.toSphereThree_ofSphereThree hp]
  have hne : ∀ x, stereo x ≠ Canon.SphereThree.northPole := fun x =>
    Canon.toSphereThree_ne_northPole _
  classical
  refine ⟨fun p => if p = Canon.SphereThree.northPole then 1
    else g (coords (Canon.ofSphereThree p)), continuous_iff_continuousAt.2 fun p => ?_,
    fun x => (if_neg (hne x)).trans ?_,
    fun p hp => if_pos (by_contra fun h => hp ⟨_, hinv p h⟩)⟩
  · by_cases hp : p = Canon.SphereThree.northPole
    · have hK : IsClosed (stereo '' closedBall 0 R) :=
        ((isCompact_closedBall _ _).image contMDiff_stereo.continuous).isClosed
      refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds
        (show p ∉ stereo '' closedBall 0 R from fun ⟨x, _, hx⟩ => hne x (hx.trans hp))] with q hq
      split_ifs with h
      · rfl
      · refine (hR _ ?_).symm
        by_contra hlt
        exact hq ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, hinv q h⟩
    · have h2 := Canon.continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hp)
      refine (hg.continuousAt.comp (coords.continuous.continuousAt.comp h2)).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
      exact (if_neg hq).symm
  · rw [stereo, Canon.ofSphereThree_toSphereThree, coords.apply_symm_apply]

end FurtherProofs.DInvariant.SurgeryFrame
