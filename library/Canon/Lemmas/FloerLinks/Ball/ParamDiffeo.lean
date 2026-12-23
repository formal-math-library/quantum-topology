/-
The diffeomorphism of a parametrised 4-ball with the unit ball.
-/
import Canon.Lemmas.FoamCategories.Ball.LinkBall
import Canon.Lemmas.FloerLinks.Ball.ToUnitBall

/-!
# Parametrised balls are diffeomorphic to the unit ball

The diffeomorphism that inverts a parametrisation by the closed unit ball, as a map from the unit
ball, and its orientation.

## Main results

* `FloerLinks.Ball.paramDiffeo`: the diffeomorphism.
* `FloerLinks.Ball.preserves_paramDiffeo`: it preserves the orientations.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold Filter FoamCat

noncomputable section

namespace FloerLinks.Ball

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ : EuclideanSpace ℝ (Fin 4) → W} (hφ : IsBallParametrization o φ)

/-- A parametrised ball is diffeomorphic to the unit ball. -/
def paramDiffeo : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W :=
  (LinkedBall.exists_diffeomorph_unitBall hφ).choose

/-- The values of the diffeomorphism. -/
theorem paramDiffeo_apply (x : UnitBall.Pt) : paramDiffeo hφ x = φ (UnitBall.val x) :=
  (LinkedBall.exists_diffeomorph_unitBall hφ).choose_spec.1 x

/-- The diffeomorphism at a retracted point of the ball. -/
theorem paramDiffeo_retract {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    paramDiffeo hφ (UnitBall.retract x) = φ x :=
  (paramDiffeo_apply hφ _).trans (congrArg φ (UnitBall.coe_retract hx))

/-- The differential of the diffeomorphism. -/
theorem mfderiv_paramDiffeo (x : UnitBall.Pt) (v : TangentSpace (𝓡∂ 4) x) :
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (paramDiffeo hφ) x v =
      mfderivWithin (𝓡 4) (𝓡∂ 4) φ (closedBall 0 1) (UnitBall.val x) (UnitBall.dVal x v) := by
  have hx : UnitBall.val x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_closedBall_zero_iff.2 (UnitBall.norm_val_le x)
  have h := mfderivWithin_comp (I := 𝓡∂ 4) (I' := 𝓡 4) (I'' := 𝓡∂ 4) x
    ((hφ.1 _ hx).mdifferentiableWithinAt (by simp))
    ((UnitBall.contMDiff_val x).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (fun y _ => mem_closedBall_zero_iff.2 (UnitBall.norm_val_le y) :
      MapsTo UnitBall.val univ (closedBall 0 1)) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ] at h
  rw [show (paramDiffeo hφ : UnitBall.Pt → W) = φ ∘ UnitBall.val from
    funext (paramDiffeo_apply hφ)]
  exact DFunLike.congr_fun h v

/-- The diffeomorphism preserves the orientations. -/
theorem preserves_paramDiffeo : UnitBall.orientation.Preserves o (paramDiffeo hφ) := by
  intro x
  have hpx := paramDiffeo_apply hφ x
  let A : TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) (paramDiffeo hφ x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (paramDiffeo hφ) x).toLinearMap
      ((paramDiffeo hφ).mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨A, fun v => rfl, ?_⟩
  have hx := UnitBall.norm_val_le x
  obtain ⟨b, hb, hbo⟩ := hφ.2.2.2 (UnitBall.val x) (mem_closedBall_zero_iff.2 hx)
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
  have ho : UnitBall.orientation.toFun x = (e.map (UnitBall.valEquiv x).symm).orientation := by
    rw [Basis.orientation_map, Basis.orientation_reindex]
    rfl
  have hb' : (e.map (UnitBall.valEquiv x).symm).map A = b := Basis.eq_of_apply_eq fun i => by
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm).surjective i
    refine Eq.trans ?_ (hb j).symm
    rw [Basis.map_apply, Basis.map_apply]
    show mfderiv (𝓡∂ 4) (𝓡∂ 4) (paramDiffeo hφ) x ((UnitBall.valEquiv x).symm _) = _
    rw [mfderiv_paramDiffeo]
    show mfderivWithin _ _ φ _ _ (UnitBall.valEquiv x ((UnitBall.valEquiv x).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [e]
  rw [ho]
  erw [← Basis.orientation_map, hb', hbo]
  exact eq_of_heq (congr_arg_heq o.toFun hpx.symm)

end FloerLinks.Ball

end
