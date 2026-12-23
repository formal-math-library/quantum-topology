import Canon.Lemmas.Links2.ProjectionConnection.Tangent
import Canon.Lemmas.Manifold.Pontryagin.BordismInvariance
import Canon.Published2.ProjectionConnection.PontryaginForm

/-!
# The first Pontryagin form of the tangent bundle

## Main results

* `Published2.ProjectionConnection.integral_pontryaginForm`: its integral over a closed oriented
  four-manifold is the same for all realisations of the tangent bundle as a direct summand of a
  trivial bundle.
-/

open scoped Manifold ContDiff

namespace Published2.ProjectionConnection

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The first Pontryagin form of the tangent bundle in terms of the coordinates of its inclusion and
projection. -/
theorem pontryaginForm_eq_form (S : Summand I E (TangentSpace I (M := M)) W) :
    pontryaginForm S = S.tangentData.form := by
  have h (T : (W →L[ℝ] W) →L[ℝ] ℝ) (a : W →L[ℝ] W) :
      ChernCharacter.idempotentForm T 2 a = Manifold.idemForm T a := by
    ext v
    refine .trans ?_ (Manifold.idemForm_apply T a v).symm
    refine (ContinuousMultilinearMap.alternatization_apply_apply _ _).trans
      (Finset.sum_congr rfl fun σ _ => ?_)
    simp [List.ofFn_succ, mul_assoc, Units.smul_def]
  funext x
  ext v
  have hc : -1 / (8 * Real.pi ^ 2) = -(1 / (8 * Real.pi ^ 2)) := by ring
  exact congrArg₂ (· * ·) hc (DFunLike.congr_fun (h _ _) _)

end Form

/-- The integral of the first Pontryagin form does not depend on the realisation of the tangent
bundle as a direct summand of a trivial bundle. -/
theorem integral_pontryaginForm (M : BordismB.ClosedOrientedManifold 4)
    (S : Summand (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) (M := M.carrier)) W) :
    Manifold.integral (𝓡 4) M.orientation (pontryaginForm S) = BordismB.pontryaginIntegral M := by
  rw [BordismB.pontryaginIntegral_eq M S.tangentData, pontryaginForm_eq_form]

end Published2.ProjectionConnection
