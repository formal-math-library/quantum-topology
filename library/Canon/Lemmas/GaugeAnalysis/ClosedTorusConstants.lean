/-
The operator of the flat torus on constant pairs.
-/
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.InstantonFloer.ClosedModels

/-!
# Constant pairs on the flat torus

At the
constant connection `(i, 0, 0)` the operator follows a constant gauge transformation `g` by
conjugation with `g`, not with its inverse.

* `GaugeAnalysis.ClosedTorus.exists_not_conj_inverse`: the inverse conjugation does not follow.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.ClosedTorus

/-- The coordinates of the three units. -/
theorem imUnit_parts :
    ((SingularInstanton.imUnit 0).re = 0 ∧ (SingularInstanton.imUnit 0).imI = 1 ∧
      (SingularInstanton.imUnit 0).imJ = 0 ∧ (SingularInstanton.imUnit 0).imK = 0) ∧
    ((SingularInstanton.imUnit 1).re = 0 ∧ (SingularInstanton.imUnit 1).imI = 0 ∧
      (SingularInstanton.imUnit 1).imJ = 1 ∧ (SingularInstanton.imUnit 1).imK = 0) ∧
    (SingularInstanton.imUnit 2).re = 0 ∧ (SingularInstanton.imUnit 2).imI = 0 ∧
      (SingularInstanton.imUnit 2).imJ = 0 ∧ (SingularInstanton.imUnit 2).imK = 1 := by
  simp [SingularInstanton.imUnit]

/-- The unit `(1 + k) / √2`. -/
def quarterTurn : ℍ[ℝ] := (Real.sqrt 2 / 2) • (1 + SingularInstanton.imUnit 2)

/-- It is a unit. -/
theorem norm_quarterTurn : ‖quarterTurn‖ = 1 := by
  have h : Quaternion.normSq quarterTurn = 1 := by
    rw [Quaternion.normSq_def']
    simp [quarterTurn, imUnit_parts]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg quarterTurn]

/-- **Conjugation by the inverse does not follow a gauge transformation**: with `g` constant, at
the connection `(i, 0, 0)`, the two sides differ on a constant function. -/
theorem exists_not_conj_inverse :
    ∃ (g : Manifold.FlatTorus 3 → ℍ[ℝ]) (A : Form (Manifold.FlatTorus 3))
      (u : Pair (Manifold.FlatTorus 3)), g ∈ gaugeGroup (Manifold.FlatTorus 3) ∧ IsConnection A ∧
      (ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1 ∧ (∀ x, (u.1 x).re = 0) ∧ IsConnection u.2) ∧
      extendedHessian torusModel (gaugeTransform torusModel g A)
          (fun x => g x * u.1 x * (g x)⁻¹, fun a x => g x * u.2 a x * (g x)⁻¹) ≠
        (fun x => g x * (extendedHessian torusModel A u).1 x * (g x)⁻¹,
          fun a x => g x * (extendedHessian torusModel A u).2 a x * (g x)⁻¹) := by
  refine ⟨fun _ => quarterTurn, fun a _ => if a = 0 then SingularInstanton.imUnit 0 else 0,
    (fun _ => SingularInstanton.imUnit 1, 0), ⟨contMDiff_const, fun _ => norm_quarterTurn⟩,
    fun a => ⟨contMDiff_const, fun _ => ?_⟩,
    ⟨contMDiff_const, fun _ => imUnit_parts.2.1.1, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩, fun h => ?_⟩
  · by_cases ha : a = 0 <;> simp [ha, imUnit_parts]
  · have hinv : quarterTurn⁻¹ = (Real.sqrt 2 / 2) • (1 - SingularInstanton.imUnit 2) := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_quarterTurn, one_mul,
        inv_one, one_smul]
      ext <;> simp [quarterTurn, imUnit_parts]
    have h0 := congrArg QuaternionAlgebra.imK (congrFun (congrFun (congrArg Prod.snd h) 0) 0)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    simp [extendedHessian, covDeriv, starCovCurl, gaugeTransform, Pi.zero_def, Ring.lie_def,
      torusModel_deriv_const, torusModel_structureFunction, hinv] at h0
    simp [quarterTurn, imUnit_parts] at h0
    nlinarith [h2]

end GaugeAnalysis.ClosedTorus
