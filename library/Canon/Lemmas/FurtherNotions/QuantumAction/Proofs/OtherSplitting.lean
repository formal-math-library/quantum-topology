/-
The spaces of two Heegaard splittings along the same surface.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyBordism
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SplittingSpace
import Canon.Lemmas.FurtherNotions.QuantumAction.SplittingSurface
import Canon.Lemmas.WRT.WittenValue
import Canon.QuantumRep.CurveOperator

/-!
# The space of a surface does not depend on the splitting

Two Heegaard splittings of the 3-sphere along the same oriented surface `F` both have the vector
space of the surface as their space.  So there is an isomorphism of their spaces which carries the
operator of every skein of `F × ℝ` to its operator for the other splitting.

## Main results

* `FurtherNotions.QuantumAction.exists_linearEquiv_skeinOperator`: the isomorphism.
* `FurtherNotions.QuantumAction.exists_linearEquiv_curveOperator`: the same for the curve operators of
  the SU(2) theory.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s s' : HeegaardSplitting oF g)

/-- **The space of a surface does not depend on the splitting.**  For two Heegaard splittings of the
3-sphere along the same oriented surface there is an isomorphism of their spaces that commutes with
the operators of all skeins of the surface. -/
theorem exists_linearEquiv_skeinOperator {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s' ℂ A, ∀ x : SkeinAlgebra oF ℂ A,
      Θ.conj (skeinOperator s ℂ A x) = skeinOperator s' ℂ A x := by
  obtain ⟨S, e, he⟩ := s.exists_extendedSurface
  have key : ∀ t : HeegaardSplitting oF g, ∃ Θ : BHMVSpace t ℂ A ≃ₗ[ℂ] StateSpace p A S,
      ∀ x : SkeinAlgebra oF ℂ A, Θ.conj (skeinOperator t ℂ A x) =
        surfaceMap hp hA S (SkeinModule.map (thickenedOrientation oF)
          (thickenedOrientation S.surface.orientation) ℂ A (Prod.map e id) x) := fun t => by
    obtain ⟨H, -, ι, ε, -, -, -, -, -, -, hι, hε, hcol⟩ := exists_handlebody_isInside t S.surface he
    obtain ⟨Θ, -, hΘ⟩ := exists_linearEquiv_of_collar t hp hA he hε
      (H := (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S)) hι hcol
    refine ⟨Θ, fun x => LinearMap.ext fun v => ?_⟩
    rw [LinearEquiv.conj_apply_apply]
    refine (LinearMap.congr_fun (hΘ x) (Θ.symm v)).symm.trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Θ.apply_symm_apply]
  obtain ⟨Θ, hΘ⟩ := key s
  obtain ⟨Θ', hΘ'⟩ := key s'
  refine ⟨Θ.trans Θ'.symm, fun x => Θ'.conj.injective ?_⟩
  rw [hΘ', ← hΘ]
  refine LinearMap.ext fun v => ?_
  simp [LinearEquiv.conj_apply_apply]

/-- **Curve operators do not depend on the splitting.**  For two Heegaard splittings of the 3-sphere
along the same oriented surface, the curve operators of all skeins are conjugate by one
isomorphism. -/
theorem exists_linearEquiv_curveOperator [T2Space F] {k : ℕ} (hk : 2 ≤ k) :
    ∃ Θ : BHMVSpace s ℂ (levelRoot k) ≃ₗ[ℂ] BHMVSpace s' ℂ (levelRoot k),
      ∀ f, Θ.conj (QuantumRep.curveOperator s k f) = QuantumRep.curveOperator s' k f := by
  have hA : orderOf (levelRoot k) = 2 * (2 * k) := by
    rw [← mul_assoc]
    exact (IsPrimitiveRoot.coe_units_iff.1 (isPrimitiveRoot_neg_exp (by omega))).eq_orderOf.symm
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_skeinOperator s s' (by omega) hA
  exact ⟨Θ, fun f => hΘ _⟩

end FurtherNotions.QuantumAction
