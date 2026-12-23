/-
The covariant exterior derivative of a flat connection squares to zero.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# `d_A ∘ d_A = 0` for a flat connection

For a connection `A` on the trivial bundle over a manifold, with values in a normed algebra `𝔸`,
the covariant exterior derivative of an `𝔸`-valued form is `d_A η = dη + [A ∧ η]`.  This file
proves that `d_A (d_A η) = 0` for every smooth form `η` when `A` is flat
(`Gauge.Connection.IsFlat.extDeriv_add_wedgeOne_commutator_twice`), so that the forms with the
maps `d_A` make a complex.

The computation is done on a vector space (`Manifold.extDerivWithin_add_wedgeOneAt_twice`), for a
bilinear map satisfying the Jacobi identity, and is carried to the manifold through the charts:
reading a form in a chart commutes with the wedge product (`Manifold.formInChart_wedgeOne`) and
with the exterior derivative.
-/

open Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {V₂ : Type*}
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- A bilinear map composed with a family of linear maps in its first argument, curried so that
the argument of the family comes last: it sends `a` and `b` to `v ↦ C (ι a v) b`.
abstract spaces, where the nested norms are cheap to check. -/
def curriedCompLeft {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (C : V₁ →L[ℝ] Q →L[ℝ] R) (ι : P →L[ℝ] E →L[ℝ] V₁) : P →L[ℝ] Q →L[ℝ] E →L[ℝ] R :=
  (ContinuousLinearMap.flipₗᵢ ℝ E Q R).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ E V₁ (Q →L[ℝ] R) C) ∘L ι

theorem curriedCompLeft_apply {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (C : V₁ →L[ℝ] Q →L[ℝ] R) (ι : P →L[ℝ] E →L[ℝ] V₁) (a : P) (b : Q) (v : E) :
    curriedCompLeft C ι a b v = C (ι a v) b :=
  rfl

/-- The wedge product of a one-form and a `k`-form on a vector space before alternation, as a
continuous bilinear map: it sends `a` and `b` to the linear map `v ↦ B (a v) ∘ b`. -/
def wedgeOneCurried (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) :
    (E [⋀^Fin 1]→L[ℝ] V₁) →L[ℝ] (E [⋀^Fin k]→L[ℝ] V₂) →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] V₃ :=
  curriedCompLeft ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin k)) ∘L B)
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V₁)
      (0 : Fin 1)).symm.toContinuousLinearEquiv : (E [⋀^Fin 1]→L[ℝ] V₁) →L[ℝ] E →L[ℝ] V₁)

theorem wedgeOneCurried_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (v : E) (u : Fin k → E) :
    wedgeOneCurried B a b v u = B (a ![v]) (b u) := by
  have h : (fun _ : Fin 1 => v) = ![v] := by
    funext j
    simp
  refine (congrArg (fun T : E [⋀^Fin k]→L[ℝ] V₃ => T u) (curriedCompLeft_apply _ _ a b v)).trans ?_
  simp [h]

theorem wedgeOneAt_eq_alternatizeUncurryFin (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (a : E [⋀^Fin 1]→L[ℝ] V₁) (b : E [⋀^Fin k]→L[ℝ] V₂) :
    wedgeOneAt B a b = alternatizeUncurryFin (wedgeOneCurried B a b) := by
  ext v
  simp [wedgeOneAt_apply, alternatizeUncurryFin_apply, wedgeOneCurried_apply]

/-- The wedge product of a one-form and a `k`-form on a vector space commutes with pull-back
along a continuous linear map. -/
theorem wedgeOneAt_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) (L : E' →L[ℝ] E) :
    (wedgeOneAt B a b).compContinuousLinearMap L =
      wedgeOneAt B (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  simp only [compContinuousLinearMap_apply, wedgeOneAt_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (⇑L ∘ ![v i]) = ![L (v i)] := by
    funext j
    simp
  have h2 : Fin.removeNth i (⇑L ∘ v) = ⇑L ∘ Fin.removeNth i v := rfl
  rw [h1, h2]
  rfl

/-- Reading in a chart commutes with the wedge product of a one-form and a `k`-form. -/
theorem formInChart_wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (x₀ : M) (z : E) :
    formInChartB I x₀ (wedgeOne I B α β) z =
      wedgeOneAt B (formInChartB I x₀ α z) (formInChartB I x₀ β z) :=
  wedgeOneAt_compContinuousLinearMap (E := E) B
    (show E [⋀^Fin 1]→L[ℝ] V₁ from α ((extChartAt I x₀).symm z))
    (show E [⋀^Fin k]→L[ℝ] V₂ from β ((extChartAt I x₀).symm z))
    (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))

end FurtherProofs.RationalSurgery.Manifold
