/-
The infinitesimal Poisson structure on representations in `GL(n)` of a real division algebra.
-/
import Canon.Lemmas.Goldman.Product.Infinitesimal
import Canon.Lemmas.Goldman.Product.TraceForm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The infinitesimal Poisson structure for `GL(n, K)`

At a representation in `GL(n, K)` whose centraliser is smallest the velocities of curves are the
cocycles, the real characters have differentials on first cohomology, and the real trace form
makes first cohomology symplectic.

## Main results

* `Goldman.exists_matrix_differential`, `Goldman.exists_matrix_fundamentalForm`.
-/

open groupCohomology
open scoped Manifold ContDiff Matrix.Norms.Operator

noncomputable section

namespace Goldman

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
  [CompleteSpace K] {n : ℕ}

/-- The real character as a linear functional. -/
def characterFunctional : Matrix (Fin n) (Fin n) K →ₗ[ℝ] ℝ where
  toFun A := realCharacter A
  map_add' := realCharacter_add
  map_smul' := realCharacter_smul

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- The real character of a value has a differential on first cohomology. -/
theorem exists_matrix_differential {π : Type} [Group π]
    (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) (γ : π) :
    let I := 𝓘(ℝ, Matrix (Fin n) (Fin n) K)
    let A := Rep.of ((LieGroup.adRepresentation I (Matrix (Fin n) (Fin n) K)ˣ).comp φ)
    ∃ L : H1 A →ₗ[ℝ] ℝ, ∀ c : ℝ → (π →* (Matrix (Fin n) (Fin n) K)ˣ), IsSmoothCurve I c →
      c 0 = φ → ∀ u : cocycles₁ A, (∀ δ, u δ = velocity I c δ) →
        deriv (fun t => realCharacter (c t γ : Matrix (Fin n) (Fin n) K)) 0 = L (H1π A u) :=
  exists_differential (R := Matrix (Fin n) (Fin n) K) (φ := φ) characterFunctional
    (fun a b => realCharacter_mul_comm a b) γ

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- At a representation with smallest centraliser the velocities are the cocycles and the cup
product on the fundamental class is a symplectic form on first cohomology, so every functional is
the pairing with a unique class. -/
theorem exists_matrix_fundamentalForm {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [T2Space S] [ConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (x : S)
    (φ : (FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ)
    (hφ : Module.finrank ℝ (Subalgebra.centralizer ℝ
        (Set.range fun γ => (φ γ : Matrix (Fin n) (Fin n) K))) =
      Module.finrank ℝ (Subalgebra.center ℝ (Matrix (Fin n) (Fin n) K))) :
    let I := 𝓘(ℝ, Matrix (Fin n) (Fin n) K)
    let A := Rep.of ((LieGroup.adRepresentation I (Matrix (Fin n) (Fin n) K)ˣ).comp φ)
    (∀ u : cocycles₁ A, ∃ c, IsSmoothCurve I c ∧ c 0 = φ ∧ ∀ δ, u δ = velocity I c δ) ∧
    (∀ c, IsSmoothCurve I c → c 0 = φ → ∃ u : cocycles₁ A, ∀ δ, u δ = velocity I c δ) ∧
    (∃ c, IsFundamentalGroupCycle oS x c) ∧
    ∃ Ω : LinearMap.BilinForm ℝ (H1 A), Ω.IsAlt ∧ Ω.Nondegenerate ∧
      (∀ c, IsFundamentalGroupCycle oS x c → ∀ u v : cocycles₁ A,
        Ω (H1π A u) (H1π A v) = cupPairing I (realTraceForm K (Fin n)) φ c u v) ∧
      ∀ L : H1 A →ₗ[ℝ] ℝ, ∃ X, ∀ Y, Ω X Y = L Y :=
  exists_isFundamentalForm (R := Matrix (Fin n) (Fin n) K) characterFunctional
    (fun a b => realCharacter_mul_comm a b)
    (fun _ h => eq_zero_of_forall_realTraceForm_eq_zero h) oS x φ
    (mem_minimal_of_finrank_centralizer φ hφ) (realTraceForm K (Fin n)) fun _ _ => rfl

end Goldman
