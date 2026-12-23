/-
The integral of the product of an angular form and a closed form over a smooth cycle.
-/
import Canon.Lemmas.AlgebraicTopology.CapEdge
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.FurtherNotions.DirectionClass.PhaseStokes
import Canon.Lemmas.FurtherNotions.DirectionClass.TurnCocycle

/-!
# Products of an angular form and a closed form over cycles

## Main definitions

* `FurtherNotions.DirectionClass.turnCap`: the cap product of a smooth chain with the cocycle of the
  turns of a map to the circle.

## Main results

* `FurtherNotions.DirectionClass.chainIntegral_wedgeOne_angularForm`: the integral over a cycle of the
  product of an angular form and a closed form is the integral of the closed form over the cap
  product.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SpinorCocycle Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The faces of the singular simplex of a smooth simplex. -/
theorem map_toSingular {k m : ℕ} (τ : SmoothSimplex I M k) (f : ⦋m⦌ ⟶ ⦋k⦌) :
    (TopCat.toSSet.obj (TopCat.of M)).map f.op τ.toSingular =
      (τ.comap f.toOrderHom).toSingular := by
  apply ((TopCat.of M).toSSetObjEquiv (op ⦋m⦌)).injective
  refine ContinuousMap.ext fun x => ?_
  rw [SmoothSimplex.toSingular_apply]
  change (TopCat.of M).toSSetObjEquiv _ τ.toSingular (stdSimplex.map f.toOrderHom x) = _
  rw [SmoothSimplex.toSingular_apply]
  rfl

/-- The cap product of a smooth chain with the turns of a map to the circle: a simplex goes to the
face opposite to its first vertex, with the turns along the first edge as a coefficient. -/
def turnCap (θ : M → ℂ) (k : ℕ) :
    (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] (SmoothSimplex I M k →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun τ => Finsupp.single (τ.comap (Fin.succAbove 0))
    (factorCochain θ (τ.comap (frontFace 1 (k + 1)).toOrderHom).toSingular)

/-- The singular chain of the cap product. -/
theorem toSingularChain_turnCap (θ : M → ℂ) (k : ℕ) (c : SmoothSimplex I M (k + 1) →₀ ℤ) :
    toSingularChain k (turnCap θ k c) =
      frontCapChain 1 k (k + 1) (factorCochain θ) (toSingularChain (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single τ n =>
    have hb : ⇑(backFace k (k + 1)).toOrderHom = Fin.succAbove (0 : Fin (k + 2)) := by
      funext i
      refine Fin.ext ?_
      rw [Fin.zero_succAbove, Fin.val_succ]
      show k + 1 - (k - i.val) = _
      have : i.val < k + 1 := i.2
      omega
    rw [turnCap, frontCapChain, toSingularChain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_zsmul, toSingularChain_single, map_toSingular,
      map_toSingular, hb]

/-- The cap product of a smooth cycle is a smooth cycle. -/
theorem chainBoundary_turnCap [IsManifold I ∞ M] {θ : M → ℂ} (hθ : Continuous θ) (h0 : ∀ x, θ x ≠ 0)
    {k : ℕ} {c : SmoothSimplex I M (k + 2) →₀ ℤ} (hc : chainBoundary (k + 1) c = 0) :
    chainBoundary k (turnCap θ (k + 1) c) = 0 := by
  apply toSingularChain_injective k
  rw [map_zero, ← singularChainBoundary_toSingularChain, toSingularChain_turnCap]
  have h := singularChainBoundary_frontCapChain_mem (A := ∅)
    (singularCoboundary_factorCochain hθ h0) (μ := toSingularChain (k + 2) c) (by
      rw [singularChainBoundary_toSingularChain, hc, map_zero]
      exact Submodule.zero_mem _)
  exact eq_zero_of_mem_singularChainsIn_of_disjoint (Set.disjoint_empty _) h h

/-- **The integral of a product over a cycle**: the integral of the product of the angular form of a
map to the circle and a closed form is the integral of the closed form over the cap product. -/
theorem chainIntegral_wedgeOne_angularForm [IsManifold I ∞ M] {θ : M → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) {k : ℕ}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsSmoothForm I β)
    (hd : extDeriv I β = 0) {c : SmoothSimplex I M (k + 1) →₀ ℤ} (hc : chainBoundary k c = 0) :
    chainIntegral I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) β) c =
      chainIntegral I β (turnCap θ k c) := by
  obtain ⟨h, hh⟩ := exists_integral_wedgeOne_angularForm hθ h1 hβ hd
  have key : ∀ c : SmoothSimplex I M (k + 1) →₀ ℤ,
      chainIntegral I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) β) c =
        chainIntegral I β (turnCap θ k c) + Finsupp.linearCombination ℤ h (chainBoundary k c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      simp only [map_add, hc, hd]
      ring
    | single τ n =>
      rw [← Finsupp.smul_single_one τ n]
      simp only [map_zsmul, ← smul_add]
      refine congrArg (n • ·) ?_
      rw [chainIntegral_single, Int.cast_one, one_mul, hh, chainBoundary_single, turnCap,
        Finsupp.linearCombination_single, one_smul, chainIntegral_single, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
  rw [key, hc, map_zero, add_zero]

end FurtherNotions.DirectionClass
