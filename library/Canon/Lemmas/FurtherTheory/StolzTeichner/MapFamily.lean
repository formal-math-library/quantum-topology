import Canon.Lemmas.FurtherTheory.StolzTeichner.FunctionsTopology
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapModule

/-!
# Graded topological modules over the exterior algebra as families

The maps from a superdomain `W^{p|q}` to a graded topological module over the exterior algebra on
`q` generators are a family over it.  Over `ℝ^{0|q}` its global sections are the elements of the
module.

## Main definitions

* `FurtherTheory.CSManifold.mapFamily`: the family.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

namespace FurtherTheory.CSManifold

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

theorem continuous_repr_values (U : Opens (superDomain p q W).space) (w : U)
    (s : Finset (Fin q)) : Continuous[(superDomain p q W).functionsTopology U, _]
      fun a => (grassmannBasis q).repr (values U a w) s := by
  let := (superDomain p q W).functionsTopology U
  refine continuous_iff_continuousAt.2 fun a => ?_
  have := tendsto_functions_iff.1 (tendsto_id (x := 𝓝 a)) (domainTrivialization p q W) s []
  exact ((continuous_eval_const
    (⟨w.1.1, w.1, w.2, rfl⟩ : (domainTrivialization p q W).coords U)).tendsto _).comp this

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [CompleteSpace E] [T2Space E] [LocallyConvexSpace ℝ E]

/-- The family of maps to a graded topological module over the exterior algebra. -/
def mapFamily (W : Opens (EuclideanSpace ℝ (Fin p)))
    (ρ : ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] Module.End ℂ E) (hρ : ∀ v, Continuous (ρ v))
    (P : E →L[ℂ] E) (hP : ∀ x, P (P x) = x)
    (hPρ : ∀ v x, P (ρ v x) = ρ (CliffordAlgebra.involute v) (P x)) :
    ModuleSheaf (superDomain p q W) where
  sections U := U → E
  module U := mapModule U ρ
  isScalarTower U := isScalarTower_map U ρ
  continuous_smul U := continuous_smul_map U ρ hρ (continuous_repr_values U)
  parity U := P.toLinearMap.compLeft U
  parity_parity _ x := funext fun w => hP (x w)
  parity_smul _ _ _ := funext fun _ => hPρ _ _
  continuous_parity _ := continuous_pi fun w => P.continuous.comp (continuous_apply w)
  restrict := restrictMap
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  restrict_smul _ _ _ := rfl
  restrict_parity _ _ := rfl
  glue := glue_map
  isInducing_restrict := isInducing_restrictMap

end FurtherTheory.CSManifold

end
