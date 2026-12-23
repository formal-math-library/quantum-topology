/-
Lemmas only: Wall's triple index in the composites of morphisms of surfaces.
-/
import Canon.Lemmas.FurtherTheory.Bordism.ParametrizedMorphismLaws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov

/-!
# The integer of a composite is given by Wall's triple index

A morphism of surfaces with parametrised boundary carries an integer.  The composite of two of them
has the sum of their integers and of Wall's triple index of three Lagrangian subspaces.

## Main results

* `BordismB.ParametrizedSurface.Morphism.exists_weight_comp_eq_wallTripleIndex`
-/

open AlgebraicTopology FurtherTheory.ParametrizedMorphism
open scoped Manifold ContDiff

namespace BordismB.ParametrizedSurface.Morphism

variable {S T U : ParametrizedSurface}

/-- The integer of the composite `g ∘ f` is the sum of the integers of `g` and `f` and of Wall's
triple index `σ((g f)_* L, g_* L', L'')`, where `L`, `L'` and `L''` are the Lagrangian subspaces of
the three surfaces. -/
theorem exists_weight_comp_eq_wallTripleIndex (g : Morphism T U) (f : Morphism S T) :
    ∃ (hA : ∀ a ∈ (g.comp f).push S.lagrangian, ∀ b ∈ (g.comp f).push S.lagrangian, U.form a b = 0)
      (hB : ∀ a ∈ g.push T.lagrangian, ∀ b ∈ g.push T.lagrangian, U.form a b = 0)
      (hC : ∀ a ∈ U.lagrangian, ∀ b ∈ U.lagrangian, U.form a b = 0),
      (g.comp f).weight = g.weight + f.weight + U.form.wallTripleIndex hA hB hC := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) U.surface.carrier
  have hA := isLagrangianB_push (g.comp f) (isLagrangianB_lagrangian S)
  have hB := isLagrangianB_push g (isLagrangianB_lagrangian T)
  have hC := isLagrangianB_lagrangian U
  refine ⟨hA.1, hB.1, hC.1, ?_⟩
  rw [← LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hA.1 hB.1 hC.1, comp_weight,
    ← comp_push, sub_eq_add_neg,
    ← FloerTheory.AbsoluteGrading.maslovIndexB_reverse (form_isAlt U) hA hB hC,
    LinearMap.BilinForm.maslovIndexB_rotate (form_isAlt U) hC hB hA]

end BordismB.ParametrizedSurface.Morphism
