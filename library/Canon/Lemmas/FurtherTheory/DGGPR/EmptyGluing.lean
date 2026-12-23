/-
Gluings of decorated cobordisms along surfaces without points.
-/
import Canon.Lemmas.DGGPR.EmptyCobordism
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.StatementNotions.DGGPR.GluingTarget

/-!
# Gluings along surfaces without points

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.weight_eq_add`: the weights are added.
* `DGGPR.DecoratedCobordism.ofIsEmpty_isGluing`: the empty cobordism of weight zero is a unit.
-/

open BordismB CategoryTheory MonoidalCategory

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- The weight of a gluing along a surface without points is the sum of the weights. -/
theorem IsGluing.weight_eq_add [IsEmpty S.surface.carrier] {M : DecoratedCobordism R S}
    {N : DecoratedCobordism S T} {X : DecoratedCobordism R T} (h : M.IsGluing N X) :
    X.weight = M.weight + N.weight := by
  obtain ⟨-, -, -, -, -, -, β, -, hX⟩ := h
  have hsub : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) := by
    have := AlgebraicTopology.isEmpty_singularSimplex (X := S.surface.carrier) 1
    unfold AlgebraicTopology.singularCohomologyB
    infer_instance
  rw [hX, LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]

/-- The empty cobordism of weight zero changes no filling. -/
theorem ofIsEmpty_isGluing (M : DecoratedCobordism DecoratedSurface.empty S) :
    (ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty 0).IsGluing
      M M := by
  obtain ⟨M', hM'⟩ := (ofIsEmpty (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty 0).exists_isGluing M
  exact StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hM' (refl_gluing
    (isMappingCylinder_ofIsEmpty _ _ _) hM')

end DGGPR.DecoratedCobordism
