/-
A Lagrangian subspace of two tori that mixes the components.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.FurtherTheory.HQFT.TwoTori
import Canon.Lemmas.Links2.ExtendedCorner.ClosedExtendedSurface
import Canon.Lemmas.Links2.ExtendedCorner.Componentwise

/-!
# Two tori

On two tori the classes with the same first and opposite second periods form a Lagrangian subspace
that is not given component by component.

* `Published2.mirrorTori`: the two tori with this subspace, as an extended surface.
* `Published2.not_isComponentwise_mirrorTori`: the extended surface is not componentwise.
-/

noncomputable section

open AlgebraicTopology BordismB Set Published2.ClopenHomology Manifold.FlatTorus

namespace Published2

/-- Two tori with the classes that have the same first and opposite second periods on them. -/
def mirrorTori : ExtendedSurfaceBordism (.empty 1) (.empty 1) where
  surface := ClosedBordism.toBordism (flatTorus.sum flatTorus)
  lagrangian := FurtherTheory.mirrorClasses
  isLagrangian := (isLagrangian_toBordism_iff _ _).2
    ⟨_, (isIntersectionForm_flatTorus_periodForm ℝ).sum (isIntersectionForm_flatTorus_periodForm ℝ),
      FurtherTheory.isLagrangianB_mirrorClasses⟩

/-- This extended surface is not componentwise: the part over the first torus of a class of the
subspace need not lie in the subspace. -/
theorem not_isComponentwise_mirrorTori : ¬ mirrorTori.IsComponentwise := by
  intro h
  let X := ClosedBordism.toBordism (flatTorus.sum flatTorus)
  let i₁ : C(Manifold.FlatTorus 2, X.carrier) := ⟨Sum.inl, continuous_inl⟩
  let i₂ : C(Manifold.FlatTorus 2, X.carrier) := ⟨Sum.inr, continuous_inr⟩
  obtain ⟨c, hc, hc'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1
    (windingClassOne ℝ) (windingClassOne ℝ)
  have hA : IsClopen (range i₁) := isClopen_range_inl
  have h1 := (FurtherTheory.mem_mirrorClasses.1 (h.cohomologyPart_mem hA (x := c)
    (FurtherTheory.mem_mirrorClasses.2 (by
      rw [hc, hc', periodTwo_windingClassOne, neg_zero]
      exact ⟨rfl, rfl⟩)))).1
  have h2 := (map_cohomologyPart_of_forall_mem hA i₁ mem_range_self c).trans hc
  have h3 := map_cohomologyPart_of_forall_notMem hA i₂ (fun p ⟨_, h⟩ => Sum.inl_ne_inr h) c
  have h4 := ((congrArg (periodOne ℝ) h2).symm.trans h1).trans (congrArg (periodOne ℝ) h3)
  rw [periodOne_windingClassOne, map_zero] at h4
  exact one_ne_zero h4

end Published2
