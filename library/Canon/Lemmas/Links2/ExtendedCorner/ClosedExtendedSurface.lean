/-
Closed surfaces with a Lagrangian subspace.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Links2.ExtendedCorner.ClosedSurface
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.Published2.ExtendedCorner.Surface

/-!
# Closed surfaces with a Lagrangian subspace

## Main statements

* `Published2.isLagrangian_toBordism_iff`: on a closed surface the Lagrangian subspaces are those
  for the intersection form.
* `Published2.torusLine`: the torus with the line of a non-zero class.
-/

noncomputable section

open AlgebraicTopology BordismB Set

namespace Published2

/-- A closed surface with a subspace of its first cohomology is an extended surface exactly when the
subspace is Lagrangian for the intersection form. -/
theorem isLagrangian_toBordism_iff (X : ClosedOrientedManifold 2)
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedBordism.toBordism X).carrier ℝ 1)) :
    (L ≤ Bordism.interiorCohomology (ClosedBordism.toBordism X) 1 ∧
      (Bordism.interiorCupForm (ClosedBordism.toBordism X)).IsLagrangianB (L.submoduleOf _)) ↔
        X.IsLagrangianB L := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing X
    exact ⟨β, hβ, (isLagrangianB_submoduleOf_iff X hβ L).1 h⟩
  · rintro ⟨β, hβ, hL⟩
    exact ⟨le_top.trans_eq (interiorCohomology_eq_top _ 1).symm,
      (isLagrangianB_submoduleOf_iff X hβ L).2 hL⟩

/-- The torus with the line of a non-zero class, as an extended surface. -/
def torusLine (u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hu : u ≠ 0) :
    ExtendedSurfaceBordism (.empty 1) (.empty 1) where
  surface := ClosedBordism.toBordism flatTorus
  lagrangian := Submodule.span ℝ {u}
  isLagrangian := (isLagrangian_toBordism_iff flatTorus _).2
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      Manifold.FlatTorus.isLagrangian_periodForm_span_singleton hu⟩

end Published2
