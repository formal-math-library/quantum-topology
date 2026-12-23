/-
Mapping cylinders of diffeomorphisms that move the Lagrangian subspace.
-/
import Canon.Lemmas.Links2.DecoratedSurface.Lagrangian
import Canon.Lemmas.Links2.ExtendedSurface.MappingCylinder

/-!
# Mapping cylinders and Lagrangian subspaces

An orientation-preserving diffeomorphism of extended surfaces need not carry one Lagrangian subspace
to the other.  It is an isomorphism onto the target with the image of the first subspace, followed
by a change of the subspace, and its mapping cylinder is composed in the same way.

## Main results

* `Published2.ExtendedSurface.of_mappingCylinder_eq_comp_cylinder`
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

namespace Published2.ExtendedSurface

variable {S T : ExtendedSurface}

/-- **Mapping cylinders of all diffeomorphisms.**  The mapping cylinder of an orientation-preserving
diffeomorphism is the composite of the mapping cylinder of an isomorphism, onto the target with the
image of the Lagrangian subspace, and of the cylinder between the two Lagrangian subspaces. -/
theorem of_mappingCylinder_eq_comp_cylinder
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    ∃ hL : T.surface.IsLagrangianB
        (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)),
      IsIsomorphism S ⟨T.surface, _, hL⟩ f.toHomeomorph ∧
      Hom.of (ExtendedBordismB.mappingCylinder f hf) =
        (Hom.of (@ExtendedBordismB.mappingCylinder S ⟨T.surface, _, hL⟩ f hf)).comp
          (Hom.of (ExtendedBordismB.cylinder T.surface hL T.isLagrangian)) := by
  have hL := DecoratedSurface.isLagrangianB_comap f hf S.isLagrangian
  have h : IsIsomorphism S ⟨T.surface, _, hL⟩ f.toHomeomorph := isIsomorphism_toHomeomorph hf rfl
  refine ⟨hL, h, ?_⟩
  refine (of_mappingCylinder f hf).trans (.trans ?_ (of_mappingCylinder_comp (T := ⟨_, _, hL⟩) f h
    (Hom.of (ExtendedBordismB.cylinder T.surface hL T.isLagrangian))).symm)
  exact Hom.ext (BordismB.Hom.comp_id _).symm rfl

end Published2.ExtendedSurface
