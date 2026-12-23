/-
Weights and links on the empty surface, the torus and the 3-sphere.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThreeLines
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.Skein.NonemptyLink

/-!
# Examples of weights and links

## Main results

* `Published2.maslovIndexB_intersectionForm_of_isEmpty`: over the empty surface there is no
  correction of weights.
* `Published2.maslovIndexB_cylinder_flatTorus`: over the torus the lines of the two winding classes
  and of their sum, carried through cylinders, have the Maslov index `-1`.
* `Published2.exists_link_sphere`: the 3-sphere contains a framed link with one component.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold.FlatTorus Skein

noncomputable section

namespace Published2

/-- Over a surface without points every Maslov index is zero. -/
theorem maslovIndexB_intersectionForm_of_isEmpty (N : ExtendedSurface) [IsEmpty N.surface.carrier]
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)) :
    N.intersectionForm.maslovIndexB L₁ L₂ L₃ = 0 := by
  have : Subsingleton (singularCohomologyB ℝ N.surface.carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := N.surface.carrier) 1
    unfold singularCohomologyB
    infer_instance
  rw [Subsingleton.elim L₂ L₃]
  exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _ fun a _ b _ => by
    rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]

/-- The sum of the two winding classes of the torus is not zero. -/
theorem windingClassSum_ne_zero :
    windingClassOne ℝ + windingClassTwo ℝ ≠ 0 := fun h => by
  have h' := periodForm_windingClassOne ℝ (windingClassOne ℝ + windingClassTwo ℝ)
  rw [h, map_zero, ← h, map_add, periodTwo_windingClassOne, periodTwo_windingClassTwo] at h'
  norm_num at h'

/-- Over the torus the lines of the two winding classes and of their sum, carried through
cylinders, have the Maslov index `-1`. -/
theorem maslovIndexB_cylinder_flatTorus
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1)}
    (hβ : flatTorus.IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.maslovIndexB ((cylinder flatTorus).pushLagrangian (Submodule.span ℝ {windingClassOne ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ}) ((cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) = -1 := by
  have hne : periodForm ℝ (windingClassOne ℝ) (windingClassTwo ℝ) ≠ 0 := by
    rw [periodForm_windingClassOne_windingClassTwo]
    exact one_ne_zero
  have h := BordismPresentation.SignatureLayer.maslovIndexB_threeLines (periodForm_self ℝ) hne 1 1
  rw [one_smul, one_smul, periodForm_windingClassTwo_windingClassOne] at h
  rw [hβ.eq (isIntersectionForm_flatTorus_periodForm ℝ), pushLagrangian, pullLagrangian,
    map_comap_map_inEnd_cylinder, map_comap_map_outEnd_cylinder]
  exact h.trans (by norm_num)

/-- The 3-sphere contains a framed link with one component. -/
theorem exists_link_sphere :
    ∃ L : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier, L.numComponentsB = 1 :=
  haveI : BoundarylessManifold (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)))
  FramedLink.exists_numComponents_eq_one (BordismB.sphere 2).orientation finrank_euclideanSpace_fin
    (x := (nonempty_sphere_carrier 2).some) BoundarylessManifold.isInteriorPoint

end Published2
