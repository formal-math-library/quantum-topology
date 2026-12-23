/-
Smooth Euler structures of the annulus and of two 3-spheres.
-/
import Canon.Lemmas.ComparisonTheorems.HomologousFields.Annulus
import Canon.Lemmas.ComparisonTheorems.HomologousFields.AvoidedPoint
import Canon.Lemmas.EulerStructure.SmoothSum
import Canon.Lemmas.EulerStructure.SphereCanonical

/-!
# Smooth Euler structures of the annulus and of two 3-spheres

On the annulus `S¹ × [0, 1]` two relative vector fields are given that are not homologous, although
they can be joined by a homotopy of fields without zeros: along the boundary some field of the
homotopy does not point out of the annulus.

On the disjoint union of two 3-spheres all relative vector fields are homologous, since one point
is taken out of each of the two components.

## Main results

* `SmoothEulerStructure.not_homologous_annulus`
* `SmoothEulerStructure.nonempty_unique_twoSpheres`
-/

open Set Manifold Manifold.FlatTorus
open scoped Manifold

namespace SmoothEulerStructure

/-- On the annulus the field `w + (2 t - 1) ∂/∂t` is a relative vector field, where `w` is the unit
field of the circle or its opposite. -/
theorem isRelativeVectorField_annulus :
    IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 1)) (cylinderField (torusFrame (0 : Fin 1))) ∧
      IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 1))
        (cylinderField fun p => -torusFrame (0 : Fin 1) p) := by
  have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h =>
    one_ne_zero (α := ℝ) (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h)
  have hb : ∀ p : FlatTorus 1, p ∉ (𝓡 1).boundary (FlatTorus 1) := fun p hp => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp
  exact ⟨isRelativeVectorField_cylinderField
    ⟨(contMDiff_torusFrame 0).continuous, fun _ => h1, fun p hp => absurd hp (hb p)⟩,
    isRelativeVectorField_cylinderField ⟨continuous_tangent_neg (contMDiff_torusFrame 0).continuous,
      fun _ => neg_ne_zero.2 h1, fun p hp => absurd hp (hb p)⟩⟩

/-- **Two relative vector fields of the annulus that are not homologous.**  On `S¹ × [0, 1]` the
fields `w + (2 t - 1) ∂/∂t` and `-w + (2 t - 1) ∂/∂t`, where `w` is the unit field of the circle,
point out of the annulus at both ends, and no homotopy through fields without zeros that do so
joins them off a point. -/
theorem not_homologous_annulus :
    ¬ Homologous ((𝓡 1).prod (𝓡∂ 1)) (cylinderField (torusFrame (0 : Fin 1)))
      (cylinderField fun p => -torusFrame (0 : Fin 1) p) := fun h => by
  have hne : proj (EuclideanSpace.single 0 (1 / 2 : ℝ)) ≠ (proj 0 : FlatTorus 1) := fun h => by
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h.symm 0
    have h1 : (1 / 2 : ℝ) = n := by simpa using hn
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
    omega
  have hc : PreconnectedSpace (FlatTorus 1) :=
    (proj_surjective.pathConnectedSpace continuous_proj).connectedSpace.toPreconnectedSpace
  refine ComparisonTheorems.HomologousFields.not_areHomotopicOn_annulus
    (A := connectedComponent (proj 0, 0) \ {(proj 0, 0)})
    (q := proj (EuclideanSpace.single 0 (1 / 2 : ℝ))) (fun t => ⟨?_, fun e => hne ?_⟩)
    (ComparisonTheorems.HomologousFields.homologous_iff_areHomotopicOn.1 h (proj 0, 0))
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · exact congrArg Prod.fst e

/-- **Two 3-spheres have exactly one smooth Euler structure**: fields are compared with one point
taken out of each sphere. -/
theorem nonempty_unique_twoSpheres :
    Nonempty (Unique (SmoothEulerStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  have h1 := Manifold3.isRelativeVectorField_quatFrame_single
  refine ⟨⟨⟨sum (mk _ h1) (mk _ h1)⟩, fun e => ?_⟩⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := sum_bijective.surjective e
  induction a using Quotient.ind with | _ u
  induction b using Quotient.ind with | _ v
  exact sum_eq_sum_iff.2 ⟨Quotient.sound (Manifold.homologous_sphere_three u.2 h1),
    Quotient.sound (Manifold.homologous_sphere_three v.2 h1)⟩

end SmoothEulerStructure
