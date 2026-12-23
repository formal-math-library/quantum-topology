/-
The torus on the differentials on the spheres of a graph of maps.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.EndForms
import Canon.Lemmas.GromovWitten.ToricMaps.EndValues

/-!
# The torus on differentials with poles at the ends of the spheres

A stable map to the toric threefold `X` that the torus fixes is given along a graph.  The torus acts
on the differentials on the sphere of an edge with values in the pulled back cotangent bundle and
with simple poles at the ends.  It multiplies the residues at an end by the weights of the torus in
the chart of its triangle.  So it acts on the differentials whose residues at every vertex add up to
zero.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.sphereFormAction`: the torus on one sphere.
* `GromovWitten.ToricTriangulation.MapGraph.coverFormAction`: the torus on the differentials whose
  residues at every vertex add up to zero.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A rotation of the sphere is zero at its ends. -/
theorem sphereField_mem_vectorFieldsVanishing (r : ℂ) :
    sphereField 0 r 0 ∈ vectorFieldsVanishing {((0 : ℂ) : OnePoint ℂ), ∞} := by
  refine ⟨sphereField_mem, ?_⟩
  rintro _ (rfl | rfl)
  exacts [fieldValue_sphereField_zero .., (fieldValue_sphereField_infty ..).trans neg_zero]

end GromovWitten.FixedMaps

namespace GromovWitten.ToricTriangulation.MapGraph

open FixedMaps

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (L : X.MapGraph V E n) (u : Fin 3 → ℂ)

/-- The **torus on the differentials on the sphere of an edge**. -/
def sphereFormAction (k : E) : Module.End ℂ (L.sphereForms k) :=
  tangentPoleAction (toFinite _) (mdifferentiable_coverMap k) (isTorusField_coverMap u k)
    fun e _ => apply_eq_zero_of_mem (sphereField_mem_vectorFieldsVanishing _) e

/-- **The torus multiplies the residues** by its weights. -/
theorem endResidue_sphereFormAction (s : E × Bool) (l : Fin 3) (η : L.sphereForms s.1) :
    L.endResidue s l (L.sphereFormAction u s.1 η) =
      -X.torusWeight u (L.place (L.ends s.1 s.2)) (l + 1) * L.endResidue s l η :=
  (L.hasSimpleResidue_endResidue s l _).unique (hasSimpleResidue_tangentPoleAction (toFinite _)
    (mdifferentiable_coverMap s.1) (isTorusField_coverMap u s.1) _ η (endPoint_mem s.2)
    (L.coverMap_endPoint_mem_source s) (L.hasSimpleResidue_endResidue s l η))

variable [Fintype E] [DecidableEq V]

/-- The **torus on the differentials on the spheres** whose residues at every vertex add up to
zero. -/
def coverFormAction : Module.End ℂ L.coverForms :=
  (LinearMap.pi fun k => L.sphereFormAction u k ∘ₗ LinearMap.proj k).restrict fun η hη =>
    mem_coverForms.2 fun v l => by
      have h (s) (hs : s ∈ L.edgeEnds v) : L.endResidue s l (L.sphereFormAction u s.1 (η s.1)) =
          -X.torusWeight u (L.place v) (l + 1) * L.endResidue s l (η s.1) := by
        rw [endResidue_sphereFormAction, CurveGraph.mem_edgeEnds.1 hs]
      refine (Finset.sum_congr rfl h).trans ?_
      rw [← Finset.mul_sum, mem_coverForms.1 hη, mul_zero]

end GromovWitten.ToricTriangulation.MapGraph
