/-
The Euler class of the maps near the fixed maps with one numbered graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle
import Canon.Lemmas.GromovWitten.VirtualClass.GraphCharts
import Canon.Lemmas.GromovWitten.VirtualClass.SidesEuler

/-!
# The Euler class of a numbered graph

The stable maps that a torus fixes and that have one numbered graph are given by the curves at its
vertices.  The stable maps near them are given by vectors of the charts at the vertices: there is a
map where the residues vanish.  So the residues and the branch points have an equivariant Euler
class over the moduli space of the curves at the vertices.

## Main definitions

* `GromovWitten.FixedMaps.graphEuler`: the Euler class.
-/

open GromovWitten.TorusKnotBrane Polynomial StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ}

/-- The **Euler class** of the residues and the branch points of the stable maps near the fixed maps
with a given numbered graph, with the parameter of the torus.  In the charts the branch points are
homogeneous of the degree `m`, a common multiple of the degrees of the covers.  It does not depend
on `m` nor on the coordinates at the marked points: `graphEuler_eq`.  It is the class of the moving
deformations and obstructions, times the weights of the branch points: `eval_graphEuler_mul`. -/
def graphEuler (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) :
    (evenRing (∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ ![] v)))[X] :=
  have hm : 0 < ∏ k, (Γ.degree k : ℕ) := Finset.prod_pos fun k _ => Γ.degree_pos k
  VertexChart.sidesEuler (fun v => vertexChart hd hm
    (fun k => Finset.dvd_prod_of_mem (fun k => (Γ.degree k : ℕ)) (Finset.mem_univ k))
      (exists_isMarkCoordinates (Γ.genus v) (numPoints Γ ![] v) _).choose_spec)
    (two_lt_numPoints Γ ![]) hm

end GromovWitten.FixedMaps
