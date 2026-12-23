/-
The Euler class of the virtual normal bundle of the fixed maps with one graph, by the normalisation
sequence.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.ToricMaps.Bundles
import Canon.Lemmas.GromovWitten.ToricMaps.Graph

/-!
# The virtual normal bundle of the fixed maps with one graph

At a stable map `f : C → X` to a toric threefold that the torus fixes, the virtual normal bundle of
the space of the fixed maps is the part of `H⁰(C, f^*TX) + Def C - H¹(C, f^*TX) - Aut C` that the
torus moves.  The normalisation of the curve `C` puts the first and the third of these spaces
together from the bundles of its vertices and edges.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.weight`: the weights at the image of a vertex.
* `GromovWitten.ToricTriangulation.MapGraph.speed`: the weights with which the spheres turn.
* `GromovWitten.ToricTriangulation.MapGraph.normalClass`: the Euler class.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.isUnit_normalClass`
-/

open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open StableNodalCurve (Moduli)

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (Γ : X.MapGraph V E n) (u : Fin 3 → ℂ)

/-- The weights of the torus on the tangent space of the threefold at the image of a vertex. -/
def weight (v : V) : Fin 3 → ℂ :=
  X.torusWeight u (Γ.place v)

/-- The weight with which the torus turns the sphere of an edge at its first end.  The sphere covers
an invariant curve, and the weight there is divided by the degree. -/
def speed (k : E) : ℂ :=
  Γ.weight u (Γ.ends k false) (Γ.axis k false) / Γ.degree k

/-- The torus turns the tangent lines of an invariant curve at its two ends in opposite
directions. -/
theorem weight_axis_true (k : E) : Γ.weight u (Γ.ends k true) (Γ.axis k true) =
    -Γ.weight u (Γ.ends k false) (Γ.axis k false) := by
  simp only [weight, torusWeight, ← (Γ.adjacent k).1, ← (Γ.adjacent k).2, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val]
  ring

variable {u} in
/-- The weights of the torus on the tangent lines at the ends of the spheres. -/
theorem endWeight_speed (s : E × Bool) : CurveGraph.endWeight (Γ.speed u) s =
    Γ.weight u (Γ.ends s.1 s.2) (Γ.axis s.1 s.2) / Γ.degree s.1 := by
  obtain ⟨k, _ | _⟩ := s
  · rfl
  · rw [Γ.weight_axis_true, neg_div]
    rfl

/-- The degrees of the line bundles into which the tangent bundle of the threefold splits on the
sphere of an edge. -/
def lineDegree (k : E) (i : Fin 3) : ℤ :=
  ![2, (Γ.side k).normalDegree.1, (Γ.side k).normalDegree.2] (i - Γ.axis k false) * Γ.degree k

variable [DecidableEq V] [Fintype V] [Fintype E]

/-- The **Euler class of the virtual normal bundle** of the fixed maps with one graph, by the
normalisation sequence of their domains. -/
def normalClass : evenRing (∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) :=
  ((Γ.vertexSections (Γ.weight u)).sum ((Γ.edgeSections (Γ.weight u) (Γ.speed u) Γ.lineDegree).sum
      (Γ.defBundle (Γ.speed u)))).moving.eulerClass Γ.two_lt_numPoints *
    Ring.inverse (((Γ.endValues (Γ.weight u)).sum ((Γ.vertexObstructions (Γ.weight u)).sum
      ((Γ.edgeObstructions (Γ.weight u) (Γ.speed u) Γ.lineDegree).sum
        (Γ.autBundle (Γ.speed u))))).moving.eulerClass Γ.two_lt_numPoints)

theorem isUnit_normalClass : IsUnit (Γ.normalClass u) :=
  (FixedMaps.TorusBundle.isUnit_eulerClass_moving _ _).mul
    (FixedMaps.TorusBundle.isUnit_eulerClass_moving _ _).ringInverse

end GromovWitten.ToricTriangulation.MapGraph
