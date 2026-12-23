/-
The graphs of the stable maps that the torus of a toric threefold fixes.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Basic
import Canon.Lemmas.GromovWitten.CurveGraph.TurnRound
import Canon.Lemmas.GromovWitten.FixedMaps.PowerMap
import Canon.Lemmas.GromovWitten.ToricSpace.Lines
import Canon.Lemmas.GromovWitten.ToricSpace.Manifold

/-!
# Graphs of maps to a toric threefold

A stable map to the toric threefold of a triangulation that the torus fixes has a graph.  The curve
at a vertex is mapped to the fixed point of a triangle, and the sphere of an edge covers the
invariant curve of an interior side.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph`: the graphs.
* `GromovWitten.ToricTriangulation.MapGraph.coverMap`: the map on the sphere of an edge.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.mdifferentiable_line`: an invariant curve is
  holomorphic.
-/

open Set Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The invariant curve of a side is holomorphic. -/
theorem InteriorSide.mdifferentiable_line (e : X.InteriorSide) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) e.line := by
  have h (e : X.InteriorSide) (u : ℂ) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) e.line (u : OnePoint ℂ) := by
    have hu : (u : OnePoint ℂ) ∈ chartZero.source := by simp [chartZero_source]
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ)
        fun u : ℂ => (Pi.single (e.source.2 + 2) u : Fin 3 → ℂ) :=
      (ContinuousLinearMap.single ℂ (fun _ => ℂ) _).differentiable.mdifferentiable
    refine ((((mdifferentiable_chartMap e.source.1).comp h1) _).comp _
      (mdifferentiableAt_atlas chartZero_mem_atlas hu)).congr_of_eventuallyEq ?_
    filter_upwards [chartZero.open_source.mem_nhds hu] with z hz
    rw [chartZero_source] at hz
    obtain ⟨u, rfl⟩ := hz
    rw [Function.comp_apply, chartZero_coe]
    rfl
  intro z
  induction z using OnePoint.rec with
  | infty =>
    have h1 := (h e.swap 0).comp (∞ : OnePoint ℂ) (CurveGraph.mdifferentiable_turnRound true ∞)
    exact h1.congr_of_eventuallyEq (.of_forall fun z => (e.line_swap z).symm)
  | coe u => exact h e u

/-- The **graph of a map** to the toric threefold of a triangulation that the torus fixes: the
curves at the vertices have fixed points, and the spheres of the edges have degrees over invariant
curves, whose axis at both ends is recorded. -/
structure MapGraph (X : ToricTriangulation) (V E : Type) (n : ℕ) extends CurveGraph V E n where
  /-- The fixed point of a vertex. -/
  place : V → Fin X.numTriangles
  /-- The axis at an end of an edge. -/
  axis : E → Bool → Fin 3
  /-- The degree of an edge over its line. -/
  degree : E → ℕ
  degree_pos : ∀ k, 0 < degree k
  adjacent : ∀ k, X.Adjacent (place (ends k false), axis k false) (place (ends k true), axis k true)

namespace MapGraph

open FixedMaps (endPoint)

variable {V E : Type} {n : ℕ} (Γ : X.MapGraph V E n)

/-- The interior side of an edge, from its first end. -/
def side (k : E) : X.InteriorSide :=
  ⟨((Γ.place (Γ.ends k false), Γ.axis k false), (Γ.place (Γ.ends k true), Γ.axis k true)),
    Γ.adjacent k⟩

/-- The class of the maps of a graph. -/
def curveClass [Fintype E] : ℤ × ℤ →₀ ℤ :=
  ∑ k, Γ.degree k • ToricTriangulation.curveClass (Γ.side k)

/-- The map on the sphere of an edge: it covers the invariant curve of the side by `z ↦ z ^ d`. -/
def coverMap (k : E) (z : OnePoint ℂ) : X.ComplexPoints :=
  (Γ.side k).line (z.map (· ^ Γ.degree k))

variable {Γ}

/-- The ends of a sphere are mapped to the fixed points of their vertices. -/
@[simp]
theorem coverMap_endPoint (k : E) (s : Bool) :
    Γ.coverMap k (endPoint s) = X.fixedPoint (Γ.place (Γ.ends k s)) := by
  cases s
  · refine (congrArg (Γ.side k).line ?_).trans (Γ.side k).line_zero
    simp [endPoint, (Γ.degree_pos k).ne']
  · exact (Γ.side k).line_infty

theorem mdifferentiable_coverMap (k : E) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (Γ.coverMap k) :=
  (Γ.side k).mdifferentiable_line.comp (FixedMaps.mdifferentiable_map_pow (Γ.degree_pos k).ne')

end MapGraph

end GromovWitten.ToricTriangulation
