/-
Curves with nodes that are put together along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Basic
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly

/-!
# Curves put together along a graph

The domain of a stable map that a torus fixes is put together along a graph: from a stable curve for
every vertex that is not a mere point, and from a sphere for every edge.

## Main definitions

* `GromovWitten.CurveGraph.IsJoined`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint)
open StableMappingClass.Moduli (NodalCurve)

variable {V E : Type} [DecidableEq V] {n : ℕ}

/-- The curve `D` is **put together** along the graph `Γ` from the stable curves `C v` of the
vertices that are not points, by the maps `i v`, and from one sphere for every edge, by the maps
`j k`.

These are holomorphic and open, and the parts are disjoint and cover the normalisation.  A node is
one of a curve `C v`; or it joins an end of an edge to the marked point of `C v` that has its
number; or it joins the two ends of edges that meet at a point.  A marked point of `D` is the one of
`C v` that has its number, or the end of the edge that passes through its point. -/
structure IsJoined (Γ : CurveGraph V E n) (C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v))
    (D : NodalCurve n) (i : ∀ v, (C v).carrier → D.carrier) (j : E → OnePoint ℂ → D.carrier) :
    Prop where
  curve : ∀ v, ¬ Γ.IsPoint v → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ IsOpenEmbedding (i v)
  cover : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k) ∧ IsOpenEmbedding (j k)
  bijective : Bijective (Sum.elim (fun p : Σ v : {v // ¬ Γ.IsPoint v}, (C v).carrier => i p.1 p.2)
    fun p : E × OnePoint ℂ => j p.1 p.2)
  mem_nodePairs : ∀ z, z ∈ D.nodePairs ↔
    (∃ v, ¬ Γ.IsPoint v ∧ z ∈ Sym2.map (i v) '' (C v).nodePairs) ∨
    (∃ v, ∃ x : Fin (Γ.numPoints v), ∃ s, ¬ Γ.IsPoint v ∧
      (Γ.slots v)[(x : ℕ)]? = some (Sum.inl s) ∧
        z = s(i v ((C v).mark x), j s.1 (endPoint s.2))) ∨
    ∃ s t, s ≠ t ∧ Γ.slotVertex (.inl s) = Γ.slotVertex (.inl t) ∧
      Γ.IsPoint (Γ.slotVertex (.inl s)) ∧ z = s(j s.1 (endPoint s.2), j t.1 (endPoint t.2))
  mark_curve : ∀ v (x : Fin (Γ.numPoints v)) y, ¬ Γ.IsPoint v →
    (Γ.slots v)[(x : ℕ)]? = some (Sum.inr y) → D.mark y = i v ((C v).mark x)
  mark_cover : ∀ y s, Γ.slotVertex (.inr y) = Γ.slotVertex (.inl s) →
    Γ.IsPoint (Γ.slotVertex (.inl s)) → D.mark y = j s.1 (endPoint s.2)

end GromovWitten.CurveGraph
