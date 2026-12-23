/-
The tangent lines at the marked points of curves that are put together along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DomainBundles

/-!
# The tangent lines at a marked point

Curves with nodes are put together along a graph from the stable curves at its vertices and from
spheres, which a torus turns.  Their tangent lines at a marked point form a torus bundle over the
product of the moduli spaces of the curves at the vertices.

## Main definitions

* `GromovWitten.CurveGraph.atVertex`: the classes of the curve at one vertex.
* `GromovWitten.CurveGraph.markBundle`: the tangent lines at a marked point.

## Main results

* `GromovWitten.CurveGraph.eulerClass_markBundle_of_isPoint`,
  `GromovWitten.CurveGraph.eulerClass_markBundle_of_not_isPoint`: their Euler class.
-/

open FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (TorusBundle)
open StableNodalCurve (Moduli)

variable {V E : Type} {n : ℕ} (Γ : CurveGraph V E n) [DecidableEq V]

/-- The pullback of classes from the moduli space of the curve at a vertex. -/
abbrev atVertex (v : V) : evenRing (Moduli (Γ.genus v) (Γ.numPoints v)) →ₐ[ℂ]
    evenRing (∀ v, Moduli (Γ.genus v) (Γ.numPoints v)) :=
  evenPullback ⟨fun x => x v, continuous_apply v⟩

variable [Fintype E] (c : E → ℂ) (y : Fin n)

/-- The bundle of the **tangent lines at a marked point** of the curves that are put together along
the graph.  If the point does not lie on the curve of a vertex, it is an end of a sphere. -/
def markBundle : TorusBundle Γ.genus Γ.numPoints :=
  if hy : Γ.IsPoint (Γ.mark y) then .line (Γ.mark y) (∑ s ∈ Γ.edgeEnds (Γ.mark y), endWeight c s)
  else .single (Γ.mark y) (tangentBundle ⟨Γ.place (.inr y), Γ.place_lt hy⟩) 0

variable {Γ c y}

theorem eulerClass_markBundle_of_isPoint (hy : Γ.IsPoint (Γ.mark y)) :
    (Γ.markBundle c y).eulerClass Γ.two_lt_numPoints =
      algebraMap ℂ _ (∑ s ∈ Γ.edgeEnds (Γ.mark y), endWeight c s) := by
  rw [markBundle, dif_pos hy, TorusBundle.eulerClass_line]

theorem eulerClass_markBundle_of_not_isPoint (hy : ¬ Γ.IsPoint (Γ.mark y)) :
    (Γ.markBundle c y).eulerClass Γ.two_lt_numPoints =
      -Γ.atVertex (Γ.mark y) (cotangentClass ⟨Γ.place (.inr y), Γ.place_lt hy⟩) := by
  rw [markBundle, dif_neg hy, TorusBundle.eulerClass_single, eulerAt_tangentBundle, map_zero,
    zero_sub, map_neg]

end GromovWitten.CurveGraph
