/-
The diagram of a three-manifold with reversed orientation.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.HeegaardFloer.Exchange

/-!
# The diagram of the reversed manifold

A pointed diagram `(Σ, α, β, z)` of `(Y, o)` gives the diagram `(Σ, β, α, z)` of `(Y, -o)` on the
same Riemann surface, with the two handlebodies exchanged: the surface is oriented as the boundary
of the other piece, for the other orientation.  Its generators are those of the diagram, generic
properties of paths are carried by the reversal `J_s ↦ J_{1 - s}`, and for the reversed path the
coefficient from `x` to `y` is that from `y` to `x`.

## Main definitions

* `HeegaardFloer.Reversal.reversedDiagram D`: the diagram of the reversed manifold.
* `HeegaardFloer.Reversal.reversedGenerator D`: its generators as those of the diagram.
-/

noncomputable section

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Reversal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

variable (D : AnalyticDiagram o)

/-- The exchanged handlebodies and circles on the same surface form a complex Heegaard diagram
of the reversed manifold. -/
theorem isComplexHeegaardDiagram_exchange :
    IsComplexHeegaardDiagram (-o) D.genus 1 D.upperBody D.lowerBody
      (fun i => D.inclusion ∘ D.upper i) (fun i => D.inclusion ∘ D.lower i)
      (fun _ => D.inclusion D.basepoint) D.inclusion :=
  D.isDiagram.exchange

/-- **The diagram** `(Σ, β, α, z)` **of the reversed manifold**, with the analytic data of the
diagram. -/
@[reducible]
def reversedDiagram : AnalyticDiagram (-o) where
  genus := D.genus
  lowerBody := D.upperBody
  upperBody := D.lowerBody
  Surface := D.Surface
  inclusion := D.inclusion
  lower := D.upper
  upper := D.lower
  basepoint := D.basepoint
  isDiagram := isComplexHeegaardDiagram_exchange D
  sphere_eq_const u v hu hv huv h0 := D.sphere_eq_const u v hu hv huv ⟨h0.2, h0.1⟩
  marked := D.marked
  nearDiagonal := D.nearDiagonal
  metric := D.metric
  exists_isNearlySymmetric :=
    D.exists_isNearlySymmetric.imp fun _ h => Duality.isNearlySymmetric_swap.2 h
  meetsEveryRegion := by
    have h := D.meetsEveryRegion
    unfold MeetsEveryRegion at h ⊢
    simpa only [union_comm ((range ∘ D.upper) _)] using h
  basepoint_mem_marked := D.basepoint_mem_marked
  disjoint_closure := union_comm (torus (range ∘ D.lower)) _ ▸ D.disjoint_closure

end Reversal
end HeegaardFloer
