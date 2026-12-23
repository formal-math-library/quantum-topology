/-
The generators of a diagram of a simply connected manifold are joined.
-/
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.BP.Copies
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.DiagramJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan

/-!
# Joined generators in a simply connected manifold

The circles of a diagram of a simply connected manifold span the loops of the surface, so any two
generators are joined by a class with one multiplicity at all basepoints; off the circles it has
multiplicities at every set of further points, and it has a Maslov index.

## Main results

* `FloerAnalysis.BP.classesJoin_of_isDiagramOf`: the classes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

/-- In a simply connected manifold any two generators of a diagram are joined. -/
theorem classesJoin_of_isDiagramOf [SimplyConnectedSpace M] (h : D.IsDiagramOf o)
    {z : Finset D.Surface} (hz : ∀ p ∈ z, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ClassesJoin D z := fun x y => by
  obtain ⟨φ, f, c, hf, hc⟩ := D.exists_isDomain_of_span h.degree_eq_sum x y
  obtain ⟨-, μ, -, hμ⟩ := exists_hasClass φ
  exact ⟨φ, c, f, μ, fun i => (hf _ (D.w_notMem i) _).2 (hc i).symm,
    fun p hp => (hf p (hz p hp) _).2 rfl, hμ⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.BP
