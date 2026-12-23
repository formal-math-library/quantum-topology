import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Continuation of the groups of the levels

Let two paths regular for the hat complex of one set of data of an admissible diagram with further
points be joined by a generic family.
The signed count of the solutions of index zero that meet neither kind of
points keeps the levels, commutes with the signed counts of the discs, and is a unit on the
diagonal with no cycle among its other entries.  So it is bijective, and for every system of
orientations the groups of the levels of the two paths agree (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Theorem 4.1 and p.52).

## Main results
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

variable {D : PointedDiagram}

/-- Scaling a path of the data by a constant keeps it one. -/
theorem isPath_scaledPath (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    A.IsPath (Scaling.scaledPath (fun _ _ => c) J) := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  exact Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ contMDiffOn_const fun _ _ _ => hc

end FurtherProofs.DInvariant.FarFloer.Signs

end
