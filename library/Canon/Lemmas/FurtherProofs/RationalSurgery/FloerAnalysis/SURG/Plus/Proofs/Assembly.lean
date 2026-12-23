/-
The surgery exact triangle of the total groups from the models of the triangle of `+`.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.TriangleData

/-!
# The triangle of `+` of surgeries from models

For small widths the quadruples of a frame of the surgery triangle are models and their tops are
cycles with product zero in every multiplicity.  With the weighted inputs for generic paths and
families and invariance along moves, the total plus groups of a manifold and of its two
surgeries form an exact triangle.

## Main definitions

* `FloerAnalysis.Surgery.Plus.HasPlusTops F`: the tops of the quadruples of small width.
* `FloerAnalysis.Surgery.Plus.HasPlusTriangleFacts`: the weighted inputs for all quadruples.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff Topology Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M}

namespace Plus

/-- The weighted inputs hold for generic paths and families of every admissible quadruple with
one basepoint. -/
def HasPlusTriangleFacts : Prop :=
  ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M), M.k = 1 → M.IsAdmissible →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun L _ => PlusFacts M J L

end Plus

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
