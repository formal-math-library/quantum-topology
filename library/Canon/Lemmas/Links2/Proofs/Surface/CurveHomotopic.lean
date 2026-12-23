import Canon.Published2.CurveHomotopy
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.CurveHomotopic

/-!
# Homotopic simple closed curves

The proof of the classification of surface homeomorphisms says that two subsets of a space are
homotopic simple closed curves when they have homotopic parametrisations that are embeddings of the
circle.  This is the official notion.

## Main results

* `Published2.Links.Surface.curveHomotopic_iff`: the two notions agree.
-/

namespace Published2.Links.Surface

/-- **Homotopic simple closed curves.**  Two subsets of a space are homotopic curves in the sense of
the proofs exactly when they are officially. -/
theorem curveHomotopic_iff {X : Type*} [TopologicalSpace X] {C D : Set X} :
    _root_.Surface.CurveHomotopic C D ↔ CurveHomotopy.IsHomotopic C D :=
  exists₂_congr fun _ _ => by tauto

end Published2.Links.Surface
