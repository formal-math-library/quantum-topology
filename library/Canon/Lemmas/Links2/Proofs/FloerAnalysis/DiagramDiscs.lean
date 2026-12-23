import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting

/-!
# Discs of a pointed diagram and moduli spaces

The proof of transversality speaks of the holomorphic discs between two generators of a pointed
diagram, for a path of its analytic data: `FloerAnalysis.TR.IsDisc`.  They are the elements of the
moduli spaces `HeegaardFloer.moduliSpace` of the two tori in the symmetric product, for all classes
of discs between the two generators and all paths of the data.
-/

open scoped Manifold
open _root_.FloerAnalysis _root_.FloerAnalysis.TR HeegaardFloer

namespace Published2.Links.FloerAnalysis

/-- A disc of the diagram is an element of the moduli space of a class of discs. -/
theorem isDisc_iff_exists_mem_moduliSpace {D : PointedDiagram} (A : AnalyticData D) (J : A.PathsOf)
    (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :
    IsDisc A J x y u ↔ ∃ φ, u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (lowerTorus D) (upperTorus D)
      x.1 y.1 φ :=
  ⟨fun h => ⟨_, J.2.1, h.1, rfl, h.2⟩, fun ⟨_, _, h, _, h'⟩ => ⟨h, h'⟩⟩

end Published2.Links.FloerAnalysis
