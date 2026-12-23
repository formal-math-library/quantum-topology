/-
The winding diagrams are pairs of families of official triple diagrams of surgeries.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryAssembly
import Canon.Lemmas.Links2.Proofs.WindingTriple.WindingFrame

/-!
# Winding diagrams

The proof of the large surgery formula presents the surgered manifold by a diagram of the lower
circles of a frame and its winding family.  These are the first two families of the official triple
diagram of the surgery.

## Main results

* `Published2.Links.WindingTriple.windingDiagram_eq`: the winding diagram.
-/

open FloerAnalysis FloerAnalysis.Surgery

namespace Published2.Links.WindingTriple

/-- **The winding diagram** of a frame with the numbers `a` and `b` is the diagram of the surgered
manifold in the official triple diagram of the surgery with `a + b + 1` turns. -/
theorem windingDiagram_eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (F : WindingFrame S d) (a b : ℕ) :
    F.windingDiagram a b = (surgeryTriple F a b (t := -(1 / 4)) (by norm_num)
      (by norm_num)).toMultiDiagram.pair 0 1 (by decide) :=
  rfl

end Published2.Links.WindingTriple
