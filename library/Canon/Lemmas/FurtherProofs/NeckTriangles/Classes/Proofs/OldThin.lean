/-
The classes of triangles and discs of the models with thin circles.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDiagram

/-!
# The classes of the models with thin circles

The classes of triangles and of discs of the torus with the three circles of a thin triple are
known, so those of the models are: a bound below of the multiplicities at the marked points is one
above, but for one.

## Main results

* `FurtherProofs.NeckTriangles.hasOldTriangles_thinCircles`: the triangles.
* `FurtherProofs.NeckTriangles.hasOldDiscs_thinCircles`: the discs.
-/

namespace FurtherProofs.NeckTriangles

variable {h R : ℝ} {q : Fin 3 → ℂ}

/-- **The classes of triangles** of the models with the circles of a thin triple. -/
theorem hasOldTriangles_thinCircles (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    (thinCircles h0 h1 hq).HasOldTriangles fun K => K + 1 :=
  MarkedCircles.hasOldTriangles fun hx _ _ ψ _ hf _ hμ => thinDiagram_triangle h0 h1 hq hx ψ hf hμ

/-- **The classes of discs** of the models with the circles of a thin triple. -/
theorem hasOldDiscs_thinCircles (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    (thinCircles h0 h1 hq).HasOldDiscs fun K => K + 1 :=
  MarkedCircles.hasOldDiscs fun hij _ _ _ _ hx hy φ _ hf _ hμ =>
    thinDiagram_disc h0 h1 hq hij hx hy φ hf hμ

end FurtherProofs.NeckTriangles
