/-
Every Kirby diagram presents an oriented handlebody.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Rounded
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.StandardPosition

/-!
# The handlebody of a Kirby diagram

Every Kirby diagram is isotopic to one in standard position, and a diagram in standard position
presents the handlebody with rounded corners.

## Main results

* `HandleCalculus.KirbyDiagram.exists_handlebody_boundary`: a handlebody with nonempty boundary.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.KirbyDiagram

/-- A Kirby diagram presents an oriented 4-manifold with nonempty boundary. -/
theorem exists_handlebody_boundary (D : KirbyDiagram) :
    ∃ W : Manifold.OrientedManifold.{0} (𝓡∂ 4), D.Presents W.carrier W.orientation ∧
      ((𝓡∂ 4).boundary W.carrier).Nonempty := by
  obtain ⟨D', T, c, ε, m, f, hiso, hS, hf, hd, hlk⟩ := D.exists_isIsotopic_standardPosition
  obtain ⟨W, hW, hne⟩ := Handlebody.exists_isDottedPresentation_boundary T c ε f hS hf
    (fun i hi => ⟨D'.framing_dotted i hi, hd i hi⟩) hlk
  exact ⟨W, ⟨D', hiso, hW⟩, hne⟩

end HandleCalculus.KirbyDiagram

end
