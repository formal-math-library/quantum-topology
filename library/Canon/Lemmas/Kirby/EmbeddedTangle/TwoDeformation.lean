/-
The 2-deformations of diagrams and the 2-equivalence of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Comparison

/-!
# The 2-deformations of diagrams are the 2-equivalences of Kirby tangles

## Main results

* `Kirby.KirbyDiagram.twoDeformation_iff_twoEquivalent`
-/

open StatementNotions

namespace Kirby.KirbyDiagram

/-- **The 2-deformations of diagrams are the 2-equivalences of the Kirby tangles that they draw**:
two diagrams are related exactly when the embedded Kirby tangles of which they are pictures are. -/
theorem twoDeformation_iff_twoEquivalent {k l : ℕ} {D D' : KirbyDiagram k l}
    {K K' : EmbeddedTangle k l} (h : Draws D K.toKirbyTangle) (h' : Draws D' K'.toKirbyTangle) :
    TwoDeformation D D' ↔ K.TwoEquivalent K' := by
  obtain ⟨hom, h₁, h₂, -⟩ := EmbeddedTangle.exists_hom_eq_iff_twoEquivalent
  rw [← h₁, (h₂ D).2 K h, (h₂ D').2 K' h']
  exact ⟨fun e => Quotient.sound e, Quotient.exact⟩

end Kirby.KirbyDiagram
