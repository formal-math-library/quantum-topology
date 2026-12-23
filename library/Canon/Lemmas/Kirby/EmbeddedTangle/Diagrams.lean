/-
Every Kirby tangle in the cube has a diagram.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Induction
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows

/-!
# Diagrams of Kirby tangles in the cube

## Main results

* `Kirby.CubeTangle.exists_diagram`: every Kirby tangle in the cube is in the class of a diagram.
-/

open CategoryTheory Set FurtherNotions.KirbyHandles

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ}

/-- **Every Kirby tangle in the cube is in the class of a diagram.** -/
theorem exists_diagram (K : CubeTangle X Y) : ∃ D : KirbyDiagram X.card Y.card, HasClass D K := by
  have key : ∀ {X Y : Finset ℝ} {K : CubeTangle X Y} {a b : ℕ} {f : KirbyDiagram a b},
      HasClass f K → ∃ D : KirbyDiagram X.card Y.card, HasClass D K := fun {X Y K a b f} h => by
    obtain ⟨rfl, rfl⟩ := h.card_eq
    exact ⟨f, h⟩
  refine CubeTangle.induction (P := fun {X Y} (K : CubeTangle X Y) =>
    ∃ D : KirbyDiagram X.card Y.card, HasClass D K) (fun {X Y K K'} h => ?_) (fun {X Y K} h => ?_)
    (fun {X K x r z} h _ => key (hasClass_of_isRow h rfl rfl rfl))
    (fun {X Y Z K₁ K₂ K} ⟨D₁, h₁⟩ ⟨D₂, h₂⟩ h => ⟨_, h₁.stack h₂ h⟩) K
  · have e : K.TwoEquivalent K' := .rel _ _ (Or.inl h)
    exact exists_congr fun D => ⟨fun h => h.of_twoEquivalent e, fun h => h.of_twoEquivalent e.symm⟩
  · obtain ⟨T, hT⟩ := Undotted.exists_draws K.toKirbyTangle.toFramedTangleB
    obtain ⟨w, rfl⟩ := Quotient.exists_rep T
    exact key (hasClass_of_isPlain (w := w) ⟨h, hT⟩)

end Kirby.CubeTangle
