import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.HigherCat.ObjectwiseExtension

/-!
# Weakly equivalent diagrams map to a third one

A zigzag of natural weak equivalences between diagrams of spaces can be replaced by two natural weak
equivalences to a third diagram.

## Main result

* `CobordismProgram.AreWeaklyEquivalent.exists_cospan`
-/

universe u

open CategoryTheory HigherCat

namespace CobordismProgram

variable {D : Type*} [Category* D] {F G : D ⥤ SSet.{u}}

/-- Weakly equivalent diagrams have natural weak equivalences to a third diagram. -/
theorem AreWeaklyEquivalent.exists_cospan (h : AreWeaklyEquivalent F G) :
    ∃ (M : D ⥤ SSet.{u}) (a : F ⟶ M) (b : G ⟶ M),
      (∀ d, IsWeakEquivalence (a.app d)) ∧ ∀ d, IsWeakEquivalence (b.app d) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact ⟨G, τ, 𝟙 G, hτ, fun _ => isWeakEquivalence_id _⟩
  | refl F => exact ⟨F, 𝟙 F, 𝟙 F, fun _ => isWeakEquivalence_id _, fun _ => isWeakEquivalence_id _⟩
  | symm F G _ ih =>
    obtain ⟨M, a, b, ha, hb⟩ := ih
    exact ⟨M, b, a, hb, ha⟩
  | trans F G H _ _ ih ih' =>
    obtain ⟨M, a, b, ha, hb⟩ := ih
    obtain ⟨N, c, d, hc, hd⟩ := ih'
    obtain ⟨P, -, r, -, -, s, -, -, -, hr, -, hs, -⟩ :=
      exists_extension_of_objectwise b c (𝟙 M) hb hc
    exact ⟨P, a ≫ r, d ≫ s, fun x => (ha x).comp (hr x), fun x => (hd x).comp (hs x)⟩

end CobordismProgram
