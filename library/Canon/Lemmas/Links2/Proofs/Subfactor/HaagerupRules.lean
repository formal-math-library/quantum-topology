/-
The fusion rules of the Haagerup subfactor, with and without the simple objects.
-/
import Canon.Lemmas.Semisimple.HaagerupFusionIso
import Canon.Published2.Haagerup.FusionCategory

/-!
# The fusion rules of the Haagerup subfactor

The library's rules for objects `G`, `S` and `Y` are four isomorphisms. A category with the fusion
rules of the Haagerup subfactor has three of them, for `S` and `Y`, and its simple objects are the
six products of `S` and `Y`; the fourth says what the object `G` is.

## Main results

* `Published2.Links.HaagerupRules.rules_and_iff`: the four isomorphisms and the condition on the
  simple objects are the isomorphism of `G` with `1 ⊕ Y` and the fusion rules.
-/

open CategoryTheory Limits MonoidalCategory

universe v u

namespace Published2.Links.HaagerupRules

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [HasBinaryBiproducts C]

/-- Three objects `G`, `S` and `Y` satisfy the library's rules, and the six products of `S` and `Y`
are the simple objects without repetition, exactly when `G` is isomorphic to `1 ⊕ Y` and the objects
`S` and `Y` obey the fusion rules of the Haagerup subfactor. -/
theorem rules_and_iff (G S Y : C) :
    (HaagerupCount.Rules G S Y ∧ (∀ A ∈ Haagerup.simples S Y, Simple A) ∧
      (Haagerup.simples S Y).Pairwise (fun A B => IsEmpty (A ≅ B)) ∧
      ∀ A : C, Simple A → ∃ B ∈ Haagerup.simples S Y, Nonempty (A ≅ B)) ↔
    Nonempty (G ≅ 𝟙_ C ⊞ Y) ∧ Haagerup.HasFusionRules S Y := by
  constructor
  · rintro ⟨⟨hG, h₁, h₂, ⟨e⟩⟩, hs, hp, hc⟩
    exact ⟨hG, hs, hp, hc, h₁, h₂, ⟨e ≪≫ biprod.associator _ _ _⟩⟩
  · rintro ⟨hG, hs, hp, hc, h₁, h₂, ⟨e⟩⟩
    exact ⟨⟨hG, h₁, h₂, ⟨e ≪≫ (biprod.associator _ _ _).symm⟩⟩, hs, hp, hc⟩

end Published2.Links.HaagerupRules
