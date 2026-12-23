import Canon.Published2.TwistedBimodule

/-!
# Lemmas on twisted bimodules

Twisting by the identity changes nothing, and twisting by a composite is twisting twice.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- A bimodule twisted by the identity is the same bimodule. -/
theorem twistedBimodule_id (N : Bimod A B) : twistedBimodule (𝟙 A) N = N := by
  simp [twistedBimodule]

/-- Twisting first by `σ` and then by `τ` is twisting by `a ↦ σ(τ(a))`. -/
theorem twistedBimodule_comp (τ σ : A ⟶ A) (N : Bimod A B) :
    twistedBimodule (τ ≫ σ) N = twistedBimodule τ (twistedBimodule σ N) := by
  simp [twistedBimodule]

end Published2
