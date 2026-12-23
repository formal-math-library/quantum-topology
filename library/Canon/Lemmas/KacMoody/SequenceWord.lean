/-
The 1-morphisms of signed sequences as composites of the generators.
-/
import Canon.KacMoody.DividedPower.Idempotent

/-!
# The 1-morphism of a signed sequence

The 1-morphism of a signed sequence with divided powers is the composite of the generating
1-morphisms `E_i` and `F_i` of its letters, each as often as its exponent says.

## Main results

* `KacMoody.U.eq_word_iff`: the 1-morphism of a sequence, letter by letter.
-/

universe u v w

open CategoryTheory QuantumGroup.Udot

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- **The 1-morphism of a signed sequence** is the composite of the generators of its letters: the
empty sequence gives the identity, a letter of exponent `0` contributes nothing, and one more in the
exponent of the first letter is one more `E_i` or `F_i`, which acts last. -/
theorem eq_word_iff (W : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + wtDiv α w = mu →
      (obj k α h Q c lam ⟶ obj k α h Q c mu)) :
    W = word k α h Q c ↔
      (∀ lam h₀, W [] lam lam h₀ = 𝟙 _) ∧
      (∀ ε i w lam mu h₀ h₁, W ((ε, i, 0) :: w) lam mu h₀ = W w lam mu h₁) ∧
      (∀ i a w lam mu nu h₀ h₁ h₂, W ((1, i, a + 1) :: w) lam nu h₀ =
        W ((1, i, a) :: w) lam mu h₁ ≫ E k α h Q c i mu nu h₂) ∧
      ∀ i a w lam mu nu h₀ h₁ h₂, W ((-1, i, a + 1) :: w) lam nu h₀ =
        W ((-1, i, a) :: w) lam mu h₁ ≫ F k α h Q c i mu nu h₂ := by
  constructor
  · rintro rfl
    refine ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    funext w
    induction w with
    | nil =>
      funext lam mu hw
      obtain rfl : lam = mu := by simpa [wtDiv] using hw
      exact h1 lam hw
    | cons s w ih =>
      obtain ⟨ε, i, a⟩ := s
      induction a with
      | zero =>
        funext lam mu hw
        exact (h2 ε i w lam mu hw (by simpa [wtDiv] using hw)).trans congr($ih lam mu _)
      | succ a ih' =>
        funext lam nu hw
        obtain rfl | rfl := Int.units_eq_one_or ε
        · refine (h3 i a w lam _ nu hw rfl (by rw [← hw]; simp [wtDiv, add_smul]; abel)).trans ?_
          rw [ih']
          rfl
        · refine (h4 i a w lam _ nu hw rfl (by rw [← hw]; simp [wtDiv, add_smul]; abel)).trans ?_
          rw [ih']
          rfl

end KacMoody.U
