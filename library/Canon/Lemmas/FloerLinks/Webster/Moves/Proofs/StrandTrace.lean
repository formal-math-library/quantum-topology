/-
Traces along the addition of a black strand.
-/
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand

/-!
# Traces along a last black strand

A bimodule map from `T^λ(ν + i)` to `T^λ(ν)` with dual bases makes the restriction along a last
black strand adjoint on both sides to the induction, and keeps the projectives.

## Main definitions

* `FloerLinks.Webster.IsStrandTrace`: such a map.
* `FloerLinks.Webster.HasStrandTraces`: every added strand has one.
-/

universe u v

noncomputable section

namespace FloerLinks.Webster

open Canon
open Canon.TensorProductAlgebra (addStrand)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (i : I)

/-- `ε` commutes with the two actions of `T^λ(ν)` and has dual bases: finitely many elements that
give back what has the strand at the bottom, and what has it at the top. -/
def IsStrandTrace
    (ε : TensorProductAlgebra P lam (ν + Finsupp.single i 1) →ₗ[k]
      TensorProductAlgebra P lam ν) : Prop :=
  (∀ a y, ε (addStrand ν P lam i a * y) = a * ε y ∧ ε (y * addStrand ν P lam i a) = ε y * a) ∧
    ∃ (m : ℕ) (b b' : Fin m → TensorProductAlgebra P lam (ν + Finsupp.single i 1)),
      (∀ y, y * addStrand ν P lam i 1 = y → ∑ s, b s * addStrand ν P lam i (ε (b' s * y)) = y) ∧
      ∀ y, addStrand ν P lam i 1 * y = y → ∑ s, addStrand ν P lam i (ε (y * b s)) * b' s = y

/-- Every strand added at the right has a trace. -/
def HasStrandTraces : Prop :=
  ∀ {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ) (i : I), ∃ ε, IsStrandTrace P lam ν i ε

end FloerLinks.Webster

end
