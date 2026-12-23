/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredIso

/-!
# Tensor products of signed equalities

Objects of which each is equal to its partner have equal tensor products.  An isomorphism of the
tensor products that is built from equalities is the equality of the products.

## Main results

* `FurtherTheory.GraphHQFT.exists_tensorIso_signedIso_eq`: tensor products of signed equalities.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Tensor products of signed equalities are equalities. -/
theorem exists_tensorIso_signedIso_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {m n : ℕ} (h : m = n) {ε : Fin m → Bool} {ε' : Fin n → Bool}
    {A : Fin m → C} {B : Fin n → C} (f : ∀ i, A i ≅ B (i.cast h)) (hε : ∀ i, ε i = ε' (i.cast h))
    (hf : ∀ i, ∃ e, f i = eqToIso e) :
    ∃ e, tensorIso (𝟭 C) (X := fun i => signed (ε i) (A i)) (Y := fun i => signed (ε' i) (B i)) h
      (fun i => signedIso (𝟭 C) (f i) (hε i)) = eqToIso e := by
  subst h
  choose e hf using hf
  obtain rfl : A = B := funext e
  obtain rfl : ε = ε' := funext hε
  obtain rfl : f = fun i => Iso.refl (A i) := funext hf
  exact ⟨rfl, tensorIso_signedIso_refl _ _⟩

end FurtherTheory.GraphHQFT

end
