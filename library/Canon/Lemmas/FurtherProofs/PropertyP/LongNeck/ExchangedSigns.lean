/-
Signs of families which are products of signs of their members.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Units

/-!
# Signs which are products

If signs obey an exchange law, then they are products.

## Main results

* `FurtherProofs.PropertyP.exists_eq_mul_of_exchange`: signs of pairs.
* `FurtherProofs.PropertyP.exists_eq_mul_prod`: signs of families.
-/

open Function

namespace FurtherProofs.PropertyP

/-- **Signs with an exchange law** are products. -/
theorem exists_eq_mul_of_exchange {A C : Type*} {s : A → C → ℤ}
    (hs : ∀ a c, s a c = 1 ∨ s a c = -1) (h : ∀ a a' c c', s a c * s a' c' = s a c' * s a' c) :
    ∃ (g : A → ℤˣ) (f : C → ℤˣ), (∀ a a', (∀ c, s a c = s a' c) → g a = g a') ∧
      ∀ a c, s a c = (g a * f c : ℤˣ) := by
  choose S hS using fun a c => Int.isUnit_iff.2 (hs a c)
  obtain rfl : (fun a c => (S a c : ℤ)) = s := funext₂ hS
  replace h : ∀ a a' c c', S a c * S a' c' = S a c' * S a' c := fun a a' c c' =>
    Units.ext (by simpa using h a a' c c')
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c₀⟩⟩
  · exact ⟨1, 1, fun _ _ _ => rfl, fun _ c => hC.elim c⟩
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨1, 1, fun a => hA.elim a, fun a => hA.elim a⟩
  refine ⟨fun a => S a c₀, fun c => S a₀ c * S a₀ c₀, fun a a' h => Units.ext (h c₀), fun a c => ?_⟩
  rw [← mul_assoc, ← h, mul_assoc, Int.units_mul_self, mul_one]

/-- **The sign of a family** is a product of signs of its members, if this is true for each member
while the others do not change. -/
theorem exists_eq_mul_prod {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {Y : R → Type*}
    {s : (∀ r, Y r) → ℤ} {g : ∀ r, Y r → ℤˣ}
    (h : ∀ r x, ∃ ε : ℤˣ, ∀ y, s (update x r y) = (g r y * ε : ℤˣ)) :
    ∃ κ : ℤˣ, ∀ x, s x = (κ * ∏ r, g r (x r) : ℤˣ) := by
  rcases isEmpty_or_nonempty (∀ r, Y r) with h0 | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => h0.elim x⟩
  choose ε hε using h
  have h1 (r : R) (x : ∀ r, Y r) : s x = (g r (x r) * ε r x : ℤˣ) := by
    rw [← hε, update_eq_self]
  obtain ⟨S, hS⟩ : ∃ S : (∀ r, Y r) → ℤˣ, ∀ x, s x = S x := ⟨_, h1 (Classical.arbitrary R)⟩
  replace h1 (r : R) (x : ∀ r, Y r) (y : Y r) : S (update x r y) * g r y = S x * g r (x r) := by
    rw [Units.ext ((hS _).symm.trans (hε r x y)), Units.ext ((hS _).symm.trans (h1 r x)),
      mul_right_comm (g r y), mul_right_comm (g r (x r)), Int.units_mul_self, Int.units_mul_self]
  have h2 (x : ∀ r, Y r) (T : Finset R) : S (T.piecewise x x₀) * ∏ r, g r (T.piecewise x x₀ r) =
      S x₀ * ∏ r, g r (x₀ r) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert r T hr ih =>
      rw [← ih, Finset.piecewise_insert]
      simp only [apply_update g]
      rw [Finset.prod_update_of_mem (Finset.mem_univ r), ← mul_assoc, h1, mul_assoc,
        Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ r)]
  refine ⟨S x₀ * ∏ r, g r (x₀ r), fun x => ?_⟩
  rw [hS, ← h2 x Finset.univ, Finset.piecewise_univ, mul_assoc, Int.units_mul_self, mul_one]

end FurtherProofs.PropertyP
