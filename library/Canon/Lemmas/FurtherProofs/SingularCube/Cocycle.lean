/-
Signs of chains of three elements of a partial order.
-/
import Mathlib.Data.Int.Order.Units
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.OrderDual
import Mathlib.Tactic.Ring

/-!
# Signs on a partial order with a greatest element

To each chain `u < w < v` of a partial order let a sign be given, and let the signs of the four
parts of a chain of four elements have the product one.  If the order has a greatest element, then
the signs are products of signs of the pairs.

## Main results

* `FurtherProofs.SingularCube.exists_eq_mul_mul`
* `FurtherProofs.SingularCube.exists_forall_mul_eq`: signs for part of the elements.
-/

namespace FurtherProofs.SingularCube

/-- **Signs of chains are products of signs of pairs.** -/
theorem exists_eq_mul_mul {V : Type*} [PartialOrder V] [OrderTop V] (b : V → V → V → ℤˣ)
    (h : ∀ ⦃v w w' u⦄, u < w' → w' < w → w < v → b v w u * b w w' u = b v w' u * b v w w') :
    ∃ s : V → V → ℤˣ, ∀ ⦃v w u⦄, u < w → w < v → b v w u = s v w * s w u * s v u := by
  classical
  refine ⟨fun v u => if v = ⊤ then 1 else b ⊤ v u, fun v w u hwu hvw => ?_⟩
  have hw : w ≠ ⊤ := (hvw.trans_le le_top).ne
  by_cases hv : v = ⊤
  · simp [hv, hw]
  · have h1 := h hwu hvw (lt_top_iff_ne_top.2 hv)
    have h2 (x : ℤˣ) : x * x = 1 := Int.units_mul_self x
    simp only [hv, hw, if_false]
    calc b v w u = b ⊤ v u * b ⊤ v u * b v w u := by rw [h2, one_mul]
      _ = b ⊤ v u * (b ⊤ v u * b v w u) := mul_assoc _ _ _
      _ = b ⊤ v w * b ⊤ w u * b ⊤ v u := by
        rw [h1]
        simp only [mul_comm, mul_left_comm]

/-- **Signs for part of the elements.**  The signs of the chains in a part with the least element
are those of all elements for signs which are coherent everywhere. -/
theorem exists_forall_mul_eq {V : Type*} [PartialOrder V] [OrderBot V] {V₀ : Set V} (h₀ : ⊥ ∈ V₀)
    (b : V → V → V → ℤˣ) (h : ∀ ⦃v w w' u⦄, v ∈ V₀ → w ∈ V₀ → w' ∈ V₀ → u ∈ V₀ → u < w' → w' < w →
      w < v → b v w u * b w w' u = b v w' u * b v w w') :
    ∃ c : V → V → V → ℤˣ, (∀ v w w' u, c v w u * c w w' u = c v w' u * c v w w') ∧
      ∀ ⦃v w u⦄, v ∈ V₀ → w ∈ V₀ → u ∈ V₀ → u < w → w < v → c v w u = b v w u := by
  classical
  let _ : OrderBot V₀ := { bot := ⟨⊥, h₀⟩, bot_le := fun v => bot_le (a := v.1) }
  obtain ⟨s, hs⟩ := exists_eq_mul_mul (V := V₀ᵒᵈ) (fun u w v => b v.ofDual.1 w.ofDual.1 u.ofDual.1)
    fun u w' w v h1 h2 h3 => by
      rw [mul_comm, mul_comm (b _ _ _)]
      exact (h v.ofDual.2 w.ofDual.2 w'.ofDual.2 u.ofDual.2 h3 h2 h1).symm
  let t (v u : V) : ℤˣ := if h : v ∈ V₀ ∧ u ∈ V₀ then s (.toDual ⟨u, h.2⟩) (.toDual ⟨v, h.1⟩) else 1
  refine ⟨fun v w u => t v w * t w u * t v u, fun v w w' u => ?_, fun v w u hv hw hu huw hwv => ?_⟩
  · have h1 (x : ℤˣ) : x * x = 1 := Int.units_mul_self x
    beta_reduce
    calc _ = t w u * t w u * (t v w * t v u * t w w' * t w' u) := by ac_rfl
      _ = t v w' * t v w' * (t v w * t v u * t w w' * t w' u) := by rw [h1, h1]
      _ = _ := by ac_rfl
  · simp only [t, hv, hw, hu, and_self, dite_true]
    refine Eq.trans ?_ (hs (v := .toDual (⟨u, hu⟩ : V₀)) (w := .toDual ⟨w, hw⟩)
      (u := .toDual ⟨v, hv⟩) hwv huw).symm
    ac_rfl

end FurtherProofs.SingularCube
