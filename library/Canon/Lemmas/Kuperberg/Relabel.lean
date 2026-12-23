/-
Kuperberg's rule does not depend on the names of the crossings.
-/
import Canon.Kuperberg.Invariant

/-!
# Relabelling the crossings

The contraction of a decorated code and the value of a code do not change when the crossings
are renamed through a bijection.

## Main results

* `Kuperberg.contraction_map_equiv`, `Kuperberg.codeValue_map_equiv`: the contraction and the
  value of a code after a relabelling of the crossings.
-/

open WithConv

namespace Kuperberg

open IsValue (codeValue)

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X Y : Type*}

/-- The weight of circles whose crossings are renamed through a map `e`. -/
theorem circleWeight_map {A D : Type*} [Monoid A] (φ : D → A → k) (circles : List (D × List X))
    (e : X → Y) (m : Y → A) :
    circleWeight φ (circles.map fun c => (c.1, c.2.map e)) m =
      circleWeight φ circles (m ∘ e) := by
  simp [circleWeight, List.map_map, Function.comp_def]

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The contraction of a decorated code does not change when the crossings are renamed through
a bijection. -/
theorem contraction_map_equiv (b : Module.Basis ι k H) (e : X ≃ Y) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : Y → H →ₗ[k] H) :
    contraction b (lower.map fun c => (c.1, c.2.map e)) (upper.map fun c => (c.1, c.2.map e)) f =
      contraction b lower upper (f ∘ e) := by
  unfold contraction
  rw [← (e.arrowCongr (Equiv.refl ι)).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [circleWeight_map, circleWeight_map]
  congr 2 <;> funext x <;> simp [Equiv.arrowCongr]

/-- The value of a code does not change when the crossings are renamed through a bijection. -/
theorem codeValue_map_equiv (b : Module.Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) (e : X ≃ Y)
    (lower upper : List (List X)) (ε : Y → ℤˣ) :
    codeValue b Λ μ (lower.map (List.map e)) (upper.map (List.map e)) ε =
      codeValue b Λ μ lower upper (ε ∘ e) := by
  unfold codeValue
  have h := contraction_map_equiv b e (lower.map fun c => (Λ, c)) (upper.map fun c => (μ, c))
    fun x => if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k
  simp only [List.map_map, Function.comp_def] at h ⊢
  exact h

end Kuperberg
