/-
Iterated braided commutators: images under homomorphisms, and when they vanish.
-/
import Canon.Published3.QuantumGroup.IteratedQCommutator
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Iterated braided commutators

The element `(ad_c x)^n (y)` of an algebra is a linear combination of the products
`x ^ (n - l) * y * x ^ l`, and homomorphisms of algebras respect it.

## Main results

* `Published3.QuantumGroup.map_iteratedQCommutator`: the image under a homomorphism.
* `Published3.QuantumGroup.iteratedQCommutator_eq_zero`: it vanishes if these products do.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Homomorphisms of algebras respect the iterated braided commutators. -/
theorem map_iteratedQCommutator (f : A →ₐ[k] B) (p r : k) (x y : A) (n : ℕ) :
    f (iteratedQCommutator p r x y n) = iteratedQCommutator p r (f x) (f y) n := by
  unfold iteratedQCommutator
  induction n with
  | zero => rfl
  | succ n ih => rw [qString_succ, qString_succ, map_sub, map_smul, map_mul, map_mul, ih]

/-- The `n`-th iterated braided commutator is a combination of the products
`x ^ (n - l) * y * x ^ l`. -/
theorem iteratedQCommutator_mem_span (p r : k) (x y : A) (n : ℕ) :
    iteratedQCommutator p r x y n ∈
      Submodule.span k {z | ∃ a b, a + b = n ∧ z = x ^ a * y * x ^ b} := by
  induction n with
  | zero => exact Submodule.subset_span ⟨0, 0, rfl, by simp [iteratedQCommutator]⟩
  | succ n ih =>
    change x * iteratedQCommutator p r x y n - (r * p ^ n) • (iteratedQCommutator p r x y n * x) ∈ _
    generalize iteratedQCommutator p r x y n = w at ih
    have h1 : x * w ∈ Submodule.span k {z | ∃ a b, a + b = n + 1 ∧ z = x ^ a * y * x ^ b} := by
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.mulLeft k x) ih)
      rintro _ ⟨_, ⟨a, b, rfl, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a + 1, b, by ring, by simp [pow_succ', mul_assoc]⟩
    have h2 : w * x ∈ Submodule.span k {z | ∃ a b, a + b = n + 1 ∧ z = x ^ a * y * x ^ b} := by
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.mulRight k x) ih)
      rintro _ ⟨_, ⟨a, b, rfl, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a, b + 1, by ring, by simp [pow_succ, mul_assoc]⟩
    exact sub_mem h1 (Submodule.smul_mem _ _ h2)

/-- The `n`-th iterated braided commutator vanishes if the products `x ^ a * y * x ^ b` with
`a + b = n` do. -/
theorem iteratedQCommutator_eq_zero {p r : k} {x y : A} {n : ℕ}
    (h : ∀ a b, a + b = n → x ^ a * y * x ^ b = 0) : iteratedQCommutator p r x y n = 0 := by
  have h1 := iteratedQCommutator_mem_span p r x y n
  have h2 : {z | ∃ a b, a + b = n ∧ z = x ^ a * y * x ^ b} ⊆ {0} := by
    rintro _ ⟨a, b, hab, rfl⟩
    exact h a b hab
  simpa using Submodule.span_mono h2 h1

end Published3.QuantumGroup
