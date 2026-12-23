/-
Linear maps whose entries are numbers of points.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Linear maps whose entries are numbers of points

* `Nat.card_eq_sum_of_existsUnique`: the number of points of a disjoint union.
* `Finsupp.linearCombination_eq_sum`, `Finsupp.linearCombination_comp_linearCombination`: sums and
  composites of linear maps whose entries are natural numbers.
-/

open Finsupp

/-- The number of points of a type that is the disjoint union of finitely many finite parts. -/
theorem Nat.card_eq_sum_of_existsUnique {Q C : Type*} {s : Finset C} {p : C → Q → Prop}
    (h : ∀ q, ∃! c, c ∈ s ∧ p c q) (hf : ∀ c ∈ s, Finite {q // p c q}) :
    Nat.card Q = ∑ c ∈ s, Nat.card {q // p c q} := by
  have : ∀ c : s, Finite {q // p c q} := fun c => hf c c.2
  rw [← Finset.sum_coe_sort, ← Nat.card_sigma]
  choose f hf hf' using h
  exact Nat.card_congr ⟨fun q => ⟨⟨f q, (hf q).1⟩, q, (hf q).2⟩, fun x => x.2.1, fun _ => rfl,
    fun ⟨⟨c, hc⟩, q, hq⟩ => by obtain rfl := hf' q c ⟨hc, hq⟩; rfl⟩

namespace Finsupp

variable {R X Y Z C : Type*} [CommSemiring R]

/-- Linear maps whose entries are sums of numbers. -/
theorem linearCombination_eq_sum [Finite Y] {s : Finset C} {n : X → Y → ℕ} {m : C → X → Y → ℕ}
    (h : ∀ x y, n x y = ∑ c ∈ s, m c x y) :
    linearCombination R (fun x => ∑ᶠ y, single y (n x y : R)) =
      ∑ c ∈ s, linearCombination R fun x => ∑ᶠ y, single y (m c x y : R) := by
  have := Fintype.ofFinite Y
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [finsum_eq_sum_of_fintype, h, LinearMap.comp_apply, LinearMap.sum_apply, lsingle_apply,
    linearCombination_single, one_smul, Nat.cast_sum, single_finsetSum]
  exact Finset.sum_comm

/-- Composites of linear maps whose entries are numbers. -/
theorem linearCombination_comp_linearCombination [Fintype Y] [Finite Z] {n : X → Y → ℕ}
    {m : Y → Z → ℕ} : linearCombination R (fun y => ∑ᶠ z, single z (m y z : R)) ∘ₗ
        linearCombination R (fun x => ∑ᶠ y, single y (n x y : R)) =
      linearCombination R fun x => ∑ᶠ z, single z ((∑ y, n x y * m y z : ℕ) : R) := by
  have := Fintype.ofFinite Z
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [finsum_eq_sum_of_fintype, LinearMap.comp_apply, lsingle_apply,
    linearCombination_single, one_smul, map_sum, Nat.cast_sum, single_finsetSum, Finset.smul_sum,
    smul_single, smul_eq_mul, Nat.cast_mul]
  exact Finset.sum_comm

end Finsupp
