import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting lemmas for one-manifolds with boundary and their factorizations

Two facts on the cycles of a permutation and two facts on the tensor product of free
factorizations along a list, used to compute the circles of a one-manifold glued from two
families of arcs, and the factorization of a one-manifold with one component.

* `Equiv.Perm.card_quotient_sameCycle_congr`: conjugate permutations have equally many cycles.
* `Equiv.Perm.card_quotient_sameCycle_eq_one`: a permutation with one orbit has one cycle.
* `FreeFactorization.card_tensorList`: the rank of a tensor product along a list.
* `FreeFactorization.exists_equiv_tensorList_singleton`: the tensor product along a list with
  one entry.
-/

universe u

namespace Equiv.Perm

/-- Two permutations that correspond under a bijection of their sets have the same number of
cycles, fixed points included. -/
theorem card_quotient_sameCycle_congr {α β : Type} (e : α ≃ β) (σ : Equiv.Perm α)
    (τ : Equiv.Perm β) (h : ∀ x, τ (e x) = e (σ x)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) := by
  have key : ∀ (i : ℤ) (x : α), (τ ^ i) (e x) = e ((σ ^ i) x) := by
    intro i x
    induction i using Int.induction_on generalizing x with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
    | pred i ih =>
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h' : τ⁻¹ (e x) = e (σ⁻¹ x) := by
        rw [Equiv.Perm.inv_eq_iff_eq, h]
        simp
      rw [h', ih]
  refine Nat.card_congr (Quotient.congr e fun a b => ?_)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [key, hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, e.injective (by rw [← key, hi])⟩

/-- A permutation all of whose points lie on the cycle of one point has exactly one cycle. -/
theorem card_quotient_sameCycle_eq_one {α : Type} (σ : Equiv.Perm α) (x₀ : α)
    (h : ∀ x, σ.SameCycle x₀ x) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q q' => ?_⟩, ⟨Quotient.mk _ x₀⟩⟩
  induction q using Quotient.inductionOn with
  | h x =>
    induction q' using Quotient.inductionOn with
    | h y => exact Quotient.sound ((h x).symm.trans (h y))

end Equiv.Perm

namespace FreeFactorization

variable {R : Type u} [CommRing R] {ι : Type}

/-- The rank of the tensor product of free factorizations along a list is the product of the
ranks of the factors. -/
theorem card_tensorList (w : ι → R) (M : ∀ i, FreeFactorization R (w i)) (l : List ι) :
    Fintype.card (FreeFactorization.tensorList w M l).ι =
      (l.map fun i => Fintype.card (M i).ι).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h : Fintype.card (FreeFactorization.tensorList w M (i :: l)).ι =
        Fintype.card (M i).ι * Fintype.card (FreeFactorization.tensorList w M l).ι :=
      Fintype.card_prod _ _
    rw [h, ih, List.map_cons, List.prod_cons]

/-- The tensor product of free factorizations along a list with the one entry `x` is the
factorization of `x`, up to the names of the basis vectors: a bijection of the bases keeps the
parities, the degrees and the entries of the differential. -/
theorem exists_equiv_tensorList_singleton (w : ι → R) (M : ∀ i, FreeFactorization R (w i))
    (x : ι) (l : List ι) (hl : l = [x]) :
    ∃ e : (FreeFactorization.tensorList w M l).ι ≃ (M x).ι, ∀ a b,
      (FreeFactorization.tensorList w M l).parity a = (M x).parity (e a) ∧
      (FreeFactorization.tensorList w M l).deg a = (M x).deg (e a) ∧
      (FreeFactorization.tensorList w M l).d a b = (M x).d (e a) (e b) := by
  subst hl
  refine ⟨Equiv.prodPUnit _, ?_⟩
  rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  refine ⟨add_zero _, add_zero _, ?_⟩
  change (M x).d a b * (1 : Matrix Unit Unit R) () () +
    (M x).sign a b * (0 : Matrix Unit Unit R) () () = _
  rw [Matrix.one_apply_eq, mul_one, Matrix.zero_apply, mul_zero, add_zero]
  rfl

end FreeFactorization
