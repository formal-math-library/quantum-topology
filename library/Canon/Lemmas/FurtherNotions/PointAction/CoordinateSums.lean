/-
Sums over products of finite sets, changed in one coordinate at a time.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums changed in one coordinate at a time

A function of finitely many coordinates satisfies one linear relation in each coordinate, whatever
the others are: its weighted sum over one finite set of values is the sum over another one.  Then
the weighted sums over the products of these sets agree.

## Main results

* `FurtherNotions.PointAction.sum_piFinset_smul_eq`
-/

open Finset Function

namespace FurtherNotions.PointAction

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : n → Type*}

/-- A sum over a product of finite sets, one coordinate first. -/
theorem sum_piFinset_update {M : Type*} [AddCommMonoid M] (u : ∀ i, Finset (ι i)) (i : n)
    (B : Finset (ι i)) (x₀ : ι i) (g : (∀ i, ι i) → M) :
    ∑ σ ∈ Fintype.piFinset (update u i B), g σ =
      ∑ σ ∈ Fintype.piFinset (update u i {x₀}), ∑ x ∈ B, g (update σ i x) := by
  have hmem : ∀ (C : Finset (ι i)) (σ : ∀ i, ι i), σ ∈ Fintype.piFinset (update u i C) ↔
      σ i ∈ C ∧ ∀ j ≠ i, σ j ∈ u j := fun C σ => by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h => ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩, fun h j => ?_⟩
    by_cases hj : j = i
    · subst hj
      simpa using h.1
    · simpa [hj] using h.2 j hj
  rw [← sum_product']
  refine sum_nbij' (fun σ => (update σ i x₀, σ i)) (fun q => update q.1 i q.2) (fun σ hσ => ?_)
    (fun q hq => ?_) (fun σ _ => by simp) (fun q hq => ?_) (fun σ _ => by simp)
  · obtain ⟨h1, h2⟩ := (hmem B σ).1 hσ
    exact mem_product.2 ⟨(hmem _ _).2 ⟨by simp, fun j hj => by simpa [hj] using h2 j hj⟩, h1⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hq
    exact (hmem _ _).2 ⟨by simpa using h2, fun j hj => by simpa [hj] using ((hmem _ _).1 h1).2 j hj⟩
  · obtain ⟨h1, -⟩ := mem_product.1 hq
    have h := mem_singleton.1 ((hmem _ _).1 h1).1
    exact Prod.ext (by simp [← h]) (by simp)

/-- **Sums changed in one coordinate at a time.** -/
theorem sum_piFinset_smul_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {s t : ∀ i, Finset (ι i)} {a : ∀ i, ι i → R} {f : (∀ i, ι i) → M}
    (h : ∀ i σ, ∑ x ∈ s i, a i x • f (update σ i x) = ∑ x ∈ t i, a i x • f (update σ i x)) :
    ∑ σ ∈ Fintype.piFinset s, (∏ i, a i (σ i)) • f σ =
      ∑ σ ∈ Fintype.piFinset t, (∏ i, a i (σ i)) • f σ := by
  rcases isEmpty_or_nonempty (∀ i, ι i) with hempty | ⟨⟨σ₀⟩⟩
  · rw [eq_empty_of_isEmpty (Fintype.piFinset s), eq_empty_of_isEmpty (Fintype.piFinset t)]
  have hprod : ∀ i (σ : ∀ i, ι i) x, ∏ l, a l (update σ i x l) =
      (∏ l ∈ univ.erase i, a l (σ l)) * a i x := fun i σ x => by
    rw [← prod_erase_mul _ _ (mem_univ i), update_self]
    refine congrArg (· * a i x) (prod_congr rfl fun l hl => ?_)
    rw [update_of_ne (ne_of_mem_erase hl)]
  have key : ∀ A : Finset n, ∑ σ ∈ Fintype.piFinset (A.piecewise t s), (∏ i, a i (σ i)) • f σ =
      ∑ σ ∈ Fintype.piFinset s, (∏ i, a i (σ i)) • f σ := fun A => by
    induction A using Finset.induction_on with
    | empty => rw [piecewise_empty]
    | insert i A hi ih =>
      rw [piecewise_insert, sum_piFinset_update _ i _ (σ₀ i), ← ih]
      conv_rhs => rw [← update_eq_self i (A.piecewise t s), sum_piFinset_update _ i _ (σ₀ i),
        piecewise_eq_of_notMem _ _ _ hi]
      refine sum_congr rfl fun σ _ => ?_
      simp_rw [hprod, mul_smul, ← smul_sum, h i σ]
  rw [← key univ, piecewise_univ]

end FurtherNotions.PointAction
