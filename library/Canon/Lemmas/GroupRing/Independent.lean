/-
Independent elements of an abelian group of positive rank.
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Independent elements in an abelian group of given rank

An abelian group of positive rank contains an element of infinite order, and one of rank at least
two contains two elements without a multiplicative relation.  Both are stated for the
multiplicative copy of the group, which is where group rings need them.

* `GroupRing.exists_not_isOfFinOrder_of_rank_pos`: an element of infinite order.
* `GroupRing.exists_independent_of_two_le_rank`: two independent elements.
-/

namespace GroupRing

variable {A : Type*} [AddCommGroup A]

/-- An abelian group of rank at least two contains two elements `t₁`, `t₂` of its multiplicative
copy with no relation `t₁ ^ m * t₂ ^ n = 1` other than `m = n = 0`. -/
theorem exists_independent_of_two_le_rank (h : 2 ≤ Module.rank ℤ A) :
    ∃ t₁ t₂ : Multiplicative A, ∀ m n : ℤ, t₁ ^ m * t₂ ^ n = 1 → m = 0 ∧ n = 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank (R := ℤ) (M := A) (n := 2) (by exact_mod_cast h)
  have hf' : LinearIndependent ℤ ![f 0, f 1] := by
    convert hf using 1
    ext i
    fin_cases i <;> rfl
  rw [LinearIndependent.pair_iff] at hf'
  refine ⟨Multiplicative.ofAdd (f 0), Multiplicative.ofAdd (f 1), fun m n hmn => hf' m n ?_⟩
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add] at hmn
  exact Multiplicative.ofAdd.injective hmn

/-- An abelian group of positive rank contains an element of infinite order (in its
multiplicative copy). -/
theorem exists_not_isOfFinOrder_of_rank_pos (h : 0 < Module.rank ℤ A) :
    ∃ t : Multiplicative A, ¬ IsOfFinOrder t := by
  have h1 : ((1 : ℕ) : Cardinal) ≤ Module.rank ℤ A := by
    rw [Nat.cast_one]
    exact Cardinal.one_le_iff_pos.mpr h
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank (R := ℤ) (M := A) (n := 1) h1
  refine ⟨Multiplicative.ofAdd (f 0), fun hfin => ?_⟩
  rw [isOfFinOrder_iff_zpow_eq_one] at hfin
  obtain ⟨n, hn, hn'⟩ := hfin
  rw [← ofAdd_zsmul] at hn'
  have h0 : n • f 0 = 0 := Multiplicative.ofAdd.injective hn'
  rw [Fintype.linearIndependent_iff] at hf
  have := hf (fun _ => n) (by simpa using h0) 0
  exact hn this

end GroupRing
