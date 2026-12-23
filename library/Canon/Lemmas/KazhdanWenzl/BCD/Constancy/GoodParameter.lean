/-
The parameters that are `1`, `-1` or not roots of unity form a connected set.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The set of good parameters

* `TubaWenzl.GoodParameter`: the nonzero complex numbers that are `1`, `-1` or not roots of unity.
* They form a preconnected space, so that a locally constant function on them is constant.
-/

namespace TubaWenzl

/-- The nonzero complex numbers that are `1`, `-1` or not roots of unity. -/
abbrev GoodParameter : Type :=
  {q : ℂ // q ≠ 0 ∧ (q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q)}

namespace GoodParameter

/-- The parameter as a unit. -/
noncomputable def unit (t : GoodParameter) : ℂˣ := Units.mk0 t.1 t.2.1

/-- The parameter `1`. -/
def one : GoodParameter := ⟨1, one_ne_zero, Or.inl rfl⟩

/-- The value of a good parameter is continuous. -/
theorem continuous_val : Continuous fun t : GoodParameter => (t.unit : ℂ) :=
  continuous_subtype_val

/-- There are countably many complex numbers that are not good parameters. -/
theorem countable_compl :
    {q : ℂ | q ≠ 0 ∧ (q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q)}ᶜ.Countable := by
  refine ((Set.countable_singleton (0 : ℂ)).union
    (Set.countable_iUnion fun n : ℕ =>
      (Polynomial.nthRootsFinset (n + 1) (1 : ℂ)).countable_toSet)).mono
    fun q hq => ?_
  by_cases h0 : q = 0
  · exact Or.inl h0
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ne_eq, h0, not_false_eq_true, true_and,
      not_or, not_not] at hq
    obtain ⟨n, hn, hq⟩ := isOfFinOrder_iff_pow_eq_one.1 hq.2.2
    refine Or.inr (Set.mem_iUnion.2 ⟨n - 1, ?_⟩)
    rw [Finset.mem_coe, Nat.sub_add_cancel hn, Polynomial.mem_nthRootsFinset hn, hq]

/-- The good parameters are connected. -/
instance : PreconnectedSpace GoodParameter := by
  have h := (countable_compl.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
  rw [compl_compl] at h
  exact isPreconnected_iff_preconnectedSpace.1 h

end GoodParameter

end TubaWenzl
