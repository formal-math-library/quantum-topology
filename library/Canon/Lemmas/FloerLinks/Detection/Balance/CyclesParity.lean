/-
Lemmas only: corrections solving parities.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Corrections of parities

A vector of differences can be made even by some of given corrections as soon as it is even on
every mod 2 vector orthogonal to all of them.

## Main results

* `FloerLinks.Detection.exists_even_correction`: corrections making all differences even.
-/

open Finset

namespace FloerLinks.Detection

/-- **Corrections.**  If a vector of differences is even on every mod 2 vector orthogonal to all
columns of `M`, then adding some of the columns makes all its entries even. -/
theorem exists_even_correction {ι Φ : Type*} [Fintype ι] [Fintype Φ] (M : ι → Φ → ℤ) (p : Φ → ℤ)
    (h : ∀ q : Φ → ZMod 2, (∀ i, ∑ φ, q φ * (M i φ : ZMod 2) = 0) →
      ∑ φ, q φ * (p φ : ZMod 2) = 0) :
    ∃ (x : ι → Bool) (b : Φ → ℤ), ∀ φ, p φ + (∑ i, if x i then M i φ else 0) = 2 * b φ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N : ι → Φ → ZMod 2 := fun i φ => (M i φ : ZMod 2)
  set P : Φ → ZMod 2 := fun φ => (p φ : ZMod 2)
  have eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem : P ∈ Submodule.span (ZMod 2) (Set.range N) := by
    by_contra hP
    obtain ⟨g, hg, hgN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hP Module.Projective.of_free
    have hg' : ∀ y : Φ → ZMod 2, g y = ∑ φ, g (Pi.single φ 1) * y φ := fun y => by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp [mul_comm]
    refine hg ?_
    rw [hg' P]
    refine h _ fun i => ?_
    rw [← hg' (N i), ← Submodule.mem_bot (ZMod 2), ← hgN]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hmem
  refine ⟨fun i => decide (c i = 1), ?_⟩
  have key : ∀ φ, ((p φ + ∑ i, if decide (c i = 1) then M i φ else 0 : ℤ) : ZMod 2) = 0 := fun φ => by
    have e : ∀ i, ((if decide (c i = 1) then M i φ else 0 : ℤ) : ZMod 2) = c i * N i φ := fun i => by
      rcases eq_zero_or_one (c i) with hci | hci <;> simp [hci, N]
    have hφ := congrFun hc φ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hφ
    rw [Int.cast_add, Int.cast_sum, Finset.sum_congr rfl fun i _ => e i, hφ]
    exact CharTwo.add_self_eq_zero _
  choose b hb using fun φ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (key φ)
  exact ⟨b, fun φ => by exact_mod_cast hb φ⟩

end FloerLinks.Detection
