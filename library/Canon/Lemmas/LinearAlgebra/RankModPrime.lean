/-
Reduction modulo a prime lowers the rank.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Module

/-!
# Reduction modulo a prime lowers the rank

## Main results

* `Matrix.linearIndependent_int_of_zmod`
* `Matrix.rank_intCast_zmod_le_rank_intCast_rat`
-/

open scoped DirectSum

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype n] in
/-- Integer vectors that are independent modulo a prime are independent over the integers. -/
theorem linearIndependent_int_of_zmod {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (v : ι → n → ℤ) (h : LinearIndependent (ZMod p) fun i k => (v i k : ZMod p)) :
    LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff]
  suffices key : ∀ N : ℕ, ∀ c : ι → ℤ, ∑ i, (c i).natAbs = N → ∑ i, c i • v i = 0 → c = 0 from
    fun c hc i => congrFun (key _ c rfl hc) i
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hN hc
    by_contra hne
    have hmod : ∀ i, (c i : ZMod p) = 0 := by
      refine Fintype.linearIndependent_iff.1 h (fun i => (c i : ZMod p)) ?_
      funext k
      have h1 := congrArg (fun f : n → ℤ => (f k : ZMod p)) hc
      simpa [Finset.sum_apply] using h1
    choose d hd using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).1 (hmod i)
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hd0 : ∑ i, d i • v i = 0 := by
      funext k
      have h1 := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd, mul_assoc, ← Finset.mul_sum,
        Pi.zero_apply, mul_eq_zero] at h1
      simpa [Finset.sum_apply] using h1.resolve_left hp
    have hdne : ∃ i, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => by rw [hd i, hall i, mul_zero]; rfl)
    obtain ⟨i₀, hi₀⟩ := hdne
    have hlt : ∑ i, (d i).natAbs < N := by
      rw [← hN]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · rw [hd i, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
      · rw [hd i₀, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_left (Int.natAbs_pos.2 hi₀) (Fact.out : p.Prime).one_lt
    exact hi₀ (congrFun (ih _ hlt d rfl hd0) i₀)

/-- **Reduction modulo a prime lowers the rank** of an integer matrix. -/
theorem rank_intCast_zmod_le_rank_intCast_rat (p : ℕ) [Fact p.Prime] (A : Matrix m n ℤ) :
    (A.map (fun z => (z : ZMod p))).rank ≤ (A.map (fun z => (z : ℚ))).rank := by
  classical
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod p) (A.map (fun z => (z : ZMod p))).row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hli]
  have hZ : LinearIndependent ℤ (A.row ∘ a) := linearIndependent_int_of_zmod (A.row ∘ a) hli
  have hQ : LinearIndependent ℚ ((A.map (fun z => (z : ℚ))).row ∘ a) := by
    rw [← LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)]
    refine hZ.map' (LinearMap.pi fun k => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj k)) ?_
    refine LinearMap.ker_eq_bot.2 fun f g hfg => funext fun k => ?_
    exact Int.cast_injective (α := ℚ) (congrFun hfg k)
  rw [← finrank_span_eq_card hQ]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

end Matrix
