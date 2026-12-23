/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Projection
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Functions on a curve with given polar parts

Let a space of functions on the overlap of two charts of a curve be a complement of the functions
on the second chart.  For each polar part at the point outside the first chart it contains one
function, and the expansions of these functions span the series without regular part.

## Main results

* `BasicBundle.Theta.exists_regularParts`: the functions with one pole.
* `BasicBundle.Theta.regularPart_exp_of_mem`: the regular parts vanish.
-/

noncomputable section

open PowerSeries LaurentSeries LaszloTheta
open ClassicalLanglands.Picard (TwoChartCurve)

namespace BasicBundle.Theta

variable {C : TwoChartCurve ℂ} (E : C.Disc) {N : Submodule ℂ C.A}
    (hN : IsCompl N (Subalgebra.toSubmodule C.i₁.range))

include hN in
/-- The functions with given polar parts. -/
theorem exists_regularParts : ∃ q : ℕ → ℂ⟦X⟧, ∀ n : ℕ, ∃ c ∈ N,
    E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ) := by
  have h (n : ℕ) : ∃ (q : ℂ⟦X⟧), ∃ c ∈ N,
      E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q : LaurentSeries ℂ) := by
    obtain ⟨a, ha⟩ := E.exists_sub_mem (HahnSeries.single (-(n : ℤ) - 1) 1) 0
    obtain ⟨c, hc, d, hd, rfl⟩ :=
      Submodule.mem_sup.1 (hN.sup_eq_top.ge (Submodule.mem_top (x := a)))
    obtain ⟨q, hq⟩ := mem_degreeGE_zero_iff.1 (sub_mem ((E.mem_range_iff d).1 hd) ha)
    refine ⟨q, c, hc, ?_⟩
    rw [show (q : LaurentSeries ℂ) = _ from hq, map_add]
    abel
  choose q hq using h
  exact ⟨q, hq⟩

variable {q : ℕ → ℂ⟦X⟧} (hq : ∀ n : ℕ, ∃ c ∈ N,
  E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ))

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
include hN hq in
/-- The regular part of a function in the complement vanishes. -/
theorem regularPart_exp_of_mem {c : C.A} (hc : c ∈ N) : regularPart q (E.exp c) = 0 := by
  choose s hs hs' using hq
  have hsmul (r : ℂ) (a : C.A) : E.exp (r • a) = HahnSeries.C r * E.exp a := by
    rw [Algebra.smul_def, map_mul]
    exact congrArg (· * E.exp a) ((E.exp.commutes r).trans (HahnSeries.ofPowerSeries_C r))
  let h := E.exp c
  let s' : C.A := ∑ n ∈ Finset.range (-h.order).toNat, h.coeff (-(n : ℤ) - 1) • s n
  have h1 : s' ∈ N := Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hs n)
  have h2 : regularPart q (E.exp s') = 0 := by
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hsmul, hs', regularPart_C_mul, map_sub, regularPart_single, regularPart_coe, sub_self,
      smul_zero]
  have h3 : c - s' ∈ C.i₁.range := by
    refine (E.mem_range_iff _).2 fun k hk => ?_
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    have hm (m : ℕ) : (E.exp (h.coeff (-(m : ℤ) - 1) • s m)).coeff (-(n : ℤ) - 1) =
        if m = n then h.coeff (-(n : ℤ) - 1) else 0 := by
      rw [hsmul, hs', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
        PowerSeries.coeff_coe, if_pos hk, sub_zero, HahnSeries.coeff_single, smul_eq_mul]
      split_ifs with h1 h2 h2
      · rw [h2, mul_one]
      · omega
      · omega
      · rw [mul_zero]
    rw [map_sub, map_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_congr rfl
      fun m _ => hm m, Finset.sum_ite_eq', ite_eq_left_iff.2, sub_self]
    intro hn
    exact (coeff_eq_zero_of_lt_neg h (by rw [Finset.mem_range] at hn; omega)).symm
  have h4 : c - s' = 0 := Submodule.disjoint_def.1 hN.disjoint _ (sub_mem hc h1) h3
  rw [sub_eq_zero.1 h4, h2]

end BasicBundle.Theta
