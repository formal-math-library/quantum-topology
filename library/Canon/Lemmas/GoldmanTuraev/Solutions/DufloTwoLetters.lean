/-
Duflo functions of two letters with a sum and with a Campbell–Hausdorff series.
-/
import Canon.GoldmanTuraev.CyclicSeries
import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.KashiwaraVergne.DufloDegreeFour

/-!
# Duflo functions of two letters

`|a(x) + a(y) - a(log (e^x e^y))|` is `|h(x) + h(y) - h(x + y)|` for some series `h` only if `a`
has no term in degree two.

## Main results

* `GoldmanTuraev.cycFour_eq_of_cyclicClass_eq`: `KV.cycFour` is defined on `|A|`.
* `GoldmanTuraev.coeff_two_eq_zero_of_cyclicClass_eq`.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K]

/-- Series with one class in `|A|` have one value of `KV.cycFour`. -/
theorem cycFour_eq_of_cyclicClass_eq {f g : Ass K (Fin 2)}
    (e : Ass.cyclicClass f = Ass.cyclicClass g) : cycFour f = cycFour g := by
  have hl5 : (↑([0, 1, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 1, 0, 1], [1, 0, 1, 0]} := by decide
  have hl6 : (↑([0, 0, 1, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 0, 1, 1], [0, 1, 1, 0], [1, 1, 0, 0], [1, 0, 0, 1]} := by decide
  have e5 := congrFun e ↑([0, 1, 0, 1] : List (Fin 2))
  have e6 := congrFun e ↑([0, 0, 1, 1] : List (Fin 2))
  simp only [Ass.cyclicClass_apply, hl5] at e5
  simp only [Ass.cyclicClass_apply, hl6] at e6
  simp at e5 e6
  rw [cycFour_apply, cycFour_apply]
  linear_combination e5 + 2 * e6

variable [CharZero K]

/-- On `|x x x y|` the powers of `log (e^x e^y)` below the fourth cancel, the fourth gives `4`. -/
theorem cyclicClass_ch_pow_xxxy (k : ℕ) (hk : k < 5) :
    Ass.cyclicClass ((ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) ^ k)
      ↑([0, 0, 0, 1] : List (Fin 2)) = if k = 4 then 4 else 0 := by
  have hl : (↑([0, 0, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]} := by decide
  have hc : (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) ∈ lie K (Fin 2) :=
    ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  have hs : ∀ w : List (Fin 2), w.length < 3 →
      Ass.coeff w (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) =
        Ass.coeff w (Ass.gen 0 : Ass K (Fin 2)) + Ass.coeff w (Ass.gen 1 : Ass K (Fin 2)) +
          2⁻¹ * (Ass.coeff w (Ass.gen 0 * Ass.gen 1 : Ass K (Fin 2)) -
            Ass.coeff w (Ass.gen 1 * Ass.gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [Ass.coeff_gen]) (by simp [Ass.coeff_gen]) hw
  have c0 := hs [] (by simp)
  have c1 := hs [0] (by simp)
  have c2 := hs [1] (by simp)
  have c3 := hs [0, 0] (by simp)
  have c4 := hs [0, 1] (by simp)
  have c5 := hs [1, 0] (by simp)
  simp [Ass.coeff_gen, Ass.coeff_gen_mul] at c0 c1 c2 c3 c4 c5
  have d0 : Ass.coeff [0, 0, 0] (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) = 0 :=
    coeff_replicate_of_mem_lie hc 0 (k := 3) (by norm_num)
  have d1 : Ass.coeff [0, 0, 1] (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) = 1 / 12 :=
    coeff_ch_xxy
  have s1 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [0, 1]
  have s2 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [1, 0]
  have t1 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [0, 0, 1]
  have t2 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [0, 1, 0]
  have t3 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [1, 0, 0]
  simp [shuffles, shufflesAux] at s1 s2 t1 t2 t3
  simp only [Ass.cyclicClass_apply, hl]
  generalize (ch (Ass.gen 0) (Ass.gen 1) : Ass K (Fin 2)) = c at *
  have d2 : Ass.coeff [0, 1, 0] c = -(1 / 6) := by linear_combination s1 - 2 * d1
  have d3 : Ass.coeff [1, 0, 0] c = 1 / 12 := by
    linear_combination (1 / 2 : K) * s2 - (1 / 2 : K) * d2
  interval_cases k <;>
    simp [pow_succ, Ass.coeff_mul, Ass.coeff_one, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5,
      d0, d1, d2, d3] <;>
    try norm_num
  linear_combination (1 / 3 : K) * (t1 + t2 + t3)


omit [CharZero K] in
/-- On `|x x x y|` only the fourth power of `x + y` counts, with `4`. -/
theorem cyclicClass_add_pow_xxxy (k : ℕ) (hk : k < 5) :
    Ass.cyclicClass ((Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)) ^ k)
      ↑([0, 0, 0, 1] : List (Fin 2)) = if k = 4 then 4 else 0 := by
  have hl : (↑([0, 0, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]} := by decide
  rw [Ass.cyclicClass_apply, hl]
  interval_cases k <;>
    simp [pow_succ, Ass.coeff_mul, Ass.coeff_one, Ass.coeff_gen, Finset.sum_range_succ] <;>
    norm_num

omit [CharZero K] in
/-- The value of `|h(x) + h(y) - h(f)|` on `|x x x y|`, from those of the powers of `f`. -/
theorem cyclicClass_duflo_xxxy (h : PowerSeries K) {f : Ass K (Fin 2)}
    (hf : ∀ k < 5, Ass.cyclicClass (f ^ k) ↑([0, 0, 0, 1] : List (Fin 2)) = if k =
        4 then 4 else 0) :
    Ass.cyclicClass (Ass.evalSeries h (Ass.gen 0) + Ass.evalSeries h (Ass.gen 1) -
      Ass.evalSeries h f) ↑([0, 0, 0, 1] : List (Fin 2)) = -(4 * PowerSeries.coeff 4 h) := by
  have hl : (↑([0, 0, 0, 1] : List (Fin 2)) : Cycle (Fin 2)).lists.toFinset =
      {[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]} := by decide
  have hev : ∀ g : Ass K (Fin 2),
      Ass.cyclicClass (Ass.evalSeries h g) ↑([0, 0, 0, 1] : List (Fin 2)) = ∑ k ∈ Finset.range 5,
        PowerSeries.coeff k h * Ass.cyclicClass (g ^ k) ↑([0, 0, 0, 1] : List (Fin 2)) := by
    intro g
    simp only [Ass.cyclicClass_apply, hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Ass.coeff_evalSeries, show w.length + 1 = 5 by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl]
  have hg : ∀ (i : Fin 2) (k : ℕ),
      Ass.cyclicClass ((Ass.gen i : Ass K (Fin 2)) ^ k) ↑([0, 0, 0, 1] : List (Fin 2)) = 0 := by
    intro i k
    rw [Ass.cyclicClass_apply, hl]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [Ass.coeff_gen_pow, if_neg]
    rintro rfl
    have h0 : (0 : Fin 2) = i := List.eq_of_mem_replicate (n := k) (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h <;> rw [h] <;> decide)
    have h1 : (1 : Fin 2) = i := List.eq_of_mem_replicate (n := k) (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h | h <;> rw [h] <;> decide)
    exact absurd (h0.trans h1.symm) (by decide)
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hev, hg, mul_zero,
    Finset.sum_const_zero, zero_add, zero_sub]
  rw [Finset.sum_eq_single 4 (fun k hk hk4 => by
      rw [hf k (Finset.mem_range.1 hk), if_neg hk4, mul_zero]) (by simp),
    hf 4 (by norm_num), if_pos rfl, mul_comm]

/-- **The sum and the Campbell–Hausdorff series give different Duflo functions.** -/
theorem coeff_two_eq_zero_of_cyclicClass_eq {a h : PowerSeries K}
    (e : Ass.cyclicClass (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
        Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1))) =
      Ass.cyclicClass (Ass.evalSeries h (Ass.gen 0) + Ass.evalSeries h (Ass.gen 1) -
        Ass.evalSeries h (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)))) :
    PowerSeries.coeff 2 a = 0 := by
  have e2 := cycFour_eq_of_cyclicClass_eq e
  rw [cycFour_duflo_ch, cycFour_duflo_add] at e2
  have e4 := congrFun e ↑([0, 0, 0, 1] : List (Fin 2))
  rw [cyclicClass_duflo_xxxy a cyclicClass_ch_pow_xxxy,
    cyclicClass_duflo_xxxy h cyclicClass_add_pow_xxxy] at e4
  linear_combination (-6 : K) * e2 + 15 * e4

end GoldmanTuraev

end
