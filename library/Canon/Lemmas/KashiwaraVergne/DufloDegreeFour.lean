import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.LieShuffle
import Canon.Lemmas.KashiwaraVergne.LowDegree
import Canon.Lemmas.KashiwaraVergne.Tder

/-!
# Duflo functions in degree four

Proposition 6.1 of Alekseev and Torossian determines the even part of the Duflo functions of the
solutions of the Kashiwara–Vergne problem. This file proves the part of degree four of the
computation, for every tangential derivation `u = (A, B)` in two variables, with `c` and `d` the
coefficients of `x y` in `A` and `B`, and every power series
`a = a_2 s ^ 2 + a_3 s ^ 3 + a_4 s ^ 4 + ⋯`:

* `KV.sq_coeff_sub_coeff_of_jac_eq`: if the Jacobian cocycle `j(exp u)` is the class of
  `a(x) + a(y) - a(ch(x, y))`, then `(d - c) ^ 2 = 10 a_4 + a_2 / 6`;
* `KV.sq_coeff_sub_coeff_of_jac_eq_add`: if it is the class of `a(x) + a(y) - a(x + y)`, then
  `(d - c) ^ 2 = 10 a_4`.

The term `a_2 / 6` comes from the terms of degree two and three of the Campbell–Hausdorff
series.

The proof applies to both sides the functional `KV.cycFour` on series in `x`, `y` that adds the
coefficients of `x y x y`, `y x y x` and twice those of `x x y y`, `x y y x`, `y y x x`,
`y x x y`. It is constant on cyclic rotations of words, so it is defined on classes in `tr`;
it kills the Lie series and the series `x (∂_x A) + y (∂_y B)` whose class is the divergence
of `u` (`KV.cycFour_of_div_eq`), and its value on `u f` is `-2 (d - c) (f_{xy} + f_{yx})` for
every series `f`; this gives `KV.cycFour_of_jac_eq`: its value on every series of class
`j(exp u)` is `-(d - c) ^ 2`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- Two linear maps on series that agree on the series starting in degree `N` and on the words
of length less than `N` are equal. -/
theorem Ass.linearMap_ext_of_words {X M : Type*} [AddCommGroup M] [Module K M]
    {L L' : Ass K X →ₗ[K] M} (N : ℕ)
    (h0 : ∀ f ∈ degreeGE (gradedPart K X) N, L f = L' f)
    (hw : ∀ w : List X, w.length < N → L (w.map gen).prod = L' (w.map gen).prod) : L = L' := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f N
  have h1 := h0 _ ha
  rw [map_sub, map_sub] at h1
  have h2 : L ∘ₗ (FreeAlgebra.lift K (gen : X → Ass K X)).toLinearMap =
      L' ∘ₗ (FreeAlgebra.lift K (gen : X → Ass K X)).toLinearMap := by
    refine (basisFreeMonoid K X).ext fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    by_cases hlen : w.length < N
    · rw [lift_basisFreeMonoid]
      exact hw _ hlen
    · exact h0 _ (degreeGE_antitone (not_lt.mp hlen)
        (lift_gen_mem_degreeGE (basisFreeMonoid_mem_gradedPart w)))
  have h3 := LinearMap.congr_fun h2 a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h3
  rw [h3] at h1
  exact sub_left_injective h1

/-- The coefficient of a word in `f x y`: strip the last letter if it is `y`. -/
private theorem coeff_mul_gen_mul_gen (f : Ass K (Fin 2)) (x y : Fin 2) (w : List (Fin 2)) :
    coeff w (f * (gen x * gen y)) =
      if w.getLast? = some y then coeff w.dropLast (f * gen x) else 0 := by
  rw [← mul_assoc, coeff_mul_gen]

/-- The coefficient of a word in `f x y z`: strip the last letter if it is `z`. -/
private theorem coeff_mul_gen_mul_gen_mul_gen (f : Ass K (Fin 2)) (x y z : Fin 2)
    (w : List (Fin 2)) :
    coeff w (f * (gen x * (gen y * gen z))) =
      if w.getLast? = some z then coeff w.dropLast (f * (gen x * gen y)) else 0 := by
  rw [← mul_assoc (gen x), ← mul_assoc, coeff_mul_gen]

/-! ### The functional `cycFour` -/

/-- The functional on series in `x`, `y` that adds the coefficients of the cyclic rotations of
`x y x y` and twice those of the cyclic rotations of `x x y y`. -/
noncomputable def cycFour : Ass K (Fin 2) →ₗ[K] K :=
  coeff [0, 1, 0, 1] + coeff [1, 0, 1, 0] +
    (2 : K) • (coeff [0, 0, 1, 1] + coeff [0, 1, 1, 0] + coeff [1, 1, 0, 0] + coeff [1, 0, 0, 1])

theorem cycFour_apply (f : Ass K (Fin 2)) :
    cycFour f = coeff [0, 1, 0, 1] f + coeff [1, 0, 1, 0] f +
      2 * (coeff [0, 0, 1, 1] f + coeff [0, 1, 1, 0] f + coeff [1, 1, 0, 0] f +
        coeff [1, 0, 0, 1] f) := rfl

private theorem cycFour_of_mem_degreeGE {f : Ass K (Fin 2)}
    (hf : f ∈ degreeGE (gradedPart K (Fin 2)) 5) : cycFour f = 0 := by
  have h := mem_degreeGE_iff_coeff.mp hf
  rw [cycFour_apply, h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp)]
  ring

/-- The functional `cycFour` takes the same value on `f g` and `g f`. -/
theorem cycFour_mul_comm (f g : Ass K (Fin 2)) : cycFour (f * g) = cycFour (g * f) := by
  simp only [cycFour_apply, coeff_mul, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.take, List.drop]
  ring

theorem cycFour_one : cycFour (1 : Ass K (Fin 2)) = 0 := by
  simp [cycFour_apply, coeff_one]

/-- The functional `cycFour` only sees the first five terms of a sum of series. -/
private theorem cycFour_sum (s : ℕ → Ass K (Fin 2)) :
    cycFour (Ass.sum s) = ∑ m ∈ Finset.range 5, cycFour (s m) := by
  have h : ∀ w : List (Fin 2), w.length = 4 →
      coeff w (Ass.sum s) = ∑ m ∈ Finset.range 5, coeff w (s m) :=
    fun w hw => by rw [coeff_sum, hw]
  rw [cycFour_apply, h [0, 1, 0, 1] rfl, h [1, 0, 1, 0] rfl, h [0, 0, 1, 1] rfl,
    h [0, 1, 1, 0] rfl, h [1, 1, 0, 0] rfl, h [1, 0, 0, 1] rfl]
  simp only [cycFour_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The functional `cycFour` on the value of a power series in one variable. -/
theorem cycFour_evalSeries (a : PowerSeries K) (f : Ass K (Fin 2)) :
    cycFour (Ass.evalSeries a f) =
      ∑ k ∈ Finset.range 5, PowerSeries.coeff k a * cycFour (f ^ k) := by
  have h : ∀ w : List (Fin 2), w.length = 4 → coeff w (Ass.evalSeries a f) =
      ∑ k ∈ Finset.range 5, PowerSeries.coeff k a * coeff w (f ^ k) :=
    fun w hw => by rw [Ass.coeff_evalSeries, hw]
  rw [cycFour_apply, h [0, 1, 0, 1] rfl, h [1, 0, 1, 0] rfl, h [0, 0, 1, 1] rfl,
    h [0, 1, 1, 0] rfl, h [1, 1, 0, 0] rfl, h [1, 0, 0, 1] rfl]
  simp only [cycFour_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The functional `cycFour` kills the powers of a letter. -/
theorem cycFour_gen_pow (x : Fin 2) (k : ℕ) : cycFour ((gen x : Ass K (Fin 2)) ^ k) = 0 := by
  have h : ∀ w : List (Fin 2), (0 ∈ w ∧ 1 ∈ w) → coeff w ((gen x : Ass K (Fin 2)) ^ k) = 0 := by
    intro w hw
    rw [coeff_gen_pow, if_neg]
    rintro rfl
    have h0 := List.eq_of_mem_replicate hw.1
    have h1 := List.eq_of_mem_replicate hw.2
    exact absurd (h0.trans h1.symm) (by decide)
  rw [cycFour_apply, h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
    h _ (by simp)]
  ring

/-- The values of `cycFour` on the powers of `x + y`: only the fourth power contributes. -/
private theorem cycFour_add_pow :
    cycFour ((gen 0 + gen 1 : Ass K (Fin 2)) ^ 1) = 0 ∧
      cycFour ((gen 0 + gen 1 : Ass K (Fin 2)) ^ 2) = 0 ∧
      cycFour ((gen 0 + gen 1 : Ass K (Fin 2)) ^ 3) = 0 ∧
      cycFour ((gen 0 + gen 1 : Ass K (Fin 2)) ^ 4) = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [cycFour_apply, pow_succ, coeff_mul, Finset.sum_range_succ, coeff_gen]
  norm_num

/-- The functional `cycFour` after the tangential derivation of a pair `(A, B)` of Lie series,
`A` without term `x` and `B` without term `y`: with `c` and `d` the coefficients of `x y` in
`A` and `B`, it sends a series `f` to `-2 (d - c)` times the sum of the coefficients of `x y`
and `y x` in `f`. Both sides vanish on the series starting in degree four, so it is enough to
compare them on the words of length at most three. -/
private theorem cycFour_tupleDer {v : Fin 2 → Ass K (Fin 2)} (hA : v 0 ∈ lie K (Fin 2))
    (hB : v 1 ∈ lie K (Fin 2)) (hAx : coeff [0] (v 0) = 0) (hBy : coeff [1] (v 1) = 0)
    (f : Ass K (Fin 2)) :
    cycFour (tupleDer v f) = -2 * (coeff [0, 1] (v 1) - coeff [0, 1] (v 0)) *
      (coeff [0, 1] f + coeff [1, 0] f) := by
  have hAyx := coeff_pair_add_coeff_swap_of_mem_lie hA 0 1
  have hByx := coeff_pair_add_coeff_swap_of_mem_lie hB 0 1
  have hBxx : coeff [0, 0] (v 1) = 0 := coeff_replicate_of_mem_lie hB 0 (k := 2) (by norm_num)
  have hAyy : coeff [1, 1] (v 0) = 0 := coeff_replicate_of_mem_lie hA 1 (k := 2) (by norm_num)
  have key : cycFour ∘ₗ tupleDer v = (-2 * (coeff [0, 1] (v 1) - coeff [0, 1] (v 0))) •
      (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) := by
    refine Ass.linearMap_ext_of_words 4 (fun g hg => ?_) (fun w hw => ?_)
    · have h := mem_degreeGE_iff_coeff.mp hg
      rw [LinearMap.comp_apply, cycFour_of_mem_degreeGE (tupleDer_mem_degreeGE_succ v hg),
        LinearMap.smul_apply, LinearMap.add_apply, h _ (by simp), h _ (by simp)]
      simp
    · rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, cycFour_apply]
      match w, hw with
      | [], _ => simp [tupleDer_one, coeff_one]
      | [a], _ =>
        fin_cases a <;>
        · simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, coeff_gen]
      | [a, b], _ =>
        fin_cases a <;> fin_cases b <;>
        · simp [tupleDer_gen, tupleDer_mul, mul_sub, sub_mul, mul_add, mul_assoc, coeff_gen_mul,
            coeff_mul_gen, coeff_mul_gen_mul_gen, coeff_gen, hBxx, hAyy]
          try linear_combination hByx - hAyx
      | [a, b, c], _ =>
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
        · simp [tupleDer_gen, tupleDer_mul, mul_sub, sub_mul, mul_add, mul_assoc, coeff_gen_mul,
            coeff_mul_gen, coeff_mul_gen_mul_gen, coeff_mul_gen_mul_gen_mul_gen, coeff_gen, hAx,
            hBy]
          try ring
  have h := LinearMap.congr_fun key f
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] at h
  exact h

/-- The value of `cycFour` on `a(x) + a(y) - a(x + y)`: only the fourth power of `x + y`
contributes. -/
theorem cycFour_duflo_add (a : PowerSeries K) :
    cycFour (Ass.evalSeries a (gen 0) + Ass.evalSeries a (gen 1) -
      Ass.evalSeries a (gen 0 + gen 1) : Ass K (Fin 2)) = -(10 * PowerSeries.coeff 4 a) := by
  obtain ⟨p1, p2, p3, p4⟩ := cycFour_add_pow (K := K)
  rw [map_sub, map_add, cycFour_evalSeries, cycFour_evalSeries, cycFour_evalSeries]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cycFour_gen_pow, p1, p2, p3, p4,
    pow_zero, cycFour_one]
  ring

variable [CharZero K]

/-- The functional `cycFour` kills the Lie series. -/
theorem cycFour_of_mem_lie {f : Ass K (Fin 2)} (hf : f ∈ lie K (Fin 2)) : cycFour f = 0 := by
  have h1 := (mem_lie_iff_sum_coeff_shuffles.mp hf) [0, 1] [0, 1]
  have h2 := (mem_lie_iff_sum_coeff_shuffles.mp hf) [1, 0] [1, 0]
  have h3 := (mem_lie_iff_sum_coeff_shuffles.mp hf) [0] [1, 1, 0]
  have h4 := (mem_lie_iff_sum_coeff_shuffles.mp hf) [1] [0, 0, 1]
  simp [shuffles, shufflesAux] at h1 h2 h3 h4
  rw [cycFour_apply]
  linear_combination (-1 / 2 : K) * h1 - (1 / 2 : K) * h2 + 2 * h3 + 2 * h4

/-- The functional `cycFour` kills the series `x (∂_x A) + y (∂_y B)` for Lie series `A` and
`B`. -/
private theorem cycFour_divRep {v : Fin 2 → Ass K (Fin 2)} (hA : v 0 ∈ lie K (Fin 2))
    (hB : v 1 ∈ lie K (Fin 2)) : cycFour (∑ k, gen k * partialDeriv k (v k)) = 0 := by
  have h1 := (mem_lie_iff_sum_coeff_shuffles.mp hA) [1, 0] [1, 0]
  have h2 := (mem_lie_iff_sum_coeff_shuffles.mp hA) [0] [1, 1, 0]
  have h3 := (mem_lie_iff_sum_coeff_shuffles.mp hB) [0, 1] [0, 1]
  have h4 := (mem_lie_iff_sum_coeff_shuffles.mp hB) [1] [0, 0, 1]
  simp [shuffles, shufflesAux] at h1 h2 h3 h4
  simp [cycFour_apply, Fin.sum_univ_two, coeff_gen_mul, coeff_partialDeriv]
  linear_combination (-1 / 2 : K) * h1 + 2 * h2 - (1 / 2 : K) * h3 + 2 * h4

/-- The values of `cycFour` on the powers of the Campbell–Hausdorff series `ch(x, y)`: its
square contributes `1 / 6`, its cube nothing, and its fourth power `10`. -/
private theorem cycFour_ch_pow :
    cycFour ((ch (gen 0) (gen 1) : Ass K (Fin 2)) ^ 2) = 1 / 6 ∧
      cycFour ((ch (gen 0) (gen 1) : Ass K (Fin 2)) ^ 3) = 0 ∧
      cycFour ((ch (gen 0) (gen 1) : Ass K (Fin 2)) ^ 4) = 10 := by
  have hc : (ch (gen 0) (gen 1) : Ass K (Fin 2)) ∈ lie K (Fin 2) :=
    ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  have hl : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  -- the coefficients of `ch(x, y)` on the words of length at most two
  have c0 := hl [] (by simp)
  have c1 := hl [0] (by simp)
  have c2 := hl [1] (by simp)
  have c3 := hl [0, 0] (by simp)
  have c4 := hl [0, 1] (by simp)
  have c5 := hl [1, 0] (by simp)
  have c6 := hl [1, 1] (by simp)
  simp [coeff_gen, coeff_gen_mul] at c0 c1 c2 c3 c4 c5 c6
  -- and on the words of length three with both letters
  have d3 : coeff [0, 0, 1] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 / 12 := coeff_ch_xxy
  have d4 : coeff [0, 1, 1] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 / 12 := coeff_ch_xyy
  have s1 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [0, 1]
  have s2 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [0] [1, 0]
  have s3 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [1] [0, 1]
  have s4 := (mem_lie_iff_sum_coeff_shuffles.mp hc) [1] [1, 0]
  simp [shuffles, shufflesAux] at s1 s2 s3 s4
  generalize (ch (gen 0) (gen 1) : Ass K (Fin 2)) = c at *
  have d5 : coeff [0, 1, 0] c = -(1 / 6) := by linear_combination s1 - 2 * d3
  have d6 : coeff [1, 0, 0] c = 1 / 12 := by
    linear_combination (1 / 2 : K) * s2 - (1 / 2 : K) * d5
  have d7 : coeff [1, 0, 1] c = -(1 / 6) := by linear_combination s3 - 2 * d4
  have d8 : coeff [1, 1, 0] c = 1 / 12 := by
    linear_combination (1 / 2 : K) * s4 - (1 / 2 : K) * d7
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cycFour_apply, pow_succ, coeff_mul, Finset.sum_range_succ, c0, c1, c2, c3, c4, c5,
      c6, d3, d4, d5, d6, d7, d8] <;>
    norm_num

/-! ### The Jacobian cocycle and the two coboundaries -/

/-- The value of `cycFour` on the Jacobian cocycle: for a tangential derivation `u = (A, B)` in
two variables and every series `f` whose class is `j(exp u)`, it is `-(d - c) ^ 2`, with `c` and
`d` the coefficients of `x y` in `A` and `B`. -/
theorem cycFour_of_jac_eq {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2) {f : Ass K (Fin 2)}
    (h : jac v = tr.mk f) :
    cycFour f = -(coeff [0, 1] (v 1) - coeff [0, 1] (v 0)) ^ 2 := by
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hv
  have hA := (hv 0).1
  have hB := (hv 1).1
  have hAx : coeff [0] (v 0) = 0 := (hv 0).2
  have hBy : coeff [1] (v 1) = 0 := (hv 1).2
  have hAyx := coeff_pair_add_coeff_swap_of_mem_lie hA 0 1
  rw [jac] at h
  have e := tr.apply_eq_of_mk_eq cycFour cycFour_one cycFour_mul_comm h
  -- the series `x (∂_x A) + y (∂_y B)` starts in degree two
  have hD : (∑ k, gen k * partialDeriv k (v k) : Ass K (Fin 2)) ∈
      degreeGE (gradedPart K (Fin 2)) 2 := by
    rw [mem_degreeGE_iff_coeff]
    intro w hw
    match w, hw with
    | [], _ => simp [Fin.sum_univ_two, coeff_gen_mul]
    | [z], _ =>
      fin_cases z <;> simp [Fin.sum_univ_two, coeff_gen_mul, coeff_partialDeriv, hAx, hBy]
  have hm : ∀ m, 3 ≤ m → cycFour ((tupleDer v ^ m) (∑ k, gen k * partialDeriv k (v k))) = 0 :=
    fun m hm => cycFour_of_mem_degreeGE
      (degreeGE_antitone (by omega) (tupleDer_pow_mem_degreeGE v m hD))
  have hUD := mem_degreeGE_iff_coeff.mp (tupleDer_mem_degreeGE_succ v hD)
  -- only `u (x (∂_x A) + y (∂_y B)) / 2` contributes
  rw [cycFour_sum] at e
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_smul, smul_eq_mul, hm 3 le_rfl,
    hm 4 (by norm_num)] at e
  simp only [pow_zero, pow_succ, Module.End.mul_apply, Module.End.one_apply,
    cycFour_divRep hA hB, cycFour_tupleDer hA hB hAx hBy, hUD [0, 1] (by simp),
    hUD [1, 0] (by simp)] at e
  simp [Fin.sum_univ_two, coeff_gen_mul, coeff_partialDeriv, Nat.factorial] at e
  linear_combination (-1 : K) * e -
    (coeff [0, 1] (v 1) - coeff [0, 1] (v 0)) * hAyx

/-- The functional `cycFour` kills every series whose class is the divergence of a tangential
derivation in two variables. -/
theorem cycFour_of_div_eq {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2) {f : Ass K (Fin 2)}
    (h : div v = tr.mk f) : cycFour f = 0 := by
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hv
  rw [div_apply] at h
  rw [← tr.apply_eq_of_mk_eq cycFour cycFour_one cycFour_mul_comm h]
  exact cycFour_divRep (hv 0).1 (hv 1).1

/-- The value of `cycFour` on `a(x) + a(y) - a(ch(x, y))`: the powers of `ch(x, y)` with
exponents two and four contribute. -/
theorem cycFour_duflo_ch (a : PowerSeries K) :
    cycFour (Ass.evalSeries a (gen 0) + Ass.evalSeries a (gen 1) -
      Ass.evalSeries a (ch (gen 0) (gen 1)) : Ass K (Fin 2)) =
      -(10 * PowerSeries.coeff 4 a + PowerSeries.coeff 2 a / 6) := by
  have hc : (ch (gen 0) (gen 1) : Ass K (Fin 2)) ∈ lie K (Fin 2) :=
    ch_mem_lie (gen_mem_lie 0) (gen_mem_lie 1)
  obtain ⟨p2, p3, p4⟩ := cycFour_ch_pow (K := K)
  rw [map_sub, map_add, cycFour_evalSeries, cycFour_evalSeries, cycFour_evalSeries]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cycFour_gen_pow, p2, p3, p4, pow_zero,
    pow_one, cycFour_one, cycFour_of_mem_lie hc]
  ring

/-! ### The relation in degree four -/

/-- **Proposition 6.1 of Alekseev–Torossian in degree four.** If the Jacobian cocycle of the
tangential automorphism `exp u`, `u = (A, B)`, is the class of `a(x) + a(y) - a(ch(x, y))` for a
power series `a`, then the coefficients `c` and `d` of `x y` in `A` and `B` satisfy
`(d - c) ^ 2 = 10 a_4 + a_2 / 6`. -/
theorem sq_coeff_sub_coeff_of_jac_eq {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2)
    {a : PowerSeries K}
    (h : jac v = tr.mk (Ass.evalSeries a (gen 0) + Ass.evalSeries a (gen 1) -
      Ass.evalSeries a (ch (gen 0) (gen 1)))) :
    (coeff [0, 1] (v 1) - coeff [0, 1] (v 0)) ^ 2 =
      10 * PowerSeries.coeff 4 a + PowerSeries.coeff 2 a / 6 := by
  have e := cycFour_of_jac_eq hv h
  rw [cycFour_duflo_ch] at e
  linear_combination e

/-- The relation in degree four for the class of `a(x) + a(y) - a(x + y)`, with `x + y` in place
of the Campbell–Hausdorff series: `(d - c) ^ 2 = 10 a_4`. -/
theorem sq_coeff_sub_coeff_of_jac_eq_add {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2)
    {a : PowerSeries K}
    (h : jac v = tr.mk (Ass.evalSeries a (gen 0) + Ass.evalSeries a (gen 1) -
      Ass.evalSeries a (gen 0 + gen 1))) :
    (coeff [0, 1] (v 1) - coeff [0, 1] (v 0)) ^ 2 = 10 * PowerSeries.coeff 4 a := by
  have e := cycFour_of_jac_eq hv h
  rw [cycFour_duflo_add] at e
  linear_combination e

end KV
