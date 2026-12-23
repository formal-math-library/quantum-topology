import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Lemmas.KashiwaraVergne.LieShuffle
import Canon.Lemmas.KashiwaraVergne.LowDegree
import Canon.Lemmas.KashiwaraVergne.Tder

/-!
# The Kashiwara–Vergne equations in degree two

The constraints that the two equations of the generalized Kashiwara–Vergne problem put on the
terms of lowest degree of a tangential derivation `u = (A, B)` in two variables, with
`A = p y + c [x, y] + ⋯` and `B = q x + d [x, y] + ⋯`, and of a Duflo function
`a = a_2 s ^ 2 + ⋯`:

* `KV.coeff_sub_coeff_of_tanExp_add_eq_ch`: the equation `exp u (x + y) = ch(x, y)` gives
  `p - q = 1 / 2`;
* `KV.coeff_sub_coeff_of_isDufloFunction`: a Duflo function of `exp u` has `d - c = -2 a_2`;
* `KV.coeff_two_of_isDufloFunction`: with both equations, `a_2 = 1 / 48`.
-/

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient of `x y` in the Campbell–Hausdorff series `ch(x, y)` is `1 / 2`. -/
theorem coeff_ch_gen_zero_one :
    coeff [0, 1] (ch (gen 0) (gen 1) : Ass K (Fin 2)) = 1 / 2 := by
  rw [coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) (by simp)]
  simp [coeff_gen, coeff_gen_mul]

/-- The first Kashiwara–Vergne equation in degree two: if `exp u (x + y) = ch(x, y)` for the
tuple `u = (a_1, a_2)`, the coefficient of `y` in `a_1` exceeds the coefficient of `x` in `a_2`
by `1 / 2`. -/
theorem coeff_sub_coeff_of_tanExp_add_eq_ch {u : Fin 2 → Ass K (Fin 2)}
    (h : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    coeff [1] (u 0) - coeff [0] (u 1) = 1 / 2 := by
  have h1 := congrArg (coeff [0, 1]) h
  rw [coeff_ch_gen_zero_one] at h1
  have hx : (gen 0 + gen 1 : Ass K (Fin 2)) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 1 :=
    Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1)
  have h2 := coeff_eq_of_sub_mem_degreeGE (tanExp_sub_add_mem_degreeGE u hx) (w := [0, 1])
    (by simp)
  rw [h2] at h1
  simp [tupleDer_gen, coeff_gen, coeff_gen_mul, coeff_mul_gen] at h1
  rw [sub_eq_add_neg, h1]
  norm_num

/-- The second Kashiwara–Vergne equation in degree two: if `a` is a Duflo function of `exp u`
for the tangential derivation `u = (A, B)`, the coefficients of `x y` in `B` and in `A` differ
by `-2 a_2`, where `a_2` is the coefficient of `s ^ 2` in `a`. In degree two `j(exp u)` is the
divergence of `u`, and the class of `a(x) + a(y) - a(ch(x, y))` is `a_2` times the class of
`x ^ 2 + y ^ 2 - (x + y) ^ 2`. -/
theorem coeff_sub_coeff_of_isDufloFunction {u : tder K 2} {a : PowerSeries K}
    (h2 : IsDufloFunction u a) :
    coeff [0, 1] ((u : Fin 2 → Ass K (Fin 2)) 1) -
        coeff [0, 1] ((u : Fin 2 → Ass K (Fin 2)) 0) = -2 * PowerSeries.coeff 2 a := by
  have hu := u.2
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hu
  replace h2 := h2.2
  generalize (u : Fin 2 → Ass K (Fin 2)) = v at *
  have hA := (hu 0).1
  have hB := (hu 1).1
  have hAx : coeff [0] (v 0) = 0 := (hu 0).2
  have hBy : coeff [1] (v 1) = 0 := (hu 1).2
  have hA0 : coeff [] (v 0) = 0 := coeff_nil_of_mem_lie hA
  have hB0 : coeff [] (v 1) = 0 := coeff_nil_of_mem_lie hB
  have hAyx := coeff_pair_add_coeff_swap_of_mem_lie hA 0 1
  have hv0 : ∀ k, coeff [] (v k) = 0 := fun k => by fin_cases k <;> assumption
  -- the functional on `tr` that reads off the class of `x y`
  have hφc : ∀ f g : Ass K (Fin 2),
      (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) (f * g) =
        (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) (g * f) := by
    intro f g
    simp only [LinearMap.add_apply, coeff_mul, List.length_cons, List.length_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, List.take, List.drop]
    ring
  have hφ1 : (coeff [0, 1] + coeff [1, 0] : Ass K (Fin 2) →ₗ[K] K) 1 = 0 := by
    simp [coeff_one]
  rw [jac] at h2
  have e4 := tr.apply_eq_of_mk_eq _ hφ1 hφc h2
  have hD : (∑ k, gen k * partialDeriv k (v k) : Ass K (Fin 2)) ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 2 := by
    rw [mem_degreeGE_iff_coeff]
    intro w hw
    match w, hw with
    | [], _ => simp [Fin.sum_univ_two, coeff_gen_mul]
    | [z], _ =>
      fin_cases z <;> simp [Fin.sum_univ_two, coeff_gen_mul, coeff_partialDeriv, hAx, hBy]
  have hm : ∀ (m : ℕ) (w : List (Fin 2)), w.length = 2 → 0 < m →
      coeff w ((tupleDer v ^ m) (∑ k, gen k * partialDeriv k (v k))) = 0 := by
    intro m w hw hm
    exact mem_degreeGE_iff_coeff.mp
      (tupleDer_pow_mem_degreeGE_mul v (fun k => mem_degreeGE_one_iff.mpr (hv0 k)) m hD) w
      (by rw [hw]; omega)
  have hc : ∀ w : List (Fin 2), w.length < 3 → coeff w (ch (gen 0) (gen 1) : Ass K (Fin 2)) =
      coeff w (gen 0 : Ass K (Fin 2)) + coeff w (gen 1 : Ass K (Fin 2)) +
        2⁻¹ * (coeff w (gen 0 * gen 1 : Ass K (Fin 2)) - coeff w (gen 1 * gen 0 : Ass K (Fin 2))) :=
    fun w hw => coeff_ch_of_length_lt_three (by simp [coeff_gen]) (by simp [coeff_gen]) hw
  have c0 := hc [] (by simp)
  have c1 := hc [0] (by simp)
  have c2 := hc [1] (by simp)
  have c3 := hc [0, 1] (by simp)
  have c4 := hc [1, 0] (by simp)
  simp [coeff_gen, coeff_gen_mul] at c0 c1 c2 c3 c4
  simp only [LinearMap.add_apply, coeff_sum, map_sub, map_add, Ass.coeff_evalSeries,
    List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, map_smul,
    smul_eq_mul, hm 1 [0, 1] rfl one_pos, hm 2 [0, 1] rfl two_pos, hm 1 [1, 0] rfl one_pos,
    hm 2 [1, 0] rfl two_pos] at e4
  simp [Fin.sum_univ_two, coeff_gen, coeff_partialDeriv, coeff_one, pow_succ, coeff_mul,
    Finset.sum_range_succ, c0, c1, c2, c3, c4] at e4
  linear_combination e4 - hAyx

/-- The two Kashiwara–Vergne equations fix the term of degree two of the Duflo function: if
`exp u (x + y) = ch(x, y)` for a tangential derivation `u` and `a` is a Duflo function of
`exp u`, the coefficient of `s ^ 2` in `a` is `1 / 48`. Write `u = (A, B)` with
`A = p y + c [x, y] + ⋯` and `B = q x + d [x, y] + ⋯`. The first equation gives
`p - q = 1 / 2` in degree two and, on the words `x x y` and `x y y` in degree three,
`c - q / 4 = 1 / 12` and `d - p / 4 = -1 / 12`; the second equation gives `d - c = -2 a_2`. -/
theorem coeff_two_of_isDufloFunction {u : tder K 2} {a : PowerSeries K}
    (h1 : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1))
    (ha : IsDufloFunction u a) : PowerSeries.coeff 2 a = 1 / 48 := by
  have e1 := coeff_sub_coeff_of_tanExp_add_eq_ch h1
  have e4 := coeff_sub_coeff_of_isDufloFunction ha
  have hu := u.2
  simp only [tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hu
  generalize (u : Fin 2 → Ass K (Fin 2)) = v at *
  have hA := (hu 0).1
  have hB := (hu 1).1
  have hAx : coeff [0] (v 0) = 0 := (hu 0).2
  have hBy : coeff [1] (v 1) = 0 := (hu 1).2
  have hA0 : coeff [] (v 0) = 0 := coeff_nil_of_mem_lie hA
  have hB0 : coeff [] (v 1) = 0 := coeff_nil_of_mem_lie hB
  have hAxx : coeff [0, 0] (v 0) = 0 := coeff_replicate_of_mem_lie hA 0 (k := 2) (by norm_num)
  have hBxx : coeff [0, 0] (v 1) = 0 := coeff_replicate_of_mem_lie hB 0 (k := 2) (by norm_num)
  have hAyy : coeff [1, 1] (v 0) = 0 := coeff_replicate_of_mem_lie hA 1 (k := 2) (by norm_num)
  have hByy : coeff [1, 1] (v 1) = 0 := coeff_replicate_of_mem_lie hB 1 (k := 2) (by norm_num)
  -- the first equation on the words `x x y` and `x y y`
  have e2 := congrArg (coeff [0, 0, 1]) h1
  rw [coeff_ch_xxy, coeff_tanExp_add_xxy hA0 hB0 hAx hAxx hBxx] at e2
  have e3 := congrArg (coeff [0, 1, 1]) h1
  rw [coeff_ch_xyy, coeff_tanExp_add_xyy hA0 hB0 hBy hAyy hByy] at e3
  linear_combination (1 / 2 : K) * e4 + (1 / 2 : K) * e2 + (1 / 2 : K) * e3 -
    (1 / 4 : K) * (coeff [1] (v 0) - coeff [0] (v 1) + 1 / 2) * e1

end KV
