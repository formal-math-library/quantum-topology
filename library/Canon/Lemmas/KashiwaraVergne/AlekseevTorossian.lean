import Canon.Lemmas.KashiwaraVergne.AssociatorConjugator
import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.ConjCoeff
import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.SubstCoeff
import Canon.Lemmas.KashiwaraVergne.TauSolution

/-!
# The pair of Alekseev and Torossian of a Drinfel'd series

Let `Ψ` be a Drinfeld associator with parameter `1` over a field of characteristic zero, a
series in two letters, and put `z = -(x + y)`, `g₁ = Ψ(x, z)` and `g₂ = e^{z / 2} Ψ(y, z)`.
This file proves the theorem of Alekseev, Enriquez and Torossian in the form

* `KV.exists_tder_conj_of_isDrinfeldAssociator_one`: there are a tangential derivation `w` and
  a power series `a` in `s² K[[s]]` such that `F = exp w` sends `x` to `g₁ x g₁⁻¹`, `y` to
  `g₂ y g₂⁻¹` and the Campbell–Hausdorff series of `x`, `y` to `x + y`, and
  `j(F) = tr (a(x) + a(y) - a(x + y))`.

The series `Φ(A, B) = Ψ(B, A)` is a Drinfeld associator in the normalisation of Alekseev and
Torossian; for the solution `exp u` of the generalized Kashiwara–Vergne problem that belongs to
`Φ`, the automorphism `F = e^{t / 2} (exp u)⁻¹`, `t = (y, x)`, has the two conjugating series
(`KV.exists_solution_conj_of_isDrinfeldAssociator`). Its Jacobian cocycle is computed from the
cocycle property of `j`, from `j(e^{t / 2}) = 0` and from the Duflo function `b` of `exp u`:
`a = -b` (`KV.jac_bch_smul_t_neg`). The same computation, read backwards, recovers a solution
of the Kashiwara–Vergne problem from the pair `(F, a)`
(`KV.isDufloFunction_neg_of_conj`); there `F` is determined by the two conjugating series
(`KV.eq_of_tanExp_gen_eq`).

The terms of low degree are read off from the conjugating series: a Drinfeld associator with
parameter `1` begins with `1 + [A, B] / 24` (`KV.coeff_of_isDrinfeldAssociator_one`), the
coefficient of `x y` in `g₂ y g₂⁻¹` is the coefficient of `x` in `g₂`
(`KV.coeff_exp_smul_mul_subst_mul_gen_one_mul_inverse`), and the coefficient of `x y x` in `g₁ x g₁⁻¹` is
the difference of the coefficients of `x y` and `y x` in `g₁`
(`KV.coeff_subst_conj_gen_zero`).
-/

namespace KV

open Ass

variable {K : Type*} [Field K] {X Y : Type*}

/-! ### Substitutions and inverses -/

/-- A substitution of series without constant term commutes with a substitution. -/
theorem subst_pair_subst_pair {Z : Type*} (c : Y → Ass K Z) {a b : Ass K Y}
    (ha : coeff [] a = 0) (hb : coeff [] b = 0) (Φ : Ass K (Fin 2)) :
    subst c (subst ![a, b] Φ) = subst ![subst c a, subst c b] Φ := by
  have h : (fun x => subst c ((![a, b] : Fin 2 → Ass K Y) x)) = ![subst c a, subst c b] := by
    funext x
    fin_cases x <;> rfl
  rw [subst_subst _ _ (fun x => by fin_cases x <;> assumption), h]

/-- The inversion relation of a Drinfeld associator at two series `a`, `b` without constant
term: `Ψ(b, a) Ψ(a, b) = 1`. -/
theorem swap_mul_subst [CharZero K] {μ : K} {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator μ Ψ)
    {a b : Ass K Y} (ha : coeff [] a = 0) (hb : coeff [] b = 0) :
    subst ![b, a] Ψ * subst ![a, b] Ψ = 1 := by
  have hS := isFilteredAlgHom_subst (![a, b] : Fin 2 → Ass K Y)
  have h0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have s0 : subst ![a, b] (gen 0) = a := subst_gen_of_coeff_nil (b := ![a, b]) (x := 0) ha
  have s1 : subst ![a, b] (gen 1) = b := subst_gen_of_coeff_nil (b := ![a, b]) (x := 1) hb
  have H := congrArg (subst ![a, b]) ((Ass.subst_swap_mul_eq_one_iff Ψ).2 h.swap_mul)
  rw [hS.2.1, hS.1, subst_pair_subst_pair _ h1 h0, s0, s1] at H
  exact H

/-- A series `f` with `f g = g x`, where `g` has constant term `1`, is the conjugate
`g x g⁻¹`. -/
theorem eq_mul_mul_ringInverse {f g x : Ass K X} (hg : coeff [] g = 1) (h : f * g = g * x) :
    f = g * x * Ring.inverse g := by
  rw [← h, mul_assoc, mul_inverse_of_coeff_nil hg, mul_one]

/-- The constant term of a product `e^s f`, for a series `f` with constant term `1`, is `1`. -/
theorem coeff_nil_exp_mul [CharZero K] (s : Ass K X) {f : Ass K X} (hf : coeff [] f = 1) :
    coeff [] (GradedCompletion.exp s * f) = 1 := by
  rw [coeff_mul]
  simp only [List.length_nil, zero_add, Finset.sum_range_one, List.take_nil, List.drop_nil]
  rw [hf, mul_one, coeff_exp]
  simp [coeff_one]

/-! ### The terms of low degree of the conjugates -/

/-- The coefficient of `x_i x_j` in a product `g x_k h` of a letter with two series `g`, `h`
with constant term `1`: `[j = k] g_i + [i = k] h_j`, where `g_i` is the coefficient of `x_i` in
`g`. -/
theorem coeff_pair_mul_gen_mul [DecidableEq X] {g h : Ass K X} (hg : coeff [] g = 1)
    (hh : coeff [] h = 1) (i j k : X) :
    coeff [i, j] (g * gen k * h) =
      (if j = k then coeff [i] g else 0) + (if i = k then coeff [j] h else 0) := by
  rw [coeff_mul]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, List.take_zero, List.drop_zero, zero_add, List.take_succ_cons,
    List.drop_succ_cons, coeff_mul_gen, hh]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj, hg, add_comm]

/-- The terms of degree two of `g y h⁻¹` for `g = e^{c (x + y)} Ψ(b)` and
`h = e^{c' (x + y)} Ψ(b)`, where `Ψ` has constant term `1` and no terms of degree one and the
series `b p` have no constant term: the coefficient of `x y` is `c` and the coefficient of
`y x` is `-c'`. For `c' = c` this is the conjugate `g y g⁻¹ = y + c [x, y] + ⋯`. -/
theorem coeff_exp_smul_mul_subst_mul_gen_one_mul_inverse [CharZero K] {Ψ : Ass K (Fin 2)}
    (h0 : coeff [] Ψ = 1) (hlin : ∀ p, coeff [p] Ψ = 0) {b : Fin 2 → Ass K (Fin 2)}
    (hb : ∀ p, coeff [] (b p) = 0) (c c' : K) :
    coeff [0, 1] (GradedCompletion.exp (c • (gen 0 + gen 1)) * subst b Ψ * gen 1 *
        Ring.inverse (GradedCompletion.exp (c' • (gen 0 + gen 1)) * subst b Ψ)) = c ∧
      coeff [1, 0] (GradedCompletion.exp (c • (gen 0 + gen 1)) * subst b Ψ * gen 1 *
        Ring.inverse (GradedCompletion.exp (c' • (gen 0 + gen 1)) * subst b Ψ)) = -c' := by
  have hf : coeff [] (subst b Ψ) = 1 := by rw [coeff_nil_subst, h0]
  have hl : ∀ i, coeff [i] (subst b Ψ) = 0 := fun i => by
    rw [coeff_single_subst hb]
    simp [hlin]
  have hg := coeff_nil_exp_mul (c • (gen 0 + gen 1) : Ass K (Fin 2)) hf
  have hg' := coeff_nil_exp_mul (c' • (gen 0 + gen 1) : Ass K (Fin 2)) hf
  rw [coeff_pair_mul_gen_mul hg (coeff_nil_inverse hg'),
    coeff_pair_mul_gen_mul hg (coeff_nil_inverse hg')]
  simp only [coeff_single_inverse hg', coeff_single_exp_smul_mul _ _ hf, hl]
  simp [coeff_gen]

/-- The coefficient of `x y x` in the conjugate `g x g⁻¹` for `g = Ψ(b)`, where `Ψ` has
constant term `1` and no terms of degree one and the series `b p` have no constant term: the
difference of the coefficients of `x y` and of `y x` in `g`. -/
theorem coeff_subst_conj_gen_zero {Ψ : Ass K (Fin 2)} (h0 : coeff [] Ψ = 1)
    (hlin : ∀ p, coeff [p] Ψ = 0) {b : Fin 2 → Ass K (Fin 2)} (hb : ∀ p, coeff [] (b p) = 0) :
    coeff [0, 1, 0] (subst b Ψ * gen 0 * Ring.inverse (subst b Ψ)) =
      ∑ p, ∑ q, coeff [p, q] Ψ *
        (coeff [0] (b p) * coeff [1] (b q) - coeff [1] (b p) * coeff [0] (b q)) := by
  have hg : coeff [] (subst b Ψ) = 1 := by rw [coeff_nil_subst, h0]
  have hl : ∀ x, coeff [x] (subst b Ψ) = 0 := fun x => by
    rw [coeff_single_subst hb]
    simp [hlin]
  rw [coeff_triple_conj_gen hg hl, if_pos rfl, if_pos rfl, coeff_pair_subst hb,
    coeff_pair_subst hb]
  simp only [hlin, zero_mul, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The beginning of a Drinfeld associator `Ψ` with parameter `1` is `1 + [A, B] / 24`: its
constant term is `1`, it has no term of degree one, and its term of degree two is
`(A B - B A) / 24`. These are the terms of the associator `Φ(A, B) = Ψ(B, A)` in the
normalisation of Alekseev and Torossian, which begins with `1 - [A, B] / 24`. -/
theorem coeff_of_isDrinfeldAssociator_one [CharZero K] {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator (1 : K) Ψ) :
    coeff [] Ψ = 1 ∧ (∀ p, coeff [p] Ψ = 0) ∧ coeff [0, 1] Ψ = 1 / 24 ∧
      coeff [1, 0] Ψ = -(1 / 24) ∧ coeff [0, 0] Ψ = 0 ∧ coeff [1, 1] Ψ = 0 := by
  have hΦ := isDrinfeldAssociator_subst_swap_smul (one_ne_zero (α := K)) h
  have hswap : (![(1 : K)⁻¹ • gen 1, (1 : K)⁻¹ • gen 0] : Fin 2 → Ass K (Fin 2)) =
      ![gen 1, gen 0] := by
    rw [inv_one, one_smul, one_smul]
  rw [hswap] at hΦ
  have hb : ∀ p, coeff [] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) p) = 0 := by
    intro p
    fin_cases p <;> simp [coeff_gen]
  have e0 := hΦ.1.1
  have e1 := hΦ.coeff_letter
  have e01 := hΦ.coeff_AB
  have e00 := hΦ.1.coeff_sq 0
  have e11 := hΦ.1.coeff_sq 1
  have e10 := hΦ.1.coeff_add_coeff 0 1
  simp only [e1, mul_zero, e01] at e00 e11 e10
  rw [coeff_nil_subst] at e0
  have l0 := e1 1
  have l1 := e1 0
  rw [coeff_single_subst hb] at l0 l1
  rw [coeff_pair_subst hb] at e01 e00 e11 e10
  simp [Fin.sum_univ_two, coeff_gen] at l0 l1 e01 e00 e11 e10
  refine ⟨e0, fun p => ?_, ?_, ?_, e11, e00⟩
  · fin_cases p
    · exact l0
    · exact l1
  · linear_combination e10
  · linear_combination e01

/-! ### Power series in one variable and the Jacobian cocycle of an inverse -/

/-- A filtered algebra map commutes with the values of power series in one variable at series
without constant term. -/
theorem map_evalSeries_of_isFilteredAlgHom {T : Ass K X →ₗ[K] Ass K Y}
    (hT : IsFilteredAlgHom T) (p : PowerSeries K) {f : Ass K X} (hf : coeff [] f = 0) :
    T (evalSeries p f) = evalSeries p (T f) := by
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 : evalSeries p f - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • f ^ k ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) N :=
    sum_sub_partial_mem_degreeGE (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE hf d)) N
  have h2 : evalSeries p (T f) - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • T f ^ k ∈
      GradedCompletion.degreeGE (FreeAlgebra.gradedPart K Y) N :=
    sum_sub_partial_mem_degreeGE
      (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE (hT.coeff_nil hf) d)) N
  have h3 := hT.2.2 N _ h1
  rw [map_sub, map_sum] at h3
  simp only [map_smul, hT.map_pow] at h3
  have h4 := Submodule.sub_mem _ h3 h2
  rwa [sub_sub_sub_cancel_right] at h4

/-- The value of the negative of a power series. -/
theorem evalSeries_neg (p : PowerSeries K) (f : Ass K Y) :
    evalSeries (-p) f = -evalSeries p f := by
  have h := evalSeries_smul (-1 : K) p f
  rwa [neg_one_smul, neg_one_smul] at h

/-- A constant term of a power series `a` does not contribute to the class of
`a(x) + a(y) - a(x + y)` in `tr_2`: the map `tr` kills the constants. -/
theorem tr.mk_evalSeries_add_C (a : PowerSeries K) (c : K) :
    tr.mk (evalSeries (a + PowerSeries.C c) (gen 0) + evalSeries (a + PowerSeries.C c) (gen 1) -
        evalSeries (a + PowerSeries.C c) (gen 0 + gen 1) : Ass K (Fin 2)) =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (gen 0 + gen 1)) := by
  have e : ∀ f : Ass K (Fin 2), evalSeries (a + PowerSeries.C c) f =
      evalSeries a f + c • (1 : Ass K (Fin 2)) := by
    intro f
    rw [evalSeries_add, evalSeries_C, Algebra.algebraMap_eq_smul_one]
  rw [e, e, e, ← sub_eq_zero, ← map_sub]
  have e2 : evalSeries a (gen 0) + c • (1 : Ass K (Fin 2)) + (evalSeries a (gen 1) + c • 1) -
      (evalSeries a (gen 0 + gen 1) + c • 1) -
      (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (gen 0 + gen 1)) =
        c • (1 : Ass K (Fin 2)) := by
    abel
  rw [e2, map_smul, tr.mk_one, smul_zero]

variable [CharZero K]

/-- The Jacobian cocycle of the inverse: `j(F⁻¹) = -F⁻¹ · j(F)` for `F = exp u`. -/
theorem jac_neg_of_mem_tder {n : ℕ} {u : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n) :
    jac (-u) = -tr.map (tanExp (-u)) (jac u) := by
  have h := jac_of_tanExp_eq_mul (a := -u) (b := u) (c := 0) ((tder K n).neg_mem hu) hu
    ((tder K n).zero_mem)
    (by rw [tanExp_zero, tanExp_neg_mul_tanExp])
  rw [jac_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The image of the class of `a(x) + a(y) - a(c)` in `tr_2` under a tangential automorphism
that sends `c` to `s`: the class of `a(x) + a(y) - a(s)`. -/
theorem tr_map_tanExp_mk_duflo {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2)
    (a : PowerSeries K) {c s : Ass K (Fin 2)} (hc : coeff [] c = 0) (hcs : tanExp v c = s) :
    tr.map (tanExp v) (tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a c)) =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a s) := by
  have e : tanExp v (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a c) =
      tanExp v (evalSeries a (gen 0)) + tanExp v (evalSeries a (gen 1)) - evalSeries a s := by
    rw [map_sub, map_add, map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_tanExp v) a hc,
      hcs]
  rw [tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp v), e, map_sub tr.mk,
    map_add tr.mk, tr.mk_tanExp_evalSeries_gen hv a 0, tr.mk_tanExp_evalSeries_gen hv a 1,
    ← map_add tr.mk, ← map_sub tr.mk]

/-! ### From the pair to a solution of the Kashiwara–Vergne problem -/

/-- If `F = exp u` sends the Campbell–Hausdorff series of `x`, `y` to `x + y`, then its inverse
sends `x + y` to the Campbell–Hausdorff series. -/
theorem tanExp_neg_add_eq_ch {u : Fin 2 → Ass K (Fin 2)}
    (hch : tanExp u (ch (gen 0) (gen 1)) = gen 0 + gen 1) :
    tanExp (-u) (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  rw [← hch]
  exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _

/-- If `F = exp u` is a tangential automorphism with `F(ch(x, y)) = x + y` and
`j(F) = tr (a(x) + a(y) - a(x + y))`, then `j(F⁻¹) = tr (b(x) + b(y) - b(ch(x, y)))` for
`b = -a`. -/
theorem jac_neg_eq_mk_of_apply_ch {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    {a : PowerSeries K} (hch : tanExp u (ch (gen 0) (gen 1)) = gen 0 + gen 1)
    (hj : jac u = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (gen 0 + gen 1))) :
    jac (-u) = tr.mk (evalSeries (-a) (gen 0) + evalSeries (-a) (gen 1) -
      evalSeries (-a) (ch (gen 0) (gen 1))) := by
  have h0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hs : coeff [] (gen 0 + gen 1 : Ass K (Fin 2)) = 0 := by rw [map_add, h0, h1, add_zero]
  rw [jac_neg_of_mem_tder hu, hj,
    tr_map_tanExp_mk_duflo ((tder K 2).neg_mem hu) a hs (tanExp_neg_add_eq_ch hch),
    evalSeries_neg, evalSeries_neg, evalSeries_neg, ← map_neg tr.mk]
  congr 1
  abel

/-! ### The pair of a Drinfel'd series -/

/-- The Jacobian cocycle of `e^{α t} F⁻¹`, for a tangential automorphism `F = exp u` with
`F(x + y) = ch(x, y)` and `j(F) = tr (b(x) + b(y) - b(ch(x, y)))`: it is the class of
`a(x) + a(y) - a(x + y)` for `a = -b`. -/
theorem jac_bch_smul_t_neg {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) {b : PowerSeries K}
    (hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1))
    (hj : jac u = tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (ch (gen 0) (gen 1)))) (α : K) :
    jac (bch (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (-u)) =
      tr.mk (evalSeries (-b) (gen 0) + evalSeries (-b) (gen 1) -
        evalSeries (-b) (gen 0 + gen 1)) := by
  have h0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hs : coeff [] (gen 0 + gen 1 : Ass K (Fin 2)) = 0 := by rw [map_add, h0, h1, add_zero]
  have hnu : -u ∈ tder K 2 := (tder K 2).neg_mem hu
  have ht : α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 :=
    (tder K 2).smul_mem α tTuple_mem_tder
  have hEw : tanExp (bch (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (-u)) =
      tanExp (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) * tanExp (-u) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 ht) (tder_le_tupleDegGE_one 2 hnu)
  have hGch : tanExp (-u) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [← hkv]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  have hts : tanExp (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (gen 0 + gen 1) =
      gen 0 + gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_smul, LinearMap.smul_apply, tupleDer_t_apply, sub_self, smul_zero]
  have hjt : jac (α • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) = 0 := jac_smul_tTuple α
  rw [jac_of_tanExp_eq_mul ht hnu (bch_mem_tder ht hnu) hEw, hjt, zero_add,
    jac_neg_of_mem_tder hu, hj, tr_map_tanExp_mk_duflo hnu b (coeff_nil_ch _ _) hGch, map_neg,
    tr_map_tanExp_mk_duflo ht b hs hts, evalSeries_neg, evalSeries_neg, evalSeries_neg,
    ← map_neg tr.mk]
  congr 1
  abel

/-- **The theorem of Alekseev, Enriquez and Torossian.** For a Drinfeld associator `Ψ` with
parameter `1` put `z = -(x + y)`, `g₁ = Ψ(x, z)` and `g₂ = e^{z / 2} Ψ(y, z)`. There are a
tangential derivation `w` and a power series `a` in `s² K[[s]]` such that `F = exp w` sends `x`
to `g₁ x g₁⁻¹`, `y` to `g₂ y g₂⁻¹` and the Campbell–Hausdorff series of `x`, `y` to `x + y`,
and `j(F) = tr (a(x) + a(y) - a(x + y))`. -/
theorem exists_tder_conj_of_isDrinfeldAssociator_one {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator (1 : K) Ψ) :
    ∃ (w : Fin 2 → Ass K (Fin 2)) (a : PowerSeries K), w ∈ tder K 2 ∧
      tanExp w (gen 0) = subst ![gen 0, -(gen 0 + gen 1)] Ψ * gen 0 *
        Ring.inverse (subst ![gen 0, -(gen 0 + gen 1)] Ψ) ∧
      tanExp w (gen 1) = GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Ψ * gen 1 *
        Ring.inverse (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Ψ) ∧
      tanExp w (ch (gen 0) (gen 1)) = gen 0 + gen 1 ∧
      PowerSeries.X ^ 2 ∣ a ∧
      jac w = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
        evalSeries a (gen 0 + gen 1)) := by
  have h0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have h1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hz : coeff [] (-(gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    rw [map_neg, map_add, h0, h1, add_zero, neg_zero]
  -- the associator of Alekseev and Torossian and its solution
  have hΦ := isDrinfeldAssociator_subst_swap_smul (one_ne_zero (α := K)) h
  have hswap : (![(1 : K)⁻¹ • gen 1, (1 : K)⁻¹ • gen 0] : Fin 2 → Ass K (Fin 2)) =
      ![gen 1, gen 0] := by
    rw [inv_one, one_smul, one_smul]
  rw [hswap] at hΦ
  obtain ⟨u, b, hsol, hduf, hx, hy⟩ := exists_solution_conj_of_isDrinfeldAssociator _ hΦ
  have hu := u.2
  have hkv := hsol.1
  obtain ⟨hb, hj⟩ := hduf
  generalize (u : Fin 2 → Ass K (Fin 2)) = v at hu hkv hj hx hy
  have hnv : -v ∈ tder K 2 := (tder K 2).neg_mem hu
  have ht : (1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 :=
    (tder K 2).smul_mem _ tTuple_mem_tder
  have hEw : tanExp (bch ((1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) (-v)) =
      tanExp ((1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) * tanExp (-v) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 ht) (tder_le_tupleDegGE_one 2 hnv)
  have hGch : tanExp (-v) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [← hkv]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp v) _
  have hts : tanExp ((1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)))
      (gen 0 + gen 1) = gen 0 + gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_smul, LinearMap.smul_apply, tupleDer_t_apply, sub_self, smul_zero]
  -- the conjugating series in terms of `Ψ`
  have s0 : (subst ![-(gen 0 + gen 1), gen 0] (gen 0 : Ass K (Fin 2)) : Ass K (Fin 2)) =
      -(gen 0 + gen 1) := subst_gen_of_coeff_nil (b := ![-(gen 0 + gen 1), gen 0]) (x := 0) hz
  have s1 : (subst ![-(gen 0 + gen 1), gen 0] (gen 1 : Ass K (Fin 2)) : Ass K (Fin 2)) =
      gen 0 := subst_gen_of_coeff_nil (b := ![-(gen 0 + gen 1), gen 0]) (x := 1) h0
  have r0 : (subst ![-(gen 0 + gen 1), gen 1] (gen 0 : Ass K (Fin 2)) : Ass K (Fin 2)) =
      -(gen 0 + gen 1) := subst_gen_of_coeff_nil (b := ![-(gen 0 + gen 1), gen 1]) (x := 0) hz
  have r1 : (subst ![-(gen 0 + gen 1), gen 1] (gen 1 : Ass K (Fin 2)) : Ass K (Fin 2)) =
      gen 1 := subst_gen_of_coeff_nil (b := ![-(gen 0 + gen 1), gen 1]) (x := 1) h1
  rw [subst_pair_subst_pair _ h1 h0, s0, s1] at hx
  rw [subst_pair_subst_pair _ h1 h0, r0, r1] at hy
  have hΨ : coeff [] Ψ = 1 := by
    rw [← coeff_nil_subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) Ψ]
    exact hΦ.1.1
  have hg₁ : coeff [] (subst ![gen 0, -(gen 0 + gen 1)] Ψ : Ass K (Fin 2)) = 1 := by
    rw [coeff_nil_subst, hΨ]
  have hg₂ : coeff [] (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
      subst ![gen 1, -(gen 0 + gen 1)] Ψ : Ass K (Fin 2)) = 1 :=
    coeff_nil_exp_mul _ (by rw [coeff_nil_subst, hΨ])
  refine ⟨_, -b, bch_mem_tder ht hnv, ?_, ?_, ?_, dvd_neg.mpr hb,
    jac_bch_smul_t_neg hu hkv hj _⟩
  · rw [hEw, Module.End.mul_apply]
    exact eq_mul_mul_ringInverse hg₁ hx
  · rw [hEw, Module.End.mul_apply]
    exact eq_mul_mul_ringInverse hg₂ hy
  · rw [hEw, Module.End.mul_apply, hGch, hts]

/-- A tangential derivation is determined by the values of its automorphism at the letters. -/
theorem eq_of_tanExp_gen_eq {n : ℕ} {u u' : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n)
    (hu' : u' ∈ tder K n) (h : ∀ i, tanExp u (gen i) = tanExp u' (gen i)) : u = u' :=
  tanExp_injOn_tder hu hu'
    ((isFilteredAlgHom_tanExp u).ext_gen (isFilteredAlgHom_tanExp u') h)

/-- **From the pair of a Drinfel'd series to a solution of the Kashiwara–Vergne problem.** Let
`Ψ` be a Drinfeld associator with parameter `1`, `z = -(x + y)`, `g₁ = Ψ(x, z)` and
`g₂ = e^{z / 2} Ψ(y, z)`. If `F = exp u` sends `x` to `g₁ x g₁⁻¹` and `y` to `g₂ y g₂⁻¹`, and
`j(F) = tr (a(x) + a(y) - a(x + y))`, then `F` sends the Campbell–Hausdorff series of `x`, `y`
to `x + y`, its inverse sends `x + y` to the Campbell–Hausdorff series, and the Duflo function
of the inverse is `-a` without its terms of degree `0` and `1`. -/
theorem isDufloFunction_neg_of_conj {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator (1 : K) Ψ) {u : tder K 2}
    (hx : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0) =
      subst ![gen 0, -(gen 0 + gen 1)] Ψ * gen 0 *
        Ring.inverse (subst ![gen 0, -(gen 0 + gen 1)] Ψ))
    (hy : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 1) =
      GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Ψ * gen 1 *
        Ring.inverse (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Ψ))
    {a : PowerSeries K}
    (hj : jac (u : Fin 2 → Ass K (Fin 2)) =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (gen 0 + gen 1))) :
    tanExp (u : Fin 2 → Ass K (Fin 2)) (ch (gen 0) (gen 1)) = gen 0 + gen 1 ∧
      tanExp ((-u : tder K 2) : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1) ∧
      IsDufloFunction (-u) (-(a - PowerSeries.C (PowerSeries.coeff 0 a) -
        PowerSeries.coeff 1 a • PowerSeries.X)) := by
  obtain ⟨w, -, hw, hwx, hwy, hwch, -, -⟩ := exists_tder_conj_of_isDrinfeldAssociator_one h
  have huw : (u : Fin 2 → Ass K (Fin 2)) = w := by
    refine eq_of_tanExp_gen_eq u.2 hw fun i => ?_
    fin_cases i
    · exact hx.trans hwx.symm
    · exact hy.trans hwy.symm
  have hch : tanExp (u : Fin 2 → Ass K (Fin 2)) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [huw, hwch]
  have e : -(a - PowerSeries.C (PowerSeries.coeff 0 a) - PowerSeries.coeff 1 a • PowerSeries.X) =
      -a - PowerSeries.C (PowerSeries.coeff 0 (-a)) -
        PowerSeries.coeff 1 (-a) • PowerSeries.X := by
    rw [map_neg, map_neg, map_neg, neg_smul]
    abel
  refine ⟨hch, ?_, ?_, ?_⟩
  · rw [Submodule.coe_neg]
    exact tanExp_neg_add_eq_ch hch
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp
    · simp [PowerSeries.coeff_X]
  · rw [Submodule.coe_neg, e, tr.mk_duflo_sub_terms]
    exact jac_neg_eq_mk_of_apply_ch u.2 hch hj

/-- The series `a` of the pair of a Drinfel'd series has the coefficient `-1 / 48` of `s ^ 2`:
the Duflo function of a solution of the Kashiwara–Vergne problem starts with `s ^ 2 / 48`. -/
theorem coeff_two_of_conj {Ψ : Ass K (Fin 2)} (h : Associator.IsDrinfeldAssociator (1 : K) Ψ)
    {u : tder K 2}
    (hx : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0) =
      subst ![gen 0, -(gen 0 + gen 1)] Ψ * gen 0 *
        Ring.inverse (subst ![gen 0, -(gen 0 + gen 1)] Ψ))
    (hy : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 1) =
      GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Ψ * gen 1 *
        Ring.inverse (GradedCompletion.exp (-(1 / 2 : K) • (gen 0 + gen 1)) *
          subst ![gen 1, -(gen 0 + gen 1)] Ψ))
    {a : PowerSeries K}
    (hj : jac (u : Fin 2 → Ass K (Fin 2)) =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (gen 0 + gen 1))) :
    PowerSeries.coeff 2 a = -1 / 48 := by
  obtain ⟨-, h2, h3⟩ := isDufloFunction_neg_of_conj h hx hy hj
  have h4 := coeff_two_of_isDufloFunction h2 h3
  rw [map_neg, map_sub, map_sub, map_smul, PowerSeries.coeff_X, if_neg (by norm_num),
    PowerSeries.coeff_C, if_neg (by norm_num), smul_zero, sub_zero, sub_zero] at h4
  linear_combination -h4

end KV
