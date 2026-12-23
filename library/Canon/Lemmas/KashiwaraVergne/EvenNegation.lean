import Canon.Lemmas.KashiwaraVergne.AssociatorConjugator
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KashiwaraVergne.Tder

/-!
# The change of sign of the variables

The substitution `x_k ↦ -x_k` of noncommutative formal series multiplies the terms of degree `d`
by `(-1) ^ d`. It carries the tangential derivation of a tuple `u` to that of the tuple of the
substituted series, and so it commutes with `exp`, with the divergence and with the cocycle `j`.

## Main results

* `KV.Ass.coeff_subst_neg_gen`: the coefficient of a word changes by the parity of its length.
* `KV.ch_neg_neg`: `ch(-b, -a) = -ch(a, b)`.
* `KV.tanExp_negTuple`, `KV.jac_negTuple`: the tuple with the variables negated has the
  conjugated tangential automorphism and the substituted cocycle.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] {n : ℕ}

variable (K n) in
/-- The negated variables `-x_k`, to be substituted for the variables `x_k`. -/
noncomputable def negGen : Fin n → Ass K (Fin n) := fun k => -gen k

/-- The negated variable at `k`. -/
theorem negGen_apply (k : Fin n) : negGen K n k = -gen k := rfl

/-- The negated generators have no constant term. -/
theorem coeff_nil_neg_gen (k : Fin n) : coeff [] (negGen K n k) = 0 := by
  simp [negGen, coeff_gen]

/-- The product of the negated generators along a word. -/
theorem Ass.prod_map_neg_gen (u : List (Fin n)) :
    (u.map (negGen K n)).prod =
      ((-1 : K) ^ u.length) • (u.map gen).prod := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      negGen_apply, pow_succ, neg_mul (α := Ass K (Fin n))]
    simp

/-- Negating the variables changes the coefficient of a word by the parity of its length. -/
theorem Ass.coeff_subst_neg_gen (f : Ass K (Fin n)) (v : List (Fin n)) :
    coeff v (subst (negGen K n) f) = (-1 : K) ^ v.length * coeff v f := by
  obtain ⟨a, ha⟩ := exists_sub_lift_gen_mem_degreeGE f (v.length + 1)
  have h1 : coeff v (subst (negGen K n) f) =
      coeff v (subst (negGen K n) (FreeAlgebra.lift K gen a)) := by
    refine coeff_eq_of_sub_mem_degreeGE (N := v.length + 1) ?_ (Nat.lt_succ_self _)
    rw [← map_sub]
    exact subst_mem_degreeGE _ ha
  rw [h1, coeff_eq_of_sub_mem_degreeGE ha (Nat.lt_succ_self _)]
  have e : (coeff v ∘ₗ subst (negGen K n)) ∘ₗ
      (FreeAlgebra.lift K (gen : Fin n → Ass K (Fin n))).toLinearMap =
      (-1 : K) ^ v.length •
        (coeff v ∘ₗ (FreeAlgebra.lift K (gen : Fin n → Ass K (Fin n))).toLinearMap) := by
    refine (basisFreeMonoid K (Fin n)).ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]
    rw [lift_basisFreeMonoid, subst_prod_map_gen coeff_nil_neg_gen, prod_map_neg_gen, map_smul,
      coeff_prod_map_gen]
    split_ifs with h
    · rw [h]
    · simp
  exact LinearMap.congr_fun e a

/-- The derivative with respect to a letter anticommutes with negating the variables. -/
theorem Ass.partialDeriv_subst_neg_gen (k : Fin n) (f : Ass K (Fin n)) :
    partialDeriv k (subst (negGen K n) f) = -subst (negGen K n) (partialDeriv k f) := by
  refine Ass.ext fun w => ?_
  rw [map_neg, coeff_subst_neg_gen, coeff_partialDeriv, coeff_subst_neg_gen, coeff_partialDeriv,
    List.length_append, List.length_singleton, pow_succ]
  ring

/-- The tuple of a tangential derivation with all the variables negated. -/
noncomputable def negTuple (u : Fin n → Ass K (Fin n)) : Fin n → Ass K (Fin n) :=
  fun k => subst (negGen K n) (u k)

/-- Negating the variables carries the tangential derivation of `u` to that of `negTuple u`. -/
theorem tupleDer_negTuple (u : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) :
    tupleDer (negTuple u) (subst (negGen K n) f) =
      subst (negGen K n) (tupleDer u f) := by
  have key : tupleDer (negTuple u) ∘ₗ subst (negGen K n) =
      subst (negGen K n) ∘ₗ tupleDer u := by
    refine linearMap_ext_of_lift_gen ?_ ?_ fun a => ?_
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact tupleDer_mem_degreeGE _ (subst_mem_degreeGE _ hg)
    · intro k g hg
      rw [LinearMap.comp_apply]
      exact subst_mem_degreeGE _ (tupleDer_mem_degreeGE _ hg)
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply,
        LinearMap.comp_apply, map_smul, map_smul, map_smul, map_smul, subst_one, tupleDer_one,
        tupleDer_one, map_zero]
    | grade1 l =>
      simp only [FreeAlgebra.lift_ι_apply, LinearMap.comp_apply]
      rw [subst_gen_of_coeff_nil (coeff_nil_neg_gen l), negGen_apply, map_neg, tupleDer_gen,
        tupleDer_gen, map_sub, subst_mul, subst_mul, subst_gen_of_coeff_nil (coeff_nil_neg_gen l),
        negGen_apply, negTuple]
      rw [neg_mul (α := Ass K (Fin n)), mul_neg (α := Ass K (Fin n))]
      abel
    | mul a b ha hb =>
      simp only [LinearMap.comp_apply, map_mul] at ha hb ⊢
      rw [subst_mul, tupleDer_mul, ha, hb, tupleDer_mul, map_add, subst_mul, subst_mul]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  exact LinearMap.congr_fun key f

/-- Negating the variables carries the tangential automorphism of `u` to that of
`negTuple u`. -/
theorem tanExp_negTuple (u : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) :
    tanExp (negTuple u) (subst (negGen K n) f) = subst (negGen K n) (tanExp u f) := by
  have hpow : ∀ k : ℕ, (tupleDer (negTuple u) ^ k) (subst (negGen K n) f) =
      subst (negGen K n) ((tupleDer u ^ k) f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, tupleDer_negTuple, pow_succ', Module.End.mul_apply]
  refine Ass.ext fun w => ?_
  rw [coeff_tanExp, coeff_subst_neg_gen, coeff_tanExp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow, coeff_subst_neg_gen]
  ring

/-- Negating the variables keeps the space of tangential derivations. -/
theorem negTuple_mem_tder {u : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n) :
    negTuple u ∈ tder K n := by
  rw [mem_tder_iff] at hu ⊢
  refine fun k => ⟨subst_mem_lie (fun l => ?_) (hu k).1, ?_⟩
  · exact neg_mem (gen_mem_lie l)
  · rw [negTuple, coeff_subst_neg_gen, (hu k).2, mul_zero]

variable [CharZero K]

/-- `ch(-b, -a) = -ch(a, b)`: the inverse of `exp a exp b` is `exp (-b) exp (-a)`. -/
theorem ch_neg_neg {X : Type*} {a b : Ass K X} (ha : coeff [] a = 0) (hb : coeff [] b = 0) :
    ch (-b) (-a) = -ch a b := by
  symm
  refine eq_ch_of_exp_eq (by rw [map_neg, coeff_nil_ch, neg_zero]) ?_
  refine left_inv_eq_right_inv (a := GradedCompletion.exp a * GradedCompletion.exp b) ?_ ?_
  · rw [← exp_ch]
    exact exp_neg_mul_exp (coeff_nil_ch a b)
  · rw [mul_assoc, ← mul_assoc (GradedCompletion.exp b), exp_mul_exp_neg hb, one_mul,
      exp_mul_exp_neg ha]

/-- The cocycle `j` of `negTuple u` is that of `u` with the variables negated. -/
theorem jac_negTuple (u : Fin n → Ass K (Fin n)) :
    jac (negTuple u) = tr.map (subst (negGen K n)) (jac u) := by
  have hD : ∑ k, gen k * partialDeriv k (negTuple u k) =
      subst (negGen K n) (∑ k, gen k * partialDeriv k (u k)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [negTuple, partialDeriv_subst_neg_gen, subst_mul,
      subst_gen_of_coeff_nil (coeff_nil_neg_gen k), negGen_apply, mul_neg (α := Ass K (Fin n)),
      neg_mul (α := Ass K (Fin n))]
  have hpow : ∀ (k : ℕ) (f : Ass K (Fin n)),
      (tupleDer (negTuple u) ^ k) (subst (negGen K n) f) =
        subst (negGen K n) ((tupleDer u ^ k) f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f
      rw [pow_succ', Module.End.mul_apply, ih, tupleDer_negTuple, pow_succ', Module.End.mul_apply]
  rw [jac, jac, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_subst _), hD]
  congr 1
  refine Ass.ext fun w => ?_
  rw [coeff_sum, coeff_subst_neg_gen, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow, map_smul, map_smul, coeff_subst_neg_gen, smul_eq_mul, smul_eq_mul]
  ring

end KV
