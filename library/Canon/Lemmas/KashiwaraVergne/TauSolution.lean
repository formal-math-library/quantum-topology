import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.TauTuple

/-!
# The involution `τ` and the Jacobian cocycle

For a tangential automorphism `F = exp u` in two variables, Alekseev and Torossian put
`τ(F) = R F^{2,1} e^{-t/2}` (Proposition 8.4). This file proves the second half of that
proposition: if `j(F) = tr (a(x) + a(y) - a(ch(x, y)))` for a power series `a`, then `τ(F)` has
the same Jacobian cocycle (`KV.jac_tauTuple`). The proof is the source's: `j` is a cocycle,
`j(R) = j(e^{-t/2}) = 0`, `j(F^{2,1})` is `j(F)` with `x` and `y` exchanged, and `R` sends
`ch(y, x)` to `ch(x, y)`, fixes `y` and conjugates `x`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- The automorphism `R = exp r`, `r = (y, 0)`, has the Jacobian cocycle `0`. -/
theorem jac_rTuple : jac (rTuple K) = 0 := by
  refine (jac_eq_zero_iff fun k => ?_).2 ?_
  · fin_cases k <;> simp [rTuple, coeff_gen]
  · rw [div_apply, Fin.sum_univ_two]
    simp [rTuple, partialDeriv_gen]

/-- The automorphism `e^{c t}`, `t = (y, x)`, has the Jacobian cocycle `0`. -/
theorem jac_smul_tTuple (c : K) : jac (c • tTuple K) = 0 := by
  refine (jac_eq_zero_iff fun k => ?_).2 ?_
  · fin_cases k <;> simp [tTuple, coeff_gen]
  · have ht : tTuple K = infBraid K 2 0 1 := by
      funext k
      fin_cases k <;> simp [tTuple, infBraid]
    rw [map_smul, ht, div_infBraid (by decide), smul_zero]

omit [CharZero K] in
/-- A filtered algebra map commutes with the evaluation of a power series at a series without
constant term. -/
private theorem map_evalSeries {X Y : Type*} {T : Ass K X →ₗ[K] Ass K Y}
    (hT : IsFilteredAlgHom T) (p : PowerSeries K) {f : Ass K X} (hf : coeff [] f = 0) :
    T (evalSeries p f) = evalSeries p (T f) := by
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 : evalSeries p f - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • f ^ k ∈
      degreeGE (gradedPart K X) N :=
    sum_sub_partial_mem_degreeGE (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE hf d)) N
  have h2 : evalSeries p (T f) - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • T f ^ k ∈
      degreeGE (gradedPart K Y) N :=
    sum_sub_partial_mem_degreeGE
      (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE (hT.coeff_nil hf) d)) N
  have h3 := hT.2.2 N _ h1
  rw [map_sub, map_sum] at h3
  simp only [map_smul, hT.map_pow] at h3
  have h4 := Submodule.sub_mem _ h3 h2
  rwa [sub_sub_sub_cancel_right] at h4

/-- **Proposition 8.4 of Alekseev–Torossian, the Jacobian cocycle.** If the tangential
automorphism `F = exp u` has `j(F) = tr (a(x) + a(y) - a(ch(x, y)))` for a power series `a`,
then so has `τ(F) = R F^{2,1} e^{-t/2}`, the tangential automorphism of `KV.tauTuple u`:
`j(τ(F)) = R · j(F^{2,1}) = j(F)`. -/
theorem jac_tauTuple {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) (a : PowerSeries K)
    (ha : jac u = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1)))) :
    jac (tauTuple u) = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1))) := by
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hr : rTuple K ∈ tder K 2 := rTuple_mem_tder
  have hu' : ins ![some 1, some 0] u ∈ tder K 2 := ins_mem_tder _ hu
  have ht : -(1 / 2 : K) • tTuple K ∈ tder K 2 := Submodule.smul_mem _ _ tTuple_mem_tder
  have hb : bch (rTuple K) (ins ![some 1, some 0] u) ∈ tder K 2 := bch_mem_tder hr hu'
  have hE1 : tanExp (bch (rTuple K) (ins ![some 1, some 0] u)) =
      tanExp (rTuple K) * tanExp (ins ![some 1, some 0] u) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hr) (tder_le_tupleDegGE_one 2 hu')
  have hE2 : tanExp (tauTuple u) =
      tanExp (bch (rTuple K) (ins ![some 1, some 0] u)) * tanExp (-(1 / 2 : K) • tTuple K) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hb) (tder_le_tupleDegGE_one 2 ht)
  -- the exchange of the variables on the three terms
  have hS : ∀ k : Fin 2, (subst ![gen 1, gen 0] (gen k : Ass K (Fin 2)) : Ass K (Fin 2)) =
      ![gen 1, gen 0] k := fun k =>
    subst_gen_of_coeff_nil (by fin_cases k <;> simp [coeff_gen])
  have hSch : (subst ![gen 1, gen 0] (ch (gen 0) (gen 1) : Ass K (Fin 2)) : Ass K (Fin 2)) =
      ch (gen 1) (gen 0) := by
    rw [(isFilteredAlgHom_subst _).map_ch hx hy, hS 0, hS 1]
    rfl
  -- the automorphism `R` on the three terms
  have hRy : tanExp (rTuple K) (gen 1 : Ass K (Fin 2)) = gen 1 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    simp [rTuple, tupleDer_gen]
  have hRch : tanExp (rTuple K) (ch (gen 1) (gen 0) : Ass K (Fin 2)) = ch (gen 0) (gen 1) :=
    tanExp_r_ch
  rw [jac_of_tanExp_eq_mul hb ht (tauTuple_mem_tder hu) hE2, jac_smul_tTuple, map_zero, add_zero,
    jac_of_tanExp_eq_mul hr hu' hb hE1, jac_rTuple, zero_add, jac_ins, strandSum_one_zero, ha,
    tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_subst _),
    tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp _)]
  simp only [map_sub, map_add, map_evalSeries (isFilteredAlgHom_subst _) a hx,
    map_evalSeries (isFilteredAlgHom_subst _) a hy,
    map_evalSeries (isFilteredAlgHom_subst _) a (coeff_nil_ch _ _), hS, hSch,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    map_evalSeries (isFilteredAlgHom_tanExp _) a hy,
    map_evalSeries (isFilteredAlgHom_tanExp _) a (coeff_nil_ch _ _), hRy, hRch,
    tr.mk_tanExp_evalSeries_gen hr a 0]
  abel

end KV
