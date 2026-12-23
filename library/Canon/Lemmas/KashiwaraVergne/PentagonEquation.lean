import Canon.Lemmas.KashiwaraVergne.PentagonDegree
import Canon.Lemmas.KashiwaraVergne.SolutionOfPentagon
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration
import Canon.Lemmas.KashiwaraVergne.TorsorStep

/-!
# The pentagon equation of `Φ_F`

Proposition 7.1 of Alekseev and Torossian. Let `F = exp u` be a tangential automorphism in two
variables with `F (x + y) = ch(x, y)`. Its pentagon solution
`Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` is the exponential `exp φ` of a tangential
derivation `φ` in three variables (`KV.tanExp_pentTuple`), and

* `KV.pentagonSolution_apply_sum`: `Φ_F` fixes `x + y + z`;
* `KV.tupleDer_sum_eq_zero_of_tanExp_eq_pentagonSolution`: `φ` kills `x + y + z`;
* `KV.pentagon_of_tanExp_eq_pentagonSolution`: `Φ_F` satisfies the pentagon equation
  `Φ^{12,3,4} Φ^{1,2,34} = Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}`;
* `KV.jac_eq_zero_of_isSolution`: `j(Φ_F) = 0` when `F` solves the generalized
  Kashiwara–Vergne problem.

The pentagon equation holds up to every degree by `KV.raisesDegreeBy_pentagon`, applied to `φ`
and itself. The cocycle `j(Φ_F)` is computed by `KV.map_tanExp_jac_eq_mk_chDeltaTwo`: its image
under `F^{1,2} F^{12,3}` is the Campbell–Hausdorff differential of `j(F)`, which vanishes for
the class of `a(x) + a(y) - a(ch(x, y))`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] {n : ℕ}

/-- A series fixed by the tangential automorphism `exp u` is killed by the tangential
derivation `u`. -/
theorem tupleDer_apply_eq_zero_of_tanExp_apply_eq (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    (h : tanExp a f = f) : tupleDer a f = 0 := by
  have key : ∀ m, tupleDer a f ∈ degreeGE (gradedPart K (Fin n)) m := by
    intro m
    induction m with
    | zero =>
      rw [degreeGE_zero]
      exact Submodule.mem_top
    | succ m ih =>
      rw [mem_degreeGE_iff_coeff]
      intro w hw
      rcases Nat.eq_zero_or_pos w.length with h0 | h0
      · have hf0 : f ∈ degreeGE (gradedPart K (Fin n)) 0 := by
          rw [degreeGE_zero]
          exact Submodule.mem_top
        exact (mem_degreeGE_iff_coeff.mp (tupleDer_mem_degreeGE_succ a hf0)) w (by omega)
      · have h1 := congrArg (coeff w) h
        rw [coeff_tanExp, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ w.length + 1 by omega),
          Finset.sum_eq_zero (s := Finset.Ico 2 (w.length + 1)) fun k hk => ?_] at h1
        · simpa [Finset.sum_range_succ] using h1
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Ico.mp hk).1; omega⟩
          rw [pow_succ, Module.End.mul_apply,
            (mem_degreeGE_iff_coeff.mp (tupleDer_pow_mem_degreeGE a j ih)) w
              (by have := (Finset.mem_Ico.mp hk).1; omega), mul_zero]
  refine eq_of_forall_sub_mem_degreeGE fun m => ?_
  rw [sub_zero]
  exact key m

variable [CharZero K]

/-- Proposition 7.1 of Alekseev–Torossian, first step: if `F = exp u` satisfies
`F (x + y) = ch(x, y)`, then `Φ_F` fixes `x + y + z`. -/
theorem pentagonSolution_apply_sum (u : Fin 2 → Ass K (Fin 2))
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    pentagonSolution u (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 := by
  have hg2 : ∀ j : Fin 2, coeff [] (gen j : Ass K (Fin 2)) = 0 := fun j => by simp [coeff_gen]
  have hg3 : ∀ j : Fin 3, coeff [] (gen j : Ass K (Fin 3)) = 0 := fun j => by simp [coeff_gen]
  -- the four substitutions
  have b1 : strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 0 + gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have b2 : strandSum K (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) =
      ![gen 0, gen 1] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have b3 : strandSum K (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 1, gen 2] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have b4 : strandSum K (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) =
      ![gen 0, gen 1 + gen 2] := by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  -- the value of `F^s` on the image of `x + y`
  have key : ∀ s : Fin 3 → Option (Fin 2),
      tanExp (ins s u) (strandSum K s 0 + strandSum K s 1) =
        ch (strandSum K s 0) (strandSum K s 1) := by
    intro s
    have h := tanExp_ins_subst s u (gen 0 + gen 1)
    rw [hF, (isFilteredAlgHom_subst _).map_ch (hg2 0) (hg2 1), map_add,
      subst_gen_of_coeff_nil (coeff_nil_strandSum s 0),
      subst_gen_of_coeff_nil (coeff_nil_strandSum s 1)] at h
    exact h
  have k1 := key ![some 0, some 0, some 1]
  have k2 := key ![some 0, some 1, none]
  have k3 := key ![none, some 0, some 1]
  have k4 := key ![some 0, some 1, some 1]
  rw [b1] at k1
  rw [b2] at k2
  rw [b3] at k3
  rw [b4] at k4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k1 k2 k3 k4
  have h30 : tanExp (ins ![none, some 0, some 1] u) (gen 0 : Ass K (Fin 3)) = gen 0 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_gen, ins_apply_of_eq_none u (by rfl), mul_zero, zero_mul, sub_zero]
  have h22 : tanExp (-ins ![some 0, some 1, none] u) (gen 2 : Ass K (Fin 3)) = gen 2 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_gen, Pi.neg_apply, ins_apply_of_eq_none u (by rfl), neg_zero, mul_zero, zero_mul,
      sub_zero]
  have e4 : tanExp (ins ![some 0, some 1, some 1] u) (gen 0 + gen 1 + gen 2) =
      ch (gen 0) (gen 1 + gen 2) := by
    rw [add_assoc]
    exact k4
  have e3 : tanExp (ins ![none, some 0, some 1] u) (ch (gen 0) (gen 1 + gen 2)) =
      ch (ch (gen 0) (gen 1)) (gen 2) := by
    rw [(isFilteredAlgHom_tanExp _).map_ch (hg3 0) (by simp [coeff_gen]), h30, k3, ch_assoc]
  have e2 : tanExp (-ins ![some 0, some 1, none] u) (ch (ch (gen 0) (gen 1)) (gen 2)) =
      ch (gen 0 + gen 1) (gen 2) := by
    rw [(isFilteredAlgHom_tanExp _).map_ch (coeff_nil_ch _ _) (hg3 2), h22, ← k2,
      ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply]
  have e1 : tanExp (-ins ![some 0, some 0, some 1] u) (ch (gen 0 + gen 1) (gen 2)) =
      gen 0 + gen 1 + gen 2 := by
    rw [← k1, ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply]
  unfold pentagonSolution
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, e4, e3, e2, e1]

/-- If `F = exp u` satisfies `F (x + y) = ch(x, y)` and `Φ_F = exp φ`, then the tangential
derivation `φ` kills `x + y + z`: it is special. -/
theorem tupleDer_sum_eq_zero_of_tanExp_eq_pentagonSolution {u : Fin 2 → Ass K (Fin 2)}
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) {φ : Fin 3 → Ass K (Fin 3)}
    (hφ : tanExp φ = pentagonSolution u) : tupleDer φ (gen 0 + gen 1 + gen 2) = 0 :=
  tupleDer_apply_eq_zero_of_tanExp_apply_eq φ (by rw [hφ, pentagonSolution_apply_sum u hF])

/-- **Proposition 7.1 of Alekseev–Torossian**, the pentagon equation: if `F = exp u`, for a
tangential derivation `u` in two variables, satisfies `F (x + y) = ch(x, y)`, and
`Φ_F = exp φ` for a tangential derivation `φ` in three variables, then
`Φ^{12,3,4} Φ^{1,2,34} = Φ^{1,2,3} Φ^{1,23,4} Φ^{2,3,4}`. -/
theorem pentagon_of_tanExp_eq_pentagonSolution {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) {φ : Fin 3 → Ass K (Fin 3)}
    (hφ : φ ∈ tder K 3) (hφu : tanExp φ = pentagonSolution u) :
    tanExp (ins ![some 0, some 0, some 1, some 2] φ) *
        tanExp (ins ![some 0, some 1, some 2, some 2] φ) =
      tanExp (ins ![some 0, some 1, some 2, none] φ) *
        tanExp (ins ![some 0, some 1, some 1, some 2] φ) *
        tanExp (ins ![none, some 0, some 1, some 2] φ) := by
  refine sub_eq_zero.mp (eq_zero_of_forall_raisesDegreeBy fun d => ?_)
  have h := raisesDegreeBy_pentagon hu hφ hφ hφu
    (tupleDer_sum_eq_zero_of_tanExp_eq_pentagonSolution hF hφu) (d := d + 1) (by omega)
    (by rw [sub_self]; exact Submodule.zero_mem _)
  exact h.mono (by omega)

/-- **Proposition 7.1 of Alekseev–Torossian**, the Jacobian cocycle: if `F = exp u` solves the
generalized Kashiwara–Vergne problem and `Φ_F = exp φ` for a tangential derivation `φ` in three
variables, then `j(Φ_F) = 0`. -/
theorem jac_eq_zero_of_isSolution {u : tder K 2} (hu : IsSolution u)
    {φ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3)
    (hφu : tanExp φ = pentagonSolution (u : Fin 2 → Ass K (Fin 2))) : jac φ = 0 := by
  have h0 := map_tanExp_jac_eq_mk_chDeltaTwo u.2 hφ hφu.symm hu.1
  rw [mk_chDeltaTwo_jacRep_of_isSolution hu] at h0
  obtain ⟨f, hf⟩ := tr.mk_surjective (jac φ)
  rw [← hf, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp _)] at h0
  have h1 := congrArg (tr.map (tanExp (-bch
    (ins ![some 0, some 1, none] (u : Fin 2 → Ass K (Fin 2)))
    (ins ![some 0, some 0, some 1] (u : Fin 2 → Ass K (Fin 2)))))) h0
  rw [tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp _), map_zero,
    ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply] at h1
  rw [← hf, h1]

end KV
