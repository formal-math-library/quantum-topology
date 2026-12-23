import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.SolutionExists
import Canon.Lemmas.KashiwaraVergne.TauTuple

/-!
# The twist equation and the involution `τ`

For a tangential automorphism `F = exp u` of the free Lie algebra on `x`, `y` with
`F (x + y) = ch(x, y)`, the *twist equation*

`e^{t/2} = (F^{2,1})⁻¹ A F`,  `A = exp (0, x)`, `t = (y, x)`,

holds exactly if `F` is fixed by the involution `τ(F) = R F^{2,1} e^{-t/2}` of Alekseev and
Torossian: the solutions of the twist equation are the symmetric solutions.

## Main results

* `KV.tanExp_eq_conj_of_inner`: a tangential automorphism whose derivation is the commutator
  with a series `h` is the conjugation by `e^{h}`.
* `KV.tanExp_r_eq_conj_comp`: `R = exp (y, 0)` is the automorphism `exp (0, -x)` followed by the
  conjugation by `e^{x} e^{y}`.
* `KV.twist_iff_tau_tanExp_eq`: the twist equation is equivalent to `τ(F) = F`.
* `KV.exists_isSolution_twist`: over every field of characteristic zero, a solution of the
  generalized Kashiwara–Vergne problem satisfies the twist equation.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- A tangential automorphism whose derivation `u` kills a series `h` without constant term and
sends every variable `x_k` to the commutator `[x_k, h]` is the conjugation
`f ↦ e^{-h} f e^{h}`. -/
theorem tanExp_eq_conj_of_inner {n : ℕ} (a : Fin n → Ass K (Fin n)) {h : Ass K (Fin n)}
    (hh : coeff [] h = 0) (hDh : tupleDer a h = 0)
    (hD : ∀ k, tupleDer a (gen k) = gen k * h - h * gen k) :
    tanExp a = LinearMap.mulLeft K (GradedCompletion.exp (-h)) ∘ₗ
      LinearMap.mulRight K (GradedCompletion.exp h) := by
  refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp a)
    (isFilteredAlgHom_conj (exp_neg_mul_exp hh) (exp_mul_exp_neg hh)) fun k => ?_
  rw [tanExp_apply_eq_conj a hh hDh (hD k), LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_assoc]

/-- `exp h * (exp (-h) * w) = w` for a series `h` without constant term. -/
private theorem exp_mul_exp_neg_mul {X : Type*} {h : Ass K X} (hh : coeff [] h = 0)
    (w : Ass K X) : GradedCompletion.exp h * (GradedCompletion.exp (-h) * w) = w := by
  rw [← mul_assoc, exp_mul_exp_neg hh, one_mul]

/-- `exp (-h) * (exp h * w) = w` for a series `h` without constant term. -/
private theorem exp_neg_mul_exp_mul {X : Type*} {h : Ass K X} (hh : coeff [] h = 0)
    (w : Ass K X) : GradedCompletion.exp (-h) * (GradedCompletion.exp h * w) = w := by
  rw [← mul_assoc, exp_neg_mul_exp hh, one_mul]

omit [CharZero K] in
/-- The two variables have no constant term. -/
private theorem coeff_nil_gen (k : Fin 2) : coeff [] (gen k : Ass K (Fin 2)) = 0 := by
  simp [coeff_gen]

/-- The automorphism `exp (0, -x)`, the inverse of `A = exp (0, x)`, is the conjugation
`f ↦ e^{x} f e^{-x}`. -/
theorem tanExp_neg_zero_gen_eq_conj :
    tanExp (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) =
      LinearMap.mulLeft K (GradedCompletion.exp (gen 0)) ∘ₗ
        LinearMap.mulRight K (GradedCompletion.exp (-gen 0)) := by
  have e0 : (gen 0 : Ass K (Fin 2)) * -gen 0 - -gen 0 * gen 0 = 0 := by
    rw [mul_neg (α := Ass K (Fin 2)), neg_mul (α := Ass K (Fin 2)), sub_self]
  have hD : ∀ k : Fin 2, tupleDer (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) (gen k) =
      gen k * -gen 0 - -gen 0 * gen k := by
    intro k
    rw [tupleDer_gen]
    fin_cases k
    · simp [e0]
    · simp
  have h := tanExp_eq_conj_of_inner (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) (h := -gen 0)
    (by rw [map_neg, coeff_nil_gen, neg_zero])
    (by rw [map_neg, hD 0, e0, neg_zero]) hD
  rwa [neg_neg] at h

/-- The automorphism `e^{ct}`, `t = (y, x)`, is the conjugation `f ↦ e^{-c(x+y)} f e^{c(x+y)}`. -/
theorem tanExp_smul_t_eq_conj (c : K) :
    tanExp (c • ![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) =
      LinearMap.mulLeft K (GradedCompletion.exp (-(c • (gen 0 + gen 1)))) ∘ₗ
        LinearMap.mulRight K (GradedCompletion.exp (c • (gen 0 + gen 1))) := by
  have hh : coeff [] (c • (gen 0 + gen 1) : Ass K (Fin 2)) = 0 := by
    rw [map_smul, map_add, coeff_nil_gen, coeff_nil_gen, add_zero, smul_zero]
  refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp _)
    (isFilteredAlgHom_conj (exp_neg_mul_exp hh) (exp_mul_exp_neg hh)) fun k => ?_
  refine (tanExp_smul_t_gen c k).trans ?_
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

/-- The automorphism `R = exp (y, 0)` is the automorphism `exp (0, -x)` followed by the
conjugation by `e^{x} e^{y}`. -/
theorem tanExp_r_eq_conj_comp :
    tanExp (![gen 1, 0] : Fin 2 → Ass K (Fin 2)) =
      (LinearMap.mulLeft K
          (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) : Ass K (Fin 2)) ∘ₗ
        LinearMap.mulRight K
          (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1) : Ass K (Fin 2))) ∘ₗ
      tanExp (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) := by
  have h0 := coeff_nil_gen (K := K) 0
  have h1 := coeff_nil_gen (K := K) 1
  have hC : IsFilteredAlgHom
      (LinearMap.mulLeft K
          (GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) : Ass K (Fin 2)) ∘ₗ
        LinearMap.mulRight K
          (GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1) : Ass K (Fin 2))) :=
    isFilteredAlgHom_conj
      (by rw [mul_assoc, exp_neg_mul_exp_mul h0, exp_neg_mul_exp h1])
      (by rw [mul_assoc, exp_mul_exp_neg_mul h1, exp_mul_exp_neg h0])
  refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp _)
    (hC.comp (isFilteredAlgHom_tanExp _)) fun k => ?_
  rw [tanExp_neg_zero_gen_eq_conj]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  fin_cases k
  · rw [Fin.zero_eta, tanExp_r_gen_zero]
    simp only [mul_assoc, exp_neg_mul_exp_mul h0]
  · have e : tanExp (![gen 1, 0] : Fin 2 → Ass K (Fin 2)) (gen 1) = gen 1 := by
      apply tanExp_apply_of_tupleDer_eq_zero
      rw [tupleDer_gen]
      simp
    rw [Fin.mk_one, e]
    simp only [mul_assoc, exp_neg_mul_exp_mul h0]
    rw [← mul_assoc, exp_neg_mul_self_mul_exp h1]

/-- If `F = exp u` sends `x + y` to `ch(x, y)`, then `A⁻¹ F^{2,1} e^{t} = R F^{2,1}`, where
`A = exp (0, x)`, `R = exp (y, 0)` and `t = (y, x)`. -/
theorem tanExp_neg_mul_tanExp_ins_swap_mul_tanExp_t {u : Fin 2 → Ass K (Fin 2)}
    (h : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tanExp (-![0, gen 0]) * tanExp (ins ![some 1, some 0] u) * tanExp ![gen 1, gen 0] =
      tanExp ![gen 1, 0] * tanExp (ins ![some 1, some 0] u) := by
  have h0 := coeff_nil_gen (K := K) 0
  have h1 := coeff_nil_gen (K := K) 1
  have hxy : coeff [] (gen 0 + gen 1 : Ass K (Fin 2)) = 0 := by rw [map_add, h0, h1, add_zero]
  have hS := isFilteredAlgHom_subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
  have hS0 : (subst ![gen 1, gen 0] (gen 0 : Ass K (Fin 2)) : Ass K (Fin 2)) = gen 1 :=
    subst_gen_of_coeff_nil h1
  have hS1 : (subst ![gen 1, gen 0] (gen 1 : Ass K (Fin 2)) : Ass K (Fin 2)) = gen 0 :=
    subst_gen_of_coeff_nil h0
  have hP : IsFilteredAlgHom (tanExp (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) ∘ₗ
      tanExp (ins ![some 1, some 0] u)) :=
    (isFilteredAlgHom_tanExp _).comp (isFilteredAlgHom_tanExp _)
  -- `F^{2,1}` sends `x + y` to `ch(y, x)`
  have hF : tanExp (ins ![some 1, some 0] u) (gen 0 + gen 1) = ch (gen 1) (gen 0) := by
    have e := tanExp_ins_subst ![some 1, some 0] u (gen 0 + gen 1)
    rw [strandSum_one_zero, h, map_add, hS0, hS1, hS.map_ch h0 h1, hS0, hS1, add_comm] at e
    exact e
  -- the images of `e^{x + y}` and of its inverse under `A⁻¹ F^{2,1}`
  have hE : tanExp (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) (tanExp (ins ![some 1, some 0] u)
      (GradedCompletion.exp (gen 0 + gen 1))) =
      GradedCompletion.exp (gen 0) * GradedCompletion.exp (gen 1) := by
    rw [(isFilteredAlgHom_tanExp (ins ![some 1, some 0] u)).map_exp hxy, hF, exp_ch,
      tanExp_neg_zero_gen_eq_conj, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_assoc, exp_mul_exp_neg h0, mul_one]
  have hE' : tanExp (-![0, gen 0] : Fin 2 → Ass K (Fin 2)) (tanExp (ins ![some 1, some 0] u)
      (GradedCompletion.exp (-(gen 0 + gen 1)))) =
      GradedCompletion.exp (-gen 1) * GradedCompletion.exp (-gen 0) := by
    refine left_inv_eq_right_inv (a := GradedCompletion.exp (gen 0 : Ass K (Fin 2)) *
      GradedCompletion.exp (gen 1)) ?_ ?_
    · have e := hP.2.1 (GradedCompletion.exp (-(gen 0 + gen 1)))
        (GradedCompletion.exp (gen 0 + gen 1))
      rw [exp_neg_mul_exp hxy, hP.1, LinearMap.comp_apply, LinearMap.comp_apply, hE] at e
      exact e.symm
    · rw [mul_assoc, exp_mul_exp_neg_mul h1, exp_mul_exp_neg h0]
  have ht := tanExp_smul_t_eq_conj (K := K) 1
  rw [one_smul, one_smul] at ht
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, ht,
    tanExp_r_eq_conj_comp]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have e := hP.2.1 (GradedCompletion.exp (-(gen 0 + gen 1)))
    (f * GradedCompletion.exp (gen 0 + gen 1))
  have e' := hP.2.1 f (GradedCompletion.exp (gen 0 + gen 1))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply] at e e'
  rw [e, e', hE, hE']

omit [CharZero K] in
/-- The tuple `t^{1,2}` in two variables is `t = (y, x)`. -/
private theorem infBraid_zero_one : infBraid K 2 0 1 = ![gen 1, gen 0] := by
  funext k
  fin_cases k <;> simp [infBraid]

/-- **The twist equation and the symmetric solutions.**  Let the tangential automorphism
`F = exp u` of the free Lie algebra on `x`, `y` satisfy `F (x + y) = ch(x, y)`. Then the twist
equation `e^{t/2} = (F^{2,1})⁻¹ A F`, with `t = (y, x)` and `A = exp (0, x)`, holds exactly if
`F` is fixed by the involution `τ(F) = R F^{2,1} e^{-t/2}`. -/
theorem twist_iff_tau_tanExp_eq {u : Fin 2 → Ass K (Fin 2)}
    (h : tanExp u (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1)) :
    tanExp ((1 / 2 : K) • infBraid K 2 0 1) =
        tanExp (-ins ![some 1, some 0] u) * tanExp ![0, Ass.gen 0] * tanExp u ↔
      tau (tanExp u) = tanExp u := by
  have hK := tanExp_neg_mul_tanExp_ins_swap_mul_tanExp_t h
  -- the inverses
  have hA := tanExp_neg_mul_tanExp (![0, gen 0] : Fin 2 → Ass K (Fin 2))
  have hA' := tanExp_mul_tanExp_neg (![0, gen 0] : Fin 2 → Ass K (Fin 2))
  have hF := tanExp_neg_mul_tanExp (ins ![some 1, some 0] u)
  have hF' := tanExp_mul_tanExp_neg (ins ![some 1, some 0] u)
  have hT := tanExp_mul_tanExp_neg ((1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)))
  rw [show -((1 / 2 : K) • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) =
    -(1 / 2 : K) • ![gen 1, gen 0] from (neg_smul _ _).symm] at hT
  -- `e^{t} = e^{t/2} e^{t/2}`
  have hT2 : tanExp (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) =
      tanExp ((1 / 2 : K) • ![gen 1, gen 0]) * tanExp ((1 / 2 : K) • ![gen 1, gen 0]) := by
    rw [← tanExp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves, one_smul]
  -- `τ(F) = A⁻¹ F^{2,1} e^{t/2}`
  have hτ : tau (tanExp u) = tanExp (-![0, gen 0]) * tanExp (ins ![some 1, some 0] u) *
      tanExp ((1 / 2 : K) • ![gen 1, gen 0]) := by
    have e : tau (tanExp u) = tanExp ![gen 1, 0] * tanExp (ins ![some 1, some 0] u) *
        tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) := by
      rw [tanExp_ins_swap]
      rfl
    rw [e, ← hK, hT2]
    simp only [mul_assoc]
    rw [hT, mul_one]
  rw [hτ, infBraid_zero_one]
  constructor
  · intro e
    rw [e]
    calc tanExp (-![0, gen 0]) * tanExp (ins ![some 1, some 0] u) *
          (tanExp (-ins ![some 1, some 0] u) * tanExp ![0, gen 0] * tanExp u)
        = tanExp (-![0, gen 0]) * (tanExp (ins ![some 1, some 0] u) *
            tanExp (-ins ![some 1, some 0] u)) * tanExp ![0, gen 0] * tanExp u := by
          simp only [mul_assoc]
      _ = tanExp u := by rw [hF', mul_one, hA, one_mul]
  · intro e
    rw [← e]
    calc tanExp ((1 / 2 : K) • ![gen 1, gen 0])
        = tanExp (-ins ![some 1, some 0] u) * (tanExp ![0, gen 0] * tanExp (-![0, gen 0])) *
            tanExp (ins ![some 1, some 0] u) * tanExp ((1 / 2 : K) • ![gen 1, gen 0]) := by
          rw [hA', mul_one, hF, one_mul]
      _ = tanExp (-ins ![some 1, some 0] u) * tanExp ![0, gen 0] *
            (tanExp (-![0, gen 0]) * tanExp (ins ![some 1, some 0] u) *
              tanExp ((1 / 2 : K) • ![gen 1, gen 0])) := by
          simp only [mul_assoc]

/-- Over every field `K` of characteristic zero there is a tangential derivation `u` in two
variables such that `F = exp u` solves the generalized Kashiwara–Vergne problem and satisfies
the twist equation `e^{t/2} = (F^{2,1})⁻¹ A F`. -/
theorem exists_isSolution_twist (K : Type*) [Field K] [CharZero K] :
    ∃ u : tder K 2, IsSolution u ∧
      tanExp ((1 / 2 : K) • infBraid K 2 0 1) =
        tanExp (-ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) * tanExp ![0, Ass.gen 0] *
          tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  obtain ⟨u, hu, hτ⟩ := exists_isSolution_tau K
  exact ⟨u, hu, (twist_iff_tau_tanExp_eq hu.1).mpr hτ⟩

end KV
