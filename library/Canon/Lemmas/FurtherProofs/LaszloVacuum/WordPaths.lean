/-
Paths of words along which the values of linear forms are polynomials.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Continuation
import Canon.Lemmas.FurtherProofs.LaszloVacuum.VacuumForm

/-!
# Polynomial paths of words

The values of linear forms on the vacuum module at the vectors of words are polynomials along the
rays from a given word, and polynomials of bounded degree in the coefficient of the last factor.

## Main results

* `LaszloVacuum.isPolynomialPath_append_map`: the rays from a word.
* `LaszloVacuum.exists_forall_eq_eval`: the last factor.
* `LaszloVacuum.exists_append_eq`: all vectors are vectors of words that begin with a given one.
-/

noncomputable section

open CFT FlatConnection LaszloLoops LaszloRoute LieAlgebra.AffineLaurent Module QuantumRep.SUn
  Polynomial

namespace LaszloVacuum

variable {N : ℕ} {hN : 2 ≤ N}

/-- The orbit vector of a word through the exponentials of its root loops. -/
theorem loopOrbitVector_eq_wordFlow (K : ℕ) (u : List (RootFactor N)) :
    loopOrbitVector hN K u = wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) u
      (slHighestVector hN (vacuumWeight hN K)) := by
  rw [loopOrbitVector_eq, wordFlow_eq_seriesOperator]

/-- The rays of words from `w₀` are polynomial paths. -/
theorem isPolynomialPath_append_map (w₀ a : List (RootFactor N)) :
    IsPolynomialPath hN fun τ => w₀ ++ a.map fun f => (f.1, f.2.1, τ * f.2.2) := fun K ψ => by
  let Φ : ℂ[X] →ₐ[ℂ] (ℂ → ℂ) := AlgHom.pi fun τ => Polynomial.aeval τ
  obtain ⟨P, hP⟩ := apply_wordFlow_mem (exists_vacuumRep_rootLoop_pow_eq_zero hN K) Φ.range
    (a.map fun f => (f.1, f.2.1, fun τ => τ * f.2.2)) (fun f hf => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨X * C f.2.2, funext fun τ => by
        change aeval τ (X * C f.2.2) = τ * f.2.2
        rw [map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply]⟩)
    (ψ ∘ₗ wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) w₀)
    (slHighestVector hN (vacuumWeight hN K))
  refine ⟨P, fun τ => ?_⟩
  rw [loopOrbitVector_eq_wordFlow, wordFlow_append]
  refine Eq.trans ?_ (congrFun hP τ).symm
  rw [List.map_map]
  rfl

/-- The origin of a ray of words. -/
theorem loopOrbitVector_append_map_zero (w₀ a : List (RootFactor N)) (K : ℕ) :
    loopOrbitVector hN K (w₀ ++ a.map fun f => (f.1, f.2.1, 0 * f.2.2)) =
      loopOrbitVector hN K w₀ := by
  rw [loopOrbitVector_eq_wordFlow, wordFlow_append, wordFlow_map_zero, mul_one,
    loopOrbitVector_eq_wordFlow]

/-- Appending one factor gives polynomials of bounded degree in its coefficient. -/
theorem exists_forall_eq_eval (K : ℕ) (r : {p : Fin N × Fin N // p.1 ≠ p.2}) (m : ℤ) :
    ∃ n, ∀ (u : List (RootFactor N)) (ψ : Dual ℂ (vacuumModule hN K)), ∃ P : ℂ[X],
      P.natDegree ≤ n ∧ ∀ b, ψ (loopOrbitVector hN K (u ++ [(r, m, b)])) = P.eval b := by
  set v := slHighestVector hN (vacuumWeight hN K)
  obtain ⟨n, hn⟩ := exists_vacuumRep_rootLoop_pow_eq_zero hN K r.1.1 r.1.2 r.2 m v
  refine ⟨n, fun u ψ => ⟨∑ j ∈ Finset.range n, monomial j ((j.factorial : ℂ)⁻¹ *
    ψ (wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) u
      (((vacuumRep hN K).toLieHom (rootLoop _ _ r.1.1 r.1.2 r.2 m) ^ j) v))),
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans
      (Finset.mem_range.1 hj).le, fun b => ?_⟩⟩
  rw [loopOrbitVector_eq_wordFlow, wordFlow_append, End.mul_apply, wordFlow, wordFlow, mul_one,
    flow_apply _ _ hn, map_sum, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, eval_monomial, smul_eq_mul]
  ring

/-- The vectors of the words from `w₀` are those of all words. -/
theorem exists_append_eq (w₀ u : List (RootFactor N)) :
    ∃ a, ∀ K, loopOrbitVector hN K (w₀ ++ a) = loopOrbitVector hN K u := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ K, wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) w₀ *
      wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) b = 1 := by
    induction w₀ with
    | nil => exact ⟨[], fun K => rfl⟩
    | cons f w ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b ++ [(f.1, f.2.1, -f.2.2)], fun K => ?_⟩
      rw [wordFlow_append, wordFlow, wordFlow, wordFlow, mul_one, mul_assoc,
        ← mul_assoc _ _ (flow _ _), hb, one_mul]
      ext v
      rw [End.mul_apply, ← flow_add, add_neg_cancel, flow_zero]
  refine ⟨b ++ u, fun K => ?_⟩
  rw [loopOrbitVector_eq_wordFlow, loopOrbitVector_eq_wordFlow, wordFlow_append, wordFlow_append,
    ← mul_assoc, hb, one_mul]

end LaszloVacuum

end
