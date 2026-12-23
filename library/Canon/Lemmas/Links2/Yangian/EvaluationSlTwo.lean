import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The two-dimensional evaluation modules of the Yangian of `𝔰𝔩₂` are irreducible

## Main results

* `Published2.Links.Yangian.isHighestWeightVector_topVector`: the highest weight is `a ^ r`.
* `Published2.Links.Yangian.isSimpleModule_eval`.
-/

namespace Published2.Links.Yangian

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

variable {ħ a : ℂ}

/-- The generators `x^±_{i,r}` on a vector of the evaluation module. -/
theorem x_smul_eval (s : Bool) (i : Fin 1) (r : ℕ) (v : Eval ħ a) :
    (x CartanDatum.slTwo ħ s i r • v : Eval ħ a) =
      a ^ r • if s then coord v 1 • topVector ħ a else coord v 0 • bottomVector ħ a := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine (LinearMap.congr_fun (xOp_eval s r) v).trans ?_
  refine congrArg (fun w : Eval ħ a => a ^ r • w) ?_
  cases s
  · refine funext fun j => ?_
    change Matrix.mulVec !![(0 : ℂ), 0; 1, 0] (v : Fin 2 → ℂ) j =
      coord v 0 * (![0, 1] : Fin 2 → ℂ) j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, coord]
  · refine funext fun j => ?_
    change Matrix.mulVec !![(0 : ℂ), 1; 0, 0] (v : Fin 2 → ℂ) j =
      coord v 1 * (![1, 0] : Fin 2 → ℂ) j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, coord]

/-- A vector of the evaluation module in its basis. -/
theorem eq_add_eval (v : Eval ħ a) :
    v = coord v 0 • topVector ħ a + coord v 1 • bottomVector ħ a := by
  refine funext fun j => ?_
  change coord v j = coord v 0 * (![1, 0] : Fin 2 → ℂ) j + coord v 1 * (![0, 1] : Fin 2 → ℂ) j
  fin_cases j <;> simp [coord]

/-- A submodule of the evaluation module that is not zero is everything. -/
theorem eq_top_of_ne_zero {N : Submodule (Yangian CartanDatum.slTwo ħ) (Eval ħ a)} {v : Eval ħ a}
    (hv : v ∈ N) (hv0 : v ≠ 0) : N = ⊤ := by
  have htop : topVector ħ a ∈ N := by
    by_cases h1 : coord v 1 = 0
    · have h0 : coord v 0 ≠ 0 := fun h0 => hv0 (by rw [eq_add_eval v, h0, h1]; simp)
      rw [eq_add_eval v, h1, zero_smul, add_zero] at hv
      have h := N.smul_of_tower_mem (coord v 0)⁻¹ hv
      rwa [inv_smul_smul₀ h0] at h
    · have h := N.smul_mem (x CartanDatum.slTwo ħ true 0 0) hv
      rw [x_smul_eval, pow_zero, one_smul, if_pos rfl] at h
      have h := N.smul_of_tower_mem (coord v 1)⁻¹ h
      rwa [inv_smul_smul₀ h1] at h
  have hbot : bottomVector ħ a ∈ N := by
    have h := N.smul_mem (x CartanDatum.slTwo ħ false 0 0) htop
    rw [x_smul_eval, pow_zero, one_smul, if_neg Bool.false_ne_true] at h
    rwa [show coord (topVector ħ a) 0 = 1 from rfl, one_smul] at h
  refine Submodule.eq_top_iff'.2 fun w => ?_
  rw [eq_add_eval w]
  exact N.add_mem (N.smul_of_tower_mem _ htop) (N.smul_of_tower_mem _ hbot)

/-- The square of `x⁻_0` kills the first basis vector of the evaluation module. -/
theorem lower_mul_lower_smul :
    (x CartanDatum.slTwo ħ false 0 0 * x CartanDatum.slTwo ħ false 0 0) • topVector ħ a = 0 := by
  have h : ∀ v : Eval ħ a, x CartanDatum.slTwo ħ false 0 0 • v = coord v 0 • bottomVector ħ a :=
    fun v => by rw [x_smul_eval, pow_zero, one_smul, if_neg Bool.false_ne_true]
  rw [mul_smul, h (topVector ħ a), h]
  exact (congrArg (· • bottomVector ħ a) (mul_zero (1 : ℂ))).trans (zero_smul ℂ _)

/-- The first basis vector of an evaluation module is not zero. -/
theorem topVector_ne_zero : topVector ħ a ≠ 0 := fun h =>
  one_ne_zero (α := ℂ) (congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from h) 0)

instance isSimpleModule_eval : IsSimpleModule (Yangian CartanDatum.slTwo ħ) (Eval ħ a) where
  exists_pair_ne := ⟨⊥, ⊤, fun h => topVector_ne_zero ((Submodule.mem_bot _).1
    (h ▸ Submodule.mem_top : topVector ħ a ∈ (⊥ : Submodule _ _)))⟩
  eq_bot_or_eq_top N := by
    by_cases h : N = ⊥
    · exact Or.inl h
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
      exact Or.inr (eq_top_of_ne_zero hv hv0)

/-- The first basis vector has the highest weight `a ^ r`. -/
theorem isHighestWeightVector_topVector :
    IsHighestWeightVector CartanDatum.slTwo ħ (fun _ r => a ^ r) (topVector ħ a) := by
  refine ⟨topVector_ne_zero, fun i r => ?_, fun i r => ?_,
    eq_top_of_ne_zero (Submodule.mem_span_singleton_self _) topVector_ne_zero⟩
  · rw [x_smul_eval, if_pos rfl, show coord (topVector ħ a) 1 = 0 from rfl, zero_smul, smul_zero]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (xiOp_eval_apply r _).trans ?_
    change _ = a ^ r • (![1, 0] : Fin 2 → ℂ)
    ext j
    fin_cases j <;> simp [topVector]

end Published2.Links.Yangian
