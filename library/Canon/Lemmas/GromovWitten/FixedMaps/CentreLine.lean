/-
The tangent space at the centres of the discs modulo the line of their movements.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BraneIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.DiscModes

/-!
# Tangent vectors at the centres of the discs

The deformations of the invariant discs move their centres along a complex line in the tangent space
of the resolved conifold.  The circle acts on the quotient by this line with two weights.

## Main result

* `GromovWitten.FixedMaps.exists_centreQuotient`
-/

open Function GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

/-- **The quotient of the tangent space by the line** along which the centre of a disc can move,
with the weights of the circle. -/
theorem exists_centreQuotient {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (u : ℂ) :
    ∃ q : (Fin 3 → ℂ) →ₗ[ℂ] Fin 2 → ℂ, Surjective q ∧ LinearMap.ker q = centreLine P Q ∧
      ∀ v k, q (fun i => braneWeights P Q u i.rev * v i) k =
        ![(max P Q : ℕ) * u, -(P + Q) * u] k * q v k := by
  have hl : centreLine P Q = ℂ ∙ ![if Q ≤ P then (Q : ℂ) else 0, if P ≤ Q then (P : ℂ) else 0, 0] :=
    rfl
  have ha : (if Q ≤ P then (Q : ℂ) else 0) * (max P Q : ℕ) =
      (if Q ≤ P then (Q : ℂ) else 0) * P := by
    split_ifs with h
    · rw [max_eq_left h]
    · rw [zero_mul, zero_mul]
  have hb : (if P ≤ Q then (P : ℂ) else 0) * (max P Q : ℕ) =
      (if P ≤ Q then (P : ℂ) else 0) * Q := by
    split_ifs with h
    · rw [max_eq_right h]
    · rw [zero_mul, zero_mul]
  have h0 : (if Q ≤ P then (Q : ℂ) else 0) ≠ 0 ∨ (if P ≤ Q then (P : ℂ) else 0) ≠ 0 := by
    obtain h | h := le_total Q P
    · exact .inl (by rw [if_pos h]; exact_mod_cast hQ.ne')
    · exact .inr (by rw [if_pos h]; exact_mod_cast hP.ne')
  generalize (if Q ≤ P then (Q : ℂ) else 0) = a at *
  generalize (if P ≤ Q then (P : ℂ) else 0) = b at *
  set q : (Fin 3 → ℂ) →ₗ[ℂ] Fin 2 → ℂ :=
    LinearMap.pi ![b • LinearMap.proj 0 - a • LinearMap.proj 1, LinearMap.proj 2]
  have hq (v : Fin 3 → ℂ) : q v = ![b * v 0 - a * v 1, v 2] :=
    funext fun k => by fin_cases k <;> rfl
  refine ⟨q, fun y => ?_, Submodule.ext fun v => ?_, fun v k => ?_⟩
  · obtain h | h := h0
    · refine ⟨![0, -(y 0 / a), y 1], (hq _).trans (funext fun k => ?_)⟩
      fin_cases k <;> simp [mul_div_cancel₀, h]
    · refine ⟨![y 0 / b, 0, y 1], (hq _).trans (funext fun k => ?_)⟩
      fin_cases k <;> simp [mul_div_cancel₀, h]
  · rw [LinearMap.mem_ker, hq, hl, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h2 : b * v 0 = a * v 1 := sub_eq_zero.1 (congrFun hv 0)
      have h3 : v 2 = 0 := congrFun hv 1
      obtain h | h := h0
      · exact ⟨v 0 / a, funext fun
          | 0 => div_mul_cancel₀ _ h
          | 1 => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff h).2
              (show v 0 * b = v 1 * a by linear_combination h2))
          | 2 => (mul_zero _).trans h3.symm⟩
      · exact ⟨v 1 / b, funext fun
          | 0 => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff h).2
              (show v 1 * a = v 0 * b by linear_combination -h2))
          | 1 => div_mul_cancel₀ _ h
          | 2 => (mul_zero _).trans h3.symm⟩
    · rintro ⟨c, rfl⟩
      refine funext fun k => ?_
      fin_cases k
      exacts [sub_eq_zero.2 (by change b * (c * a) = a * (c * b); ring), mul_zero c]
  · rw [hq, hq]
    fin_cases k
    · change b * (Q * u * v 0) - a * (P * u * v 1) = (max P Q : ℕ) * u * (b * v 0 - a * v 1)
      linear_combination (-u * v 0) * hb + u * v 1 * ha
    · rfl

end GromovWitten.FixedMaps
