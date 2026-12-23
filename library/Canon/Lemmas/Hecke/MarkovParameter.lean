import Canon.Hecke.MarkovParameter
import Canon.Lemmas.Hecke.LimitTrace

/-!
# Markov traces with a given parameter and Ocneanu traces

## Main results

* `HeckeAlgebraB.isMarkovTraceWithParameter_iff_isOcneanuTrace`: the Markov traces with parameter
  `z` on the limit of the Hecke tower are the Ocneanu traces with parameter `z`.
-/

namespace HeckeAlgebraB

variable {k : Type*} [Field k] {q z : k} {tr : Limit k (q - 1) q →ₗ[k] k}

/-- A functional on the limit of the Hecke tower is the Markov trace with parameter `z` if and only
if its restrictions to the Hecke algebras form the Ocneanu trace with parameter `z`. -/
theorem isMarkovTraceWithParameter_iff_isOcneanuTrace :
    IsMarkovTraceWithParameter q z tr ↔
      IsOcneanuTrace (q - 1) q z fun n => tr ∘ₗ (toLimit (q - 1) q n).toLinearMap := by
  refine ⟨fun h => isOcneanuTrace_of_limit_trace h.1.1 h.1.2.1 h.2, fun h => ?_⟩
  have hz (n) (x : HeckeAlgebraB k (q - 1) q (n + 1)) :
      tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n))) =
        z * tr (toLimit (q - 1) q (n + 1) x) := by
    simpa [toLimit_incl] using h.markov_right n x
  refine ⟨⟨by simpa using h.map_one 0, fun x y => ?_, (1 + q)⁻¹ * (q - z), fun n x => ?_⟩, hz⟩
  · obtain ⟨n, u, v, rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q x y
    simpa using h.map_mul_comm n u v
  · rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm, mul_one,
      map_smul, map_sub, map_smul, hz, smul_eq_mul, smul_eq_mul]
    ring

end HeckeAlgebraB
