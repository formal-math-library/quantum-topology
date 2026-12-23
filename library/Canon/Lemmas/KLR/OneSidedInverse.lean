import Canon.Lemmas.KLR.Examples
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# One-sided inverses and idempotents

For pairwise different colours with `Q i j = 1`, over a field, the algebra `R(ν)` acts on the
functions on the sequences, a space of finite dimension in which a one-sided inverse is a
two-sided inverse. So an element with a left inverse is not killed by an idempotent `1_s` on
the left, and an element with a right inverse is not killed by `1_s` on the right.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I} (hν : ν.Nodup) (hQ : ∀ i j, i ≠ j → Q i j = 1)

include hν hQ in
/-- For pairwise different colours with `Q i j = 1`, over a field, an element `x` of `R(ν)`
with a left inverse has `1_s x ≠ 0` for every sequence `s`. -/
theorem idem_mul_ne_zero_of_mul_eq_one {a x : KLRAlgebra Q ν} (h : a * x = 1) (s : Seq ν) :
    idem Q s * x ≠ 0 := by
  classical
  intro h0
  have h1 : permRep Q hν hQ a * permRep Q hν hQ x = 1 := by rw [← map_mul, h, map_one]
  have h2 : permRep Q hν hQ x * permRep Q hν hQ a = 1 := mul_eq_one_comm.1 h1
  have h3 : (coordProj s : Module.End k (Seq ν → k)) = 0 := by
    calc (coordProj s : Module.End k (Seq ν → k))
        = permRep Q hν hQ (idem Q s) * (permRep Q hν hQ x * permRep Q hν hQ a) := by
          rw [h2, mul_one, permRep_idem]
      _ = permRep Q hν hQ (idem Q s * x) * permRep Q hν hQ a := by rw [map_mul, mul_assoc]
      _ = 0 := by rw [h0, map_zero, zero_mul]
  have h4 := congrFun (congrArg (fun f : Module.End k (Seq ν → k) => f (Pi.single s 1)) h3) s
  simp only [coordProj_apply, if_true, Pi.single_eq_same, LinearMap.zero_apply,
    Pi.zero_apply] at h4
  exact one_ne_zero h4

include hν hQ in
/-- For pairwise different colours with `Q i j = 1`, over a field, an element `x` of `R(ν)`
with a right inverse has `x 1_s ≠ 0` for every sequence `s`. -/
theorem mul_idem_ne_zero_of_mul_eq_one {a x : KLRAlgebra Q ν} (h : x * a = 1) (s : Seq ν) :
    x * idem Q s ≠ 0 := by
  classical
  intro h0
  have h1 : permRep Q hν hQ x * permRep Q hν hQ a = 1 := by rw [← map_mul, h, map_one]
  have h2 : permRep Q hν hQ a * permRep Q hν hQ x = 1 := mul_eq_one_comm.1 h1
  have h3 : (coordProj s : Module.End k (Seq ν → k)) = 0 := by
    calc (coordProj s : Module.End k (Seq ν → k))
        = permRep Q hν hQ a * permRep Q hν hQ x * permRep Q hν hQ (idem Q s) := by
          rw [h2, one_mul, permRep_idem]
      _ = permRep Q hν hQ a * permRep Q hν hQ (x * idem Q s) := by rw [map_mul, mul_assoc]
      _ = 0 := by rw [h0, map_zero, mul_zero]
  have h4 := congrFun (congrArg (fun f : Module.End k (Seq ν → k) => f (Pi.single s 1)) h3) s
  simp only [coordProj_apply, if_true, Pi.single_eq_same, LinearMap.zero_apply,
    Pi.zero_apply] at h4
  exact one_ne_zero h4

end KLRAlgebra
