import Canon.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.IsOcneanuTrace

/-!
# Trace functionals on the union of the tower of Hecke algebras

A linear functional on the inductive limit of the tower of Hecke algebras is called here a
*Markov functional with parameter `z`* when it takes the value `1` at `1`, is a trace, and
multiplies by `z` when an element of the algebra on `n + 1` strands is multiplied on the right by
the last generator of the algebra on `n + 2` strands.  This file shows that there is exactly one
such functional for all parameters, and that its restrictions to the stages of the tower form
the family `HeckeAlgebraB.ocneanuTrace`.

## Main results

* `HeckeAlgebraB.exists_limit_trace`: existence.
* `HeckeAlgebraB.isOcneanuTrace_of_limit_trace`: the restrictions of such a functional form an
  Ocneanu trace.
* `HeckeAlgebraB.limit_trace_apply_toLimit`: its value on the image of a stage is the value of
  `HeckeAlgebraB.ocneanuTrace`.
* `HeckeAlgebraB.limit_trace_unique`: uniqueness.
* `HeckeAlgebraB.limit_trace_apply_T`, `HeckeAlgebraB.limit_trace_apply_T_mul_self`: the values
  on the last generator of a stage and on its square.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- Over every commutative ring and for all parameters `a`, `b`, `z` there is a linear functional
on the inductive limit of the tower of Hecke algebras with the value `1` at `1`, which is a
trace, and whose value at `x * g`, for `x` from the algebra on `n + 1` strands and `g` the last
generator of the algebra on `n + 2` strands, is `z` times its value at `x`. -/
theorem exists_limit_trace (a b z : R) :
    ∃ Tr : Limit R a b →ₗ[R] R, Tr 1 = 1 ∧ (∀ x y : Limit R a b, Tr (x * y) = Tr (y * x)) ∧
      ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
        Tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
          z * Tr (toLimit a b (n + 1) x) := by
  obtain ⟨tr, h⟩ := exists_isOcneanuTrace a b z
  refine ⟨Limit.liftLinear a b tr h.map_incl, ?_, fun x y => ?_, fun n x => ?_⟩
  · rw [← map_one (toLimit a b 0), Limit.liftLinear_toLimit, h.map_one]
  · obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ a b x y
    rw [← map_mul, ← map_mul, Limit.liftLinear_toLimit, Limit.liftLinear_toLimit,
      h.map_mul_comm]
  · rw [← toLimit_incl a b (Nat.le_succ (n + 1)) x, ← map_mul, Limit.liftLinear_toLimit,
      Limit.liftLinear_toLimit, h.markov_right, h.apply_incl]

variable {a b z : R} {Tr : Limit R a b →ₗ[R] R}

/-- The restrictions to the stages of the tower of a functional on the limit that takes the
value `1` at `1`, is a trace and has the one-sided Markov property with parameter `z` form an
Ocneanu trace with parameter `z`. -/
theorem isOcneanuTrace_of_limit_trace (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit R a b, Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
      Tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
        z * Tr (toLimit a b (n + 1) x)) :
    IsOcneanuTrace a b z (fun n => Tr ∘ₗ (toLimit a b n).toLinearMap) := by
  refine IsOcneanuTrace.of_markov_right (fun n => ?_) (fun n x => ?_) (fun n x y => ?_)
    (fun n x => ?_)
  · show Tr (toLimit a b n 1) = 1
    rw [map_one (toLimit a b n), h1]
  · show Tr (toLimit a b (n + 1) (incl a b (Nat.le_succ n) x)) = Tr (toLimit a b n x)
    rw [toLimit_incl]
  · show Tr (toLimit a b n (x * y)) = Tr (toLimit a b n (y * x))
    rw [map_mul (toLimit a b n), map_mul (toLimit a b n), h2]
  · show Tr (toLimit a b (n + 2) (incl a b (Nat.le_succ (n + 1)) x *
      T a b (n := n + 2) (Fin.last n))) = z * Tr (toLimit a b (n + 1) x)
    rw [map_mul (toLimit a b (n + 2)), toLimit_incl, h3]

/-- The value on the image of a stage of the tower of a functional on the limit that takes the
value `1` at `1`, is a trace and has the one-sided Markov property with parameter `z` is the
value of the family `HeckeAlgebraB.ocneanuTrace a b z`. -/
theorem limit_trace_apply_toLimit (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit R a b, Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
      Tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
        z * Tr (toLimit a b (n + 1) x)) (n : ℕ) (x : HeckeAlgebraB R a b n) :
    Tr (toLimit a b n x) = ocneanuTrace a b z n x :=
  congrArg (fun f : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R => f n x)
    ((isOcneanuTrace_of_limit_trace h1 h2 h3).eq
      (Classical.choose_spec (exists_isOcneanuTrace a b z)))

/-- Two functionals on the limit that take the value `1` at `1`, are traces and have the
one-sided Markov property with the same parameter are equal. -/
theorem limit_trace_unique {Tr' : Limit R a b →ₗ[R] R} (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit R a b, Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
      Tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
        z * Tr (toLimit a b (n + 1) x)) (h1' : Tr' 1 = 1)
    (h2' : ∀ x y : Limit R a b, Tr' (x * y) = Tr' (y * x))
    (h3' : ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
      Tr' (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
        z * Tr' (toLimit a b (n + 1) x)) : Tr = Tr' := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq a b y
  rw [limit_trace_apply_toLimit h1 h2 h3, limit_trace_apply_toLimit h1' h2' h3']

/-- The value on the last generator of the algebra on `n + 2` strands of a functional on the
limit that takes the value `1` at `1`, is a trace and has the one-sided Markov property with
parameter `z` is `z`. -/
theorem limit_trace_apply_T (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit R a b, Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
      Tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
        z * Tr (toLimit a b (n + 1) x)) (n : ℕ) :
    Tr (toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) = z :=
  (isOcneanuTrace_of_limit_trace h1 h2 h3).apply_T n

/-- The value on the square of the last generator of the algebra on `n + 2` strands of a
functional on the limit that takes the value `1` at `1`, is a trace and has the one-sided Markov
property with parameter `z` is `a * z + b`. -/
theorem limit_trace_apply_T_mul_self (h1 : Tr 1 = 1)
    (h2 : ∀ x y : Limit R a b, Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)),
      Tr (toLimit a b (n + 1) x * toLimit a b (n + 2) (T a b (n := n + 2) (Fin.last n))) =
        z * Tr (toLimit a b (n + 1) x)) (n : ℕ) :
    Tr (toLimit a b (n + 2)
      (T a b (n := n + 2) (Fin.last n) * T a b (n := n + 2) (Fin.last n))) = a * z + b :=
  (isOcneanuTrace_of_limit_trace h1 h2 h3).apply_T_mul_self n

end HeckeAlgebraB
