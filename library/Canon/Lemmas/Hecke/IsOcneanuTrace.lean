import Canon.Hecke.IsOcneanuTrace
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Hecke.OcneanuTrace

/-!
# Ocneanu traces: existence, uniqueness and first properties

For all parameters there is exactly one Ocneanu trace on the tower of Hecke algebras.  The file
also gives the one-sided forms of the Markov property, the values on the last generator and on
its square, compatibility with all maps of the tower, and two ways to recognise an Ocneanu
trace: from the one-sided Markov property, and without the trace property.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- **Existence of the Ocneanu trace**: for all parameters `a`, `b` of the quadratic relation and
every `z` there is an Ocneanu trace with parameter `z`. -/
theorem exists_isOcneanuTrace (a b z : R) :
    ∃ tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R, IsOcneanuTrace a b z tr := by
  obtain ⟨tr, h1, hi, ht, hm⟩ := exists_ocneanu_family a b z
  exact ⟨tr, ⟨h1, hi, ht, hm⟩⟩

namespace IsOcneanuTrace

variable {a b z : R} {tr tr' : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R}

/-- **Uniqueness of the Ocneanu trace**: two Ocneanu traces with the same parameters are
equal. -/
theorem eq (h : IsOcneanuTrace a b z tr) (h' : IsOcneanuTrace a b z tr') : tr = tr' :=
  ocneanu_family_unique a b z tr tr' h.map_one h'.map_one h.map_incl h'.map_incl h.markov
    h'.markov

/-- A normalised family that is compatible with the tower and has the Markov property is an
Ocneanu trace: the trace property follows. -/
theorem of_markov (h1 : ∀ n, tr n 1 = 1)
    (hi : ∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x)
    (hm : ∀ n (u v : HeckeAlgebraB R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) u * T a b (n := n + 2) (Fin.last n) *
        incl a b (Nat.le_succ (n + 1)) v) = z * tr (n + 1) (u * v)) :
    IsOcneanuTrace a b z tr := by
  have e : tr = Induced.family z :=
    ocneanu_family_unique a b z tr (Induced.family z) h1 (Induced.family_one z) hi
      (Induced.family_incl z) hm (Induced.family_mid z)
  refine ⟨h1, hi, fun n x y => ?_, hm⟩
  rw [e]
  exact Induced.family_comm z n x y

/-- The one-sided Markov property with the last generator on the right. -/
theorem markov_right (h : IsOcneanuTrace a b z tr) (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
      z * tr (n + 1) x := by
  have := h.markov n x 1
  rwa [_root_.map_one, mul_one, mul_one] at this

/-- The one-sided Markov property with the last generator on the left. -/
theorem markov_left (h : IsOcneanuTrace a b z tr) (n : ℕ) (x : HeckeAlgebraB R a b (n + 1)) :
    tr (n + 2) (T a b (n := n + 2) (Fin.last n) * incl a b (Nat.le_succ (n + 1)) x) =
      z * tr (n + 1) x := by
  have := h.markov n 1 x
  rwa [_root_.map_one, one_mul, one_mul] at this

/-- A normalised, compatible family of traces with the one-sided Markov property is an Ocneanu
trace. -/
theorem of_markov_right (h1 : ∀ n, tr n 1 = 1)
    (hi : ∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x)
    (ht : ∀ n (x y : HeckeAlgebraB R a b n), tr n (x * y) = tr n (y * x))
    (hm : ∀ n (x : HeckeAlgebraB R a b (n + 1)),
      tr (n + 2) (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n)) =
        z * tr (n + 1) x) : IsOcneanuTrace a b z tr := by
  refine ⟨h1, hi, ht, fun n u v => ?_⟩
  rw [ht, ← mul_assoc, ← map_mul, hm, ht]

/-- The value of an Ocneanu trace on the last generator is its parameter. -/
theorem apply_T (h : IsOcneanuTrace a b z tr) (n : ℕ) :
    tr (n + 2) (T a b (n := n + 2) (Fin.last n)) = z := by
  have := h.markov_right n 1
  rwa [_root_.map_one, one_mul, h.map_one, mul_one] at this

/-- The value of an Ocneanu trace on the square of the last generator. -/
theorem apply_T_mul_self (h : IsOcneanuTrace a b z tr) (n : ℕ) :
    tr (n + 2) (T a b (n := n + 2) (Fin.last n) * T a b (n := n + 2) (Fin.last n)) =
      a * z + b := by
  rw [T_mul_self, map_add, map_smul, h.apply_T, Algebra.algebraMap_eq_smul_one, map_smul,
    h.map_one, smul_eq_mul, smul_eq_mul, mul_one]

/-- An Ocneanu trace is compatible with every map of the tower. -/
theorem apply_incl (h : IsOcneanuTrace a b z tr) {m n : ℕ} (hmn : m ≤ n)
    (x : HeckeAlgebraB R a b m) : tr n (incl a b hmn x) = tr m x :=
  compatible_of_succ a b tr h.map_incl hmn x

/-- The value of an Ocneanu trace on a scalar. -/
theorem apply_algebraMap (h : IsOcneanuTrace a b z tr) (n : ℕ) (r : R) :
    tr n (algebraMap R (HeckeAlgebraB R a b n) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.map_one, smul_eq_mul, mul_one]

/-- The parameter of an Ocneanu trace is determined by the family. -/
theorem parameter_eq {z' : R} (h : IsOcneanuTrace a b z tr) (h' : IsOcneanuTrace a b z' tr) :
    z = z' :=
  (h.apply_T 0).symm.trans (h'.apply_T 0)

end IsOcneanuTrace

end HeckeAlgebraB
