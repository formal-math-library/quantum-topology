import Canon.Lemmas.Links2.MatrixTower
import Canon.Published2.FiniteTower

/-!
# The tower of the tensor powers of a matrix algebra

The matrices indexed by the words of length `n` in a finite alphabet, with their normalised traces,
are a tower of finite-dimensional C*-algebras.
-/

namespace Published2.FiniteTower

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The tower of the tensor powers of a matrix algebra. -/
noncomputable def matrices : FiniteTower where
  Level := MatrixTower.Level ι
  incl := MatrixTower.incl ι
  tr := MatrixTower.tr ι
  isFaithfulTracialState n := MatrixTower.isFaithfulTracialState ι n
  tr_incl n := MatrixTower.tr_incl ι n

/-- The algebra `n` of this tower has dimension `k ^ (2 n)`. -/
theorem finrank_level_matrices (n : ℕ) :
    Module.finrank ℂ ((matrices ι).Level n) = Fintype.card ι ^ (2 * n) := by
  refine (Module.finrank_matrix ℂ ℂ (Fin n → ι) (Fin n → ι)).trans ?_
  simp [two_mul, pow_add]

/-- A trace on an algebra of this tower is a multiple of the given one. -/
theorem eq_tr_matrices {n : ℕ} {f : (matrices ι).Level n →ₗ[ℂ] ℂ}
    (hf : ∀ a b, f (a * b) = f (b * a)) (a : (matrices ι).Level n) :
    f a = f 1 * (matrices ι).tr n a := by
  refine (MatrixTower.eq_trace (m := Fin n → ι) hf a).trans ?_
  congr 1
  refine Eq.trans ?_ (MatrixTower.tr_apply ι n a).symm
  simp

end Published2.FiniteTower
