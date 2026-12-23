import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Small generalized Cartan matrices and pairings of lattices

The matrices of types `A₁`, `A₂` and `B₂` are generalized Cartan matrices; the rows, and the
columns, of a generalized Cartan matrix are pairwise distinct; the coordinates of `I → ℤ` are
pairwise distinct functionals; a bilinear pairing of `ℤ` with itself is a multiple of the
product, by a unit when it is perfect.  These serve the examples of root data.
-/

namespace Matrix

/-- The matrix `(2)` of type `A₁` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_a1 : (!![2] : Matrix (Fin 1) (Fin 1) ℤ).IsGeneralizedCartan where
  diag i := by fin_cases i; rfl
  nonpos i j h := absurd (Subsingleton.elim i j) h
  eq_zero_iff i j := by fin_cases i; fin_cases j; rfl

/-- The matrix of type `A₂` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_a2 :
    (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsGeneralizedCartan where
  diag i := by fin_cases i <;> rfl
  nonpos i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp
  eq_zero_iff i j := by fin_cases i <;> fin_cases j <;> simp

/-- The matrix of type `B₂`, with rows `(2, -2)` and `(-1, 2)`, is a generalized Cartan
matrix. -/
theorem isGeneralizedCartan_b2 :
    (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsGeneralizedCartan where
  diag i := by fin_cases i <;> rfl
  nonpos i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp
  eq_zero_iff i j := by fin_cases i <;> fin_cases j <;> simp

variable {I : Type*} {C : Matrix I I ℤ}

/-- The columns of a generalized Cartan matrix are pairwise distinct. -/
theorem IsGeneralizedCartan.injective_col (hC : C.IsGeneralizedCartan) :
    Function.Injective fun (j : I) (i : I) => C i j := by
  intro j j' h
  by_contra hne
  have h1 : C j j = C j j' := congrFun h j
  have h2 := hC.nonpos j j' hne
  rw [hC.diag] at h1
  linarith

/-- The rows of a generalized Cartan matrix are pairwise distinct. -/
theorem IsGeneralizedCartan.injective_row (hC : C.IsGeneralizedCartan) :
    Function.Injective fun (i : I) (j : I) => C i j := by
  intro i i' h
  by_contra hne
  have h1 : C i i = C i' i := congrFun h i
  have h2 := hC.nonpos i' i (Ne.symm hne)
  rw [hC.diag] at h1
  linarith

end Matrix

namespace LinearMap

/-- The coordinates of `I → ℤ` are pairwise distinct linear functionals. -/
theorem injective_proj_int (I : Type*) :
    Function.Injective fun i : I => (LinearMap.proj i : Module.Dual ℤ (I → ℤ)) := by
  classical
  intro i j h
  by_contra hne
  have h1 := congrArg (fun f : Module.Dual ℤ (I → ℤ) => f (Pi.single i 1)) h
  simp only [LinearMap.proj_apply, Pi.single_eq_same] at h1
  rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- A bilinear pairing of `ℤ` with itself is the product followed by a scalar. -/
theorem apply_int_apply_int (p : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (y x : ℤ) : p y x = y * x * p 1 1 := by
  have h1 : p y x = x * p y 1 := by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
  have h2 : p y 1 = y * p 1 1 := by
    conv_lhs => rw [← mul_one y, ← smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, h2]
  ring

/-- A perfect pairing of `ℤ` with itself is the product up to a sign. -/
theorem natAbs_apply_one_one_of_isPerfPair (p : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) (hp : p.IsPerfPair) :
    (p 1 1).natAbs = 1 := by
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_left p).surjective LinearMap.id
  have h1 : p y 1 = 1 := by rw [hy]; rfl
  rw [apply_int_apply_int p y 1, mul_one] at h1
  exact Int.isUnit_iff_natAbs_eq.mp (IsUnit.of_mul_eq_one y ((mul_comm _ _).trans h1))

end LinearMap
