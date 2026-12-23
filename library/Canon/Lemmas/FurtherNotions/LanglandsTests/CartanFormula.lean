import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# The de Rham differential by the invariant formula

The Lie derivative and the de Rham differential of forms on a Lie–Rinehart ring are given on all
tuples by the formulas of Cartan and Palais.

## Main results

* `FurtherNotions.LanglandsTests.lieDeriv_apply`: the Lie derivative is the derivation that extends the
  connection and the bracket.
* `FurtherNotions.LanglandsTests.diff_apply`: the differential is the alternating sum of the covariant
  derivatives and of the values at the brackets.
* `FurtherNotions.LanglandsTests.lieDeriv_mul_d`, `FurtherNotions.LanglandsTests.diff_mul_d`: the values at
  the one-form `a dg` on the derivations of an algebra.
-/

open ClassicalLanglands DeRhamForm Finset

namespace FurtherNotions.LanglandsTests

universe u v w

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- The Lie derivative of a form on a tuple: the derivative of the value less the values at the
tuples with one entry replaced by its bracket. -/
theorem lieDeriv_apply {p : ℕ} (x : L) (θ : L [⋀^Fin p]→ₗ[A] N) (v : Fin p → L) :
    lieDeriv p x θ v = ⁅x, θ v⁆ - ∑ i, θ (Function.update v i ⁅x, v i⁆) := by
  induction p with
  | zero => rw [Subsingleton.elim v ![], lieDeriv_zero_apply, univ_eq_empty, sum_empty, sub_zero]
  | succ p ih =>
    obtain ⟨y, v, rfl⟩ : ∃ y w, Matrix.vecCons y w = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    have h := DFunLike.congr_fun (curryLeft_lieDeriv p x y θ) v
    rw [AlternatingMap.sub_apply, ih, sub_sub] at h
    refine h.trans ?_
    simp [Fin.sum_univ_succ, Matrix.vecCons, Fin.cons_update, add_comm]

/-- The differential of a function on a vector is its covariant derivative. -/
theorem diff_zero_apply (θ : L [⋀^Fin 0]→ₗ[A] N) (v : Fin 1 → L) :
    diff 0 θ v = ⁅v 0, θ ![]⁆ := by
  obtain ⟨x, rfl⟩ : ∃ x, ![x] = v := ⟨v 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_diff_zero, lieDeriv_zero_apply]
  rfl

/-- Cartan's formula on a tuple. -/
theorem diff_vecCons {p : ℕ} (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin (p + 1) → L) :
    diff (p + 1) θ (Matrix.vecCons x v) =
      ⁅x, θ v⁆ - ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) •
        θ (Matrix.vecCons ⁅x, v j⁆ (j.removeNth v)) - diff p (θ.curryLeft x) v := by
  simp only [← AlternatingMap.map_insertNth, Fin.insertNth_removeNth, ← lieDeriv_apply]
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_diff]
  rfl

/-- Removing an entry after the first one. -/
theorem removeNth_succ_vecCons {M : Type*} {n : ℕ} (x : M) (v : Fin (n + 1) → M) (i : Fin (n + 1)) :
    i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.removeNth]

omit [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L N] in
/-- The alternating sum of the covariant derivatives, with the first one apart. -/
theorem sum_lie_vecCons {p : ℕ} (x : L) (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin (p + 1) → L) :
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        ⁅(Matrix.vecCons x v : Fin (p + 2) → L) i, θ (i.removeNth (Matrix.vecCons x v))⁆ =
      ⁅x, θ v⁆ - ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        ⁅v i, θ (Matrix.vecCons x (i.removeNth v))⁆ := by
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp [removeNth_succ_vecCons, pow_succ]

/-- A sum over ordered pairs, with the pairs that begin with the first index apart. -/
theorem sum_sum_ge_succ {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → M) :
    ∑ i, ∑ j ≥ i, f i j = ∑ j, f 0 j + ∑ i : Fin n, ∑ j ≥ i, f i.succ j.succ := by
  rw [Fin.sum_univ_succ]
  refine congrArg₂ _ (by rw [← Finset.Ici_bot]; rfl) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Fin.map_succEmb_Ici, Finset.sum_map]
  rfl

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
/-- An alternating form changes its sign when the first two entries change places. -/
theorem map_vecCons_vecCons {n : ℕ} (θ : L [⋀^Fin (n + 2)]→ₗ[A] N) (x y : L) (v : Fin n → L) :
    θ (Matrix.vecCons x (Matrix.vecCons y v)) = -θ (Matrix.vecCons y (Matrix.vecCons x v)) := by
  have h := θ.curryLeft_same (x + y)
  simp only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    AlternatingMap.curryLeft_same, zero_add, add_zero] at h
  exact DFunLike.congr_fun (eq_neg_of_add_eq_zero_right h) v

/-- **The de Rham differential** of a form of positive degree: the alternating sum of the covariant
derivatives and of the values at the brackets. As in `extDeriv_apply_vectorField`, the pair `(i, j)`
of the second sum stands for the entries `i` and `j + 1`. -/
theorem diff_apply {p : ℕ} (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (v : Fin (p + 2) → L) :
    diff (p + 1) θ v = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅v i, θ (i.removeNth v)⁆ -
      ∑ i : Fin (p + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        θ (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  induction p with
  | zero =>
    obtain ⟨x, v, rfl⟩ : ∃ y w, Matrix.vecCons y w = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    rw [sum_lie_vecCons, diff_vecCons, diff_zero_apply, sub_right_comm]
    simp [Subsingleton.elim (Fin.tail v) ![]]
  | succ p ih =>
    obtain ⟨x, v, rfl⟩ : ∃ y w, Matrix.vecCons y w = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    have e : ∀ i : Fin (p + 1), i.succ.castSucc = i.castSucc.succ := fun _ => rfl
    rw [sum_lie_vecCons, diff_vecCons, sum_sum_ge_succ, ih]
    have e' : ∀ i j : ℕ, (-1 : ℤ) ^ (i + 1 + (j + 1)) = (-1) ^ (i + j) := fun i j => by ring
    simp only [e, e', removeNth_succ_vecCons, Matrix.cons_val_succ, Fin.val_succ,
      AlternatingMap.curryLeft_apply_apply, map_vecCons_vecCons _ _ x, smul_neg, sum_neg_distrib,
      Fin.castSucc_zero, Fin.removeNth_zero, Matrix.cons_val_zero, Fin.val_zero, zero_add]
    show _ = _ - _ - (∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
      θ (Matrix.vecCons ⁅x, v j⁆ (j.removeNth v)) + _)
    abel

section Functions

variable {R : Type*} [CommRing R] [Algebra R A] [IsFlatConnection A (Derivation R A A) A]
  {θ : Derivation R A A [⋀^Fin 1]→ₗ[A] A} {a g : A}

/-- The Lie derivative of the one-form `a dg` along `D` is `D(a) dg + a d(D g)`. -/
theorem lieDeriv_mul_d (h : ∀ D, θ ![D] = a * D g) (D E : Derivation R A A) :
    lieDeriv 1 D θ ![E] = D a * E g + a * E (D g) := by
  have e := lieDeriv_apply D θ ![E]
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, h] at e
  rw [e, show Function.update (![E] : Fin 1 → Derivation R A A) 0 ⁅D, E⁆ = ![⁅D, E⁆] from
    funext fun i => by rw [Subsingleton.elim i 0]; simp, h, Derivation.commutator_apply]
  show D (a * E g) - _ = _
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The differential of the one-form `a dg` is `da ∧ dg`. -/
theorem diff_mul_d (h : ∀ D, θ ![D] = a * D g) (D E : Derivation R A A) :
    diff 1 θ ![D, E] = D a * E g - E a * D g := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_diff, AlternatingMap.sub_apply,
    lieDeriv_mul_d h, diff_zero_apply]
  show _ - E (θ ![D]) = _
  rw [h, E.leibniz, smul_eq_mul, smul_eq_mul]
  ring

end Functions

end FurtherNotions.LanglandsTests
