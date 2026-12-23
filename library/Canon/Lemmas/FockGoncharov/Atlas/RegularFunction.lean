/-
Functions on tori given by rational expressions that are regular on every torus.
-/
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Functions that are regular on the tori over all fields

A family of functions of points with values in each field is regular on the tori when one quotient
of integer polynomials, whose denominator vanishes at no point with non-zero entries, gives all of
them there.  These families are closed under the operations of a field and of matrices.

## Main definitions and statements

* `FockGoncharov.IsRegular`, `FockGoncharov.IsRegularMatrix`.
* `FockGoncharov.IsRegularMatrix.det`, `FockGoncharov.IsRegularMatrix.inverse`.
* `FockGoncharov.IsRegularMatrix.exists_polynomial`: polynomials after clearing denominators.
-/

open MvPolynomial

noncomputable section

namespace FockGoncharov

universe v

variable {I : Type*}

/-- One quotient of integer polynomials gives `φ` at every point with non-zero entries over every
field, and its denominator vanishes at none of them. -/
def IsRegular (φ : ∀ (K : Type v) [Field K], (I → K) → K) : Prop :=
  ∃ p q : MvPolynomial I ℤ, ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) →
    aeval x q ≠ 0 ∧ φ K x = aeval x p / aeval x q

/-- Every entry is regular. -/
def IsRegularMatrix {m n : Type*} (A : ∀ (K : Type v) [Field K], (I → K) → Matrix m n K) : Prop :=
  ∀ i j, IsRegular fun K _ x => A K x i j

variable {φ ψ : ∀ (K : Type v) [Field K], (I → K) → K}

theorem IsRegular.congr (h : IsRegular φ)
    (e : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → ψ K x = φ K x) : IsRegular ψ := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨p, q, fun K _ x hx => ⟨(h K x hx).1, (e K x hx).trans (h K x hx).2⟩⟩

theorem isRegular_intCast (z : ℤ) : IsRegular.{v} fun K _ (_ : I → K) => (z : K) :=
  ⟨C z, 1, fun K _ x _ => by simp⟩

theorem isRegular_coord (i : I) : IsRegular.{v} fun K _ (x : I → K) => x i :=
  ⟨X i, 1, fun K _ x _ => by simp⟩

theorem IsRegular.add (hφ : IsRegular φ) (hψ : IsRegular ψ) :
    IsRegular fun K _ x => φ K x + ψ K x := by
  obtain ⟨p, q, hφ⟩ := hφ
  obtain ⟨p', q', hψ⟩ := hψ
  refine ⟨p * q' + p' * q, q * q', fun K _ x hx => ?_⟩
  obtain ⟨h, e⟩ := hφ K x hx
  obtain ⟨h', e'⟩ := hψ K x hx
  simp only [map_mul, map_add]
  exact ⟨mul_ne_zero h h', by rw [e, e', div_add_div _ _ h h', mul_comm (aeval x q) (aeval x p')]⟩

theorem IsRegular.mul (hφ : IsRegular φ) (hψ : IsRegular ψ) :
    IsRegular fun K _ x => φ K x * ψ K x := by
  obtain ⟨p, q, hφ⟩ := hφ
  obtain ⟨p', q', hψ⟩ := hψ
  refine ⟨p * p', q * q', fun K _ x hx => ?_⟩
  obtain ⟨h, e⟩ := hφ K x hx
  obtain ⟨h', e'⟩ := hψ K x hx
  simp only [map_mul]
  exact ⟨mul_ne_zero h h', by rw [e, e', div_mul_div_comm]⟩

theorem IsRegular.inv (hφ : IsRegular φ)
    (h0 : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → φ K x ≠ 0) :
    IsRegular fun K _ x => (φ K x)⁻¹ := by
  obtain ⟨p, q, hφ⟩ := hφ
  refine ⟨q, p, fun K _ x hx => ?_⟩
  obtain ⟨-, e⟩ := hφ K x hx
  have h := h0 K x hx
  rw [e, div_ne_zero_iff] at h
  exact ⟨h.1, by simp only [e, inv_div]⟩

theorem IsRegular.div (hφ : IsRegular φ) (hψ : IsRegular ψ)
    (h0 : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → ψ K x ≠ 0) :
    IsRegular fun K _ x => φ K x / ψ K x :=
  (hφ.mul (hψ.inv h0)).congr fun _ _ _ _ => div_eq_mul_inv _ _

theorem isRegular_sum {ι : Type*} (s : Finset ι) {f : ι → ∀ (K : Type v) [Field K], (I → K) → K}
    (h : ∀ j ∈ s, IsRegular (f j)) : IsRegular fun K _ x => ∑ j ∈ s, f j K x := by
  induction s using Finset.cons_induction with
  | empty => exact (isRegular_intCast 0).congr fun _ _ _ _ => by simp
  | cons a s ha ih =>
    exact ((h a (Finset.mem_cons_self a s)).add
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))).congr fun _ _ _ _ => by simp

theorem isRegular_prod {ι : Type*} (s : Finset ι) {f : ι → ∀ (K : Type v) [Field K], (I → K) → K}
    (h : ∀ j ∈ s, IsRegular (f j)) : IsRegular fun K _ x => ∏ j ∈ s, f j K x := by
  induction s using Finset.cons_induction with
  | empty => exact (isRegular_intCast 1).congr fun _ _ _ _ => by simp
  | cons a s ha ih =>
    exact ((h a (Finset.mem_cons_self a s)).mul
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))).congr fun _ _ _ _ => by simp

variable {m n o : Type*}

theorem isRegularMatrix_one [DecidableEq n] :
    IsRegularMatrix.{v} fun K _ (_ : I → K) => (1 : Matrix n n K) := fun i j => by
  by_cases h : i = j
  · subst h
    exact (isRegular_intCast 1).congr fun _ _ _ _ => by simp
  · exact (isRegular_intCast 0).congr fun _ _ _ _ => by simp [Matrix.one_apply_ne h]

theorem IsRegularMatrix.mul [Fintype n] {A : ∀ (K : Type v) [Field K], (I → K) → Matrix m n K}
    {B : ∀ (K : Type v) [Field K], (I → K) → Matrix n o K} (hA : IsRegularMatrix A)
    (hB : IsRegularMatrix B) : IsRegularMatrix fun K _ x => A K x * B K x := fun i j =>
  isRegular_sum Finset.univ fun k _ => (hA i k).mul (hB k j)

variable [Fintype n] [DecidableEq n] {A : ∀ (K : Type v) [Field K], (I → K) → Matrix n n K}

theorem IsRegularMatrix.det (hA : IsRegularMatrix A) : IsRegular fun K _ x => (A K x).det := by
  refine (isRegular_sum Finset.univ fun (σ : Equiv.Perm n) _ =>
    (isRegular_intCast (Equiv.Perm.sign σ : ℤ)).mul
      (isRegular_prod Finset.univ fun i _ => hA (σ i) i)).congr fun K _ x _ => ?_
  rw [Matrix.det_apply']

/-- The inverse of a regular matrix that is invertible on the tori is regular. -/
theorem IsRegularMatrix.inverse (hA : IsRegularMatrix A)
    (h0 : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → (A K x).det ≠ 0) :
    IsRegularMatrix fun K _ x => (A K x)⁻¹ := fun i j => by
  have hadj : IsRegular fun K _ x => (A K x).adjugate i j := by
    refine IsRegular.congr (φ := fun K _ x => ((A K x).updateRow j (Pi.single i 1)).det) ?_
      fun K _ x _ => Matrix.adjugate_apply _ _ _
    refine IsRegularMatrix.det fun a b => ?_
    by_cases ha : a = j
    · exact (isRegularMatrix_one i b).congr fun K _ x _ => by
        simp [ha, Pi.single_apply, Matrix.one_apply, eq_comm]
    · exact (hA a b).congr fun K _ x _ => by simp [ha]
  refine ((hA.det.inv h0).mul hadj).congr fun K _ x hx => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]

/-- A regular matrix is a matrix of polynomials after a scaling at each point. -/
theorem IsRegularMatrix.exists_polynomial (hA : IsRegularMatrix A) :
    ∃ N : Matrix n n (MvPolynomial I ℚ), ∀ (K : Type v) [Field K] [CharZero K] (x : I → K),
      (∀ i, x i ≠ 0) → ∃ κ : K, κ ≠ 0 ∧ N.map (aeval x) = κ • A K x := by
  choose p q h using fun ij : n × n => hA ij.1 ij.2
  classical
  refine ⟨Matrix.of fun i j => MvPolynomial.map (algebraMap ℤ ℚ)
    (p (i, j) * ∏ ab ∈ Finset.univ.erase (i, j), q ab), fun K _ _ x hx =>
      ⟨∏ ab, aeval x (q ab), Finset.prod_ne_zero_iff.2 fun ab _ => (h ab K x hx).1, ?_⟩⟩
  ext i j
  obtain ⟨hq, e⟩ := h (i, j) K x hx
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    aeval_map_algebraMap, map_mul, map_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun ab => aeval x (q ab)) (Finset.mem_univ (i, j)),
    show A K x i j = aeval x (p (i, j)) / aeval x (q (i, j)) from e]
  field_simp

end FockGoncharov

end
