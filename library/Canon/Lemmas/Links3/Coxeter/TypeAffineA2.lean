/-
The affine Coxeter group of type `Ã₂` in coordinates.
-/
import Canon.Lemmas.Coxeter.Deligne.RootSign
import Canon.Published3.Coxeter.BilinearForm
import Mathlib.Algebra.BigOperators.Field

/-!
# The affine Coxeter group of type `Ã₂` in coordinates

The action of the generators and of the Coxeter element `s₀ s₁ s₂` on the canonical representation,
the bilinear form, and a series of roots.

* `Published3.Coxeter.typeAffineA₂`: the Coxeter matrix.
* `Published3.Coxeter.coxeterA₂`: the Coxeter element `s₀ s₁ s₂`.
* `Published3.Coxeter.mem_rootSystem_typeAffineA₂`: the roots `(k, k + 1, k)`.
* `Published3.Coxeter.nonneg_of_mem_span`: linear inequalities for nonnegative combinations.
-/

namespace Published3.Coxeter

/-- The bilinear form in coordinates. -/
theorem bilinearForm_apply {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    (u v : B → ℝ) :
    bilinearForm M u v = (∑ r, ∑ t, u r * v t * M.geometricCartanMatrix r t) / 2 := by
  rw [bilinearForm, Matrix.toBilin'_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring

/-- The Coxeter matrix of type `Ã₂`. -/
def typeAffineA₂ : CoxeterMatrix (Fin 3) where
  M := !![1, 3, 3; 3, 1, 3; 3, 3, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- The Coxeter element `s₀ s₁ s₂` of type `Ã₂`. -/
def coxeterA₂ : typeAffineA₂.Group :=
  typeAffineA₂.simple 0 * typeAffineA₂.simple 1 * typeAffineA₂.simple 2

/-- The Cartan matrix of type `Ã₂`. -/
theorem geometricCartanMatrix_typeAffineA₂ (i j : Fin 3) :
    typeAffineA₂.geometricCartanMatrix i j = if i = j then 2 else -1 := by
  have h : typeAffineA₂ i j = if i = j then 1 else 3 := by
    fin_cases i <;> fin_cases j <;> rfl
  by_cases hij : i = j <;> simp [CoxeterMatrix.geometricCartanMatrix, h, hij]

/-- The three generators of type `Ã₂` in coordinates. -/
theorem simple_typeAffineA₂ (a b c : ℝ) :
    typeAffineA₂.titsRepresentation (typeAffineA₂.simple 0) ![a, b, c] = ![b + c - a, b, c] ∧
      typeAffineA₂.titsRepresentation (typeAffineA₂.simple 1) ![a, b, c] = ![a, a + c - b, c] ∧
      typeAffineA₂.titsRepresentation (typeAffineA₂.simple 2) ![a, b, c] = ![a, b, a + b - c] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext t <;> rw [CoxeterMatrix.titsRepresentation_simple_apply'] <;>
    fin_cases t <;> simp [Fin.sum_univ_three, geometricCartanMatrix_typeAffineA₂] <;> ring

/-- The Coxeter element of type `Ã₂` in coordinates. -/
theorem coxeterA₂_apply (a b c : ℝ) :
    typeAffineA₂.titsRepresentation coxeterA₂ ![a, b, c] =
      ![2 * a + b - 2 * c, 2 * a - c, a + b - c] := by
  rw [coxeterA₂, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    (simple_typeAffineA₂ _ _ _).2.2, (simple_typeAffineA₂ _ _ _).2.1, (simple_typeAffineA₂ _ _ _).1]
  congr 1
  · ring
  · congr 1
    ring

/-- The bilinear form of type `Ã₂` in coordinates. -/
theorem bilinearForm_typeAffineA₂ (a b c x y z : ℝ) :
    bilinearForm typeAffineA₂ ![a, b, c] ![x, y, z] =
      a * x + b * y + c * z - (a * y + b * x + b * z + c * y + a * z + c * x) / 2 := by
  rw [bilinearForm_apply]
  simp [Fin.sum_univ_three, geometricCartanMatrix_typeAffineA₂]
  ring

/-- The group carries roots to roots. -/
theorem map_mem_rootSystem {B : Type*} [Finite B] {M : CoxeterMatrix B} (w : M.Group) {α : B → ℝ}
    (h : α ∈ rootSystem M) : M.titsRepresentation w α ∈ rootSystem M := by
  obtain ⟨u, s, rfl⟩ := h
  exact ⟨w * u, s, by rw [root, root, map_mul, Module.End.mul_apply]⟩

/-- The vectors `(k, k + 1, k)` are roots of type `Ã₂`. -/
theorem mem_rootSystem_typeAffineA₂ (k : ℤ) :
    ![(k : ℝ), k + 1, k] ∈ rootSystem typeAffineA₂ := by
  induction k using Int.induction_on with
  | zero =>
    refine ⟨1, 1, ?_⟩
    rw [root, map_one, Module.End.one_apply]
    funext t
    fin_cases t <;> simp
  | succ k ih =>
    have h := map_mem_rootSystem (typeAffineA₂.simple 1) (map_mem_rootSystem coxeterA₂ ih)
    rw [coxeterA₂_apply, (simple_typeAffineA₂ _ _ _).2.1] at h
    convert h using 2 <;> push_cast
    · ring
    · congr 1
      · ring
      · congr 1
        ring
  | pred k ih =>
    have h := map_mem_rootSystem coxeterA₂ (map_mem_rootSystem (typeAffineA₂.simple 1) ih)
    rw [(simple_typeAffineA₂ _ _ _).2.1, coxeterA₂_apply] at h
    convert h using 2 <;> push_cast
    · ring
    · congr 1
      · ring
      · congr 1
        ring

/-- A nonnegative combination of a set satisfies the linear inequalities that hold on the set. -/
theorem nonneg_of_mem_span {ι : Type*} {S : Set (ι → ℝ)} {α : ι → ℝ} (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hS : ∀ β ∈ S, 0 ≤ f β) (h : α ∈ Submodule.span NNReal S) : 0 ≤ f α := by
  induction h using Submodule.span_induction with
  | mem β hβ => exact hS β hβ
  | zero => rw [map_zero]
  | add β γ _ _ h1 h2 => rw [map_add]; exact add_nonneg h1 h2
  | smul c β _ h => rw [NNReal.smul_def, map_smul]; exact mul_nonneg c.2 h

end Published3.Coxeter
