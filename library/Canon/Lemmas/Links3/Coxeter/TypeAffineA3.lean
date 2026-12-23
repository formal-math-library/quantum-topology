/-
The affine Coxeter group of type `Ã₃` in coordinates.
-/
import Canon.Lemmas.Links3.Coxeter.TypeAffineA2

/-!
# The affine Coxeter group of type `Ã₃` in coordinates

The Coxeter diagram is a square with the vertices `0, 1, 2, 3`.  This file gives the action of the
generators and of the Coxeter element `s₀ s₂ s₁ s₃` on the canonical representation, the bilinear
form, and some roots.

* `Published3.Coxeter.typeAffineA₃`: the Coxeter matrix.
* `Published3.Coxeter.coxeterA₃`: the Coxeter element `s₀ s₂ s₁ s₃`.
* `Published3.Coxeter.exists_int_typeAffineA₃`: the roots have integral coordinates.
* `Published3.Coxeter.mem_rootSystem_typeAffineA₃`: the roots `(k + 1, k + 1, k, k)` and
  `(k, k + 1, k + 1, k)`.
-/

namespace Published3.Coxeter

/-- The Coxeter matrix of type `Ã₃`. -/
def typeAffineA₃ : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 2, 3; 3, 1, 3, 2; 2, 3, 1, 3; 3, 2, 3, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- The Coxeter element `s₀ s₂ s₁ s₃` of type `Ã₃`. -/
def coxeterA₃ : typeAffineA₃.Group :=
  typeAffineA₃.simple 0 * typeAffineA₃.simple 2 * typeAffineA₃.simple 1 * typeAffineA₃.simple 3

/-- The Cartan matrix of type `Ã₃`. -/
theorem geometricCartanMatrix_typeAffineA₃ (i j : Fin 4) :
    typeAffineA₃.geometricCartanMatrix i j = if i = j then 2 else if i = j + 2 then 0 else -1 := by
  have h : typeAffineA₃ i j = if i = j then 1 else if i = j + 2 then 2 else 3 := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [CoxeterMatrix.geometricCartanMatrix, Matrix.of_apply, h]
  split_ifs <;> simp_all

/-- The four generators of type `Ã₃` in coordinates. -/
theorem simple_typeAffineA₃ (a b c d : ℝ) :
    typeAffineA₃.titsRepresentation (typeAffineA₃.simple 0) ![a, b, c, d] =
        ![b + d - a, b, c, d] ∧
      typeAffineA₃.titsRepresentation (typeAffineA₃.simple 1) ![a, b, c, d] =
        ![a, a + c - b, c, d] ∧
      typeAffineA₃.titsRepresentation (typeAffineA₃.simple 2) ![a, b, c, d] =
        ![a, b, b + d - c, d] ∧
      typeAffineA₃.titsRepresentation (typeAffineA₃.simple 3) ![a, b, c, d] =
        ![a, b, c, a + c - d] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext t <;> rw [CoxeterMatrix.titsRepresentation_simple_apply'] <;>
    fin_cases t <;> simp [Fin.sum_univ_four, geometricCartanMatrix_typeAffineA₃] <;> ring

/-- The Coxeter element of type `Ã₃` in coordinates. -/
theorem coxeterA₃_apply (a b c d : ℝ) :
    typeAffineA₃.titsRepresentation coxeterA₃ ![a, b, c, d] =
      ![a + 2 * c - b - d, a + c - b, 2 * a + c - b - d, a + c - d] := by
  rw [coxeterA₃, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply, (simple_typeAffineA₃ _ _ _ _).2.2.2, (simple_typeAffineA₃ _ _ _ _).2.1,
    (simple_typeAffineA₃ _ _ _ _).2.2.1, (simple_typeAffineA₃ _ _ _ _).1]
  funext t
  fin_cases t <;> simp <;> ring

/-- The bilinear form of type `Ã₃` in coordinates. -/
theorem bilinearForm_typeAffineA₃ (a b c d x y z t : ℝ) :
    bilinearForm typeAffineA₃ ![a, b, c, d] ![x, y, z, t] =
      a * x + b * y + c * z + d * t - ((a + c) * (y + t) + (b + d) * (x + z)) / 2 := by
  rw [bilinearForm_apply]
  simp [Fin.sum_univ_four, geometricCartanMatrix_typeAffineA₃]
  ring

/-- The roots of type `Ã₃` have integral coordinates. -/
theorem exists_int_typeAffineA₃ {α : Fin 4 → ℝ} (h : α ∈ rootSystem typeAffineA₃) :
    ∃ x y z t : ℤ, α = ![(x : ℝ), y, z, t] := by
  obtain ⟨w, s, rfl⟩ := h
  induction w using typeAffineA₃.toCoxeterSystem.simple_induction_left with
  | one =>
    refine ⟨if s = 0 then 1 else 0, if s = 1 then 1 else 0, if s = 2 then 1 else 0,
      if s = 3 then 1 else 0, ?_⟩
    rw [root, map_one, Module.End.one_apply]
    funext t
    fin_cases s <;> fin_cases t <;> simp
  | mul_simple_left w i ih =>
    obtain ⟨x, y, z, t, h⟩ := ih
    rw [root, map_mul, Module.End.mul_apply, typeAffineA₃.toCoxeterSystem_simple]
    rw [root] at h
    rw [h]
    obtain ⟨h0, h1, h2, h3⟩ := simple_typeAffineA₃ x y z t
    fin_cases i
    · exact ⟨y + t - x, y, z, t, by push_cast; exact h0⟩
    · exact ⟨x, x + z - y, z, t, by push_cast; exact h1⟩
    · exact ⟨x, y, y + t - z, t, by push_cast; exact h2⟩
    · exact ⟨x, y, z, x + z - t, by push_cast; exact h3⟩

/-- The vectors `(k + 1, k + 1, k, k)` and `(k, k + 1, k + 1, k)` are roots of type `Ã₃`. -/
theorem mem_rootSystem_typeAffineA₃ (k : ℤ) :
    ![(k : ℝ) + 1, k + 1, k, k] ∈ rootSystem typeAffineA₃ ∧
      ![(k : ℝ), k + 1, k + 1, k] ∈ rootSystem typeAffineA₃ := by
  have h0 := fun a b c d => (simple_typeAffineA₃ a b c d).1
  have h1 := fun a b c d => (simple_typeAffineA₃ a b c d).2.1
  have h2 := fun a b c d => (simple_typeAffineA₃ a b c d).2.2.1
  have hr (a b c d : ℝ) : typeAffineA₃.titsRepresentation (typeAffineA₃.simple 0 *
      typeAffineA₃.simple 1 * typeAffineA₃.simple 0) ![a, b, c, d] =
        ![c + d - b, c + d - a, c, d] := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h0, h1, h0]
    funext t
    fin_cases t <;> simp <;> ring
  have hr' (a b c d : ℝ) : typeAffineA₃.titsRepresentation (typeAffineA₃.simple 1 *
      typeAffineA₃.simple 2 * typeAffineA₃.simple 1) ![a, b, c, d] =
        ![a, a + d - c, a + d - b, d] := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h2, h1]
    funext t
    fin_cases t <;> simp <;> ring
  induction k using Int.induction_on with
  | zero =>
    have h := map_mem_rootSystem (typeAffineA₃.simple 0) (M := typeAffineA₃) ⟨1, 1, rfl⟩
    have h' := map_mem_rootSystem (typeAffineA₃.simple 2) (M := typeAffineA₃) ⟨1, 1, rfl⟩
    have he : root typeAffineA₃ 1 1 = ![0, 1, 0, 0] := by
      rw [root, map_one, Module.End.one_apply]
      funext t
      fin_cases t <;> simp
    rw [he, h0] at h
    rw [he, h2] at h'
    exact ⟨by simpa using h, by simpa using h'⟩
  | succ k ih =>
    have h := map_mem_rootSystem (typeAffineA₃.simple 0 * typeAffineA₃.simple 1 *
      typeAffineA₃.simple 0) (map_mem_rootSystem coxeterA₃ ih.1)
    have h' := map_mem_rootSystem (typeAffineA₃.simple 1 * typeAffineA₃.simple 2 *
      typeAffineA₃.simple 1) (map_mem_rootSystem coxeterA₃ ih.2)
    rw [coxeterA₃_apply, hr] at h
    rw [coxeterA₃_apply, hr'] at h'
    constructor
    · convert h using 1
      funext t
      fin_cases t <;> simp <;> ring
    · convert h' using 1
      funext t
      fin_cases t <;> simp <;> ring
  | pred k ih =>
    have h := map_mem_rootSystem coxeterA₃ (map_mem_rootSystem (typeAffineA₃.simple 0 *
      typeAffineA₃.simple 1 * typeAffineA₃.simple 0) ih.1)
    have h' := map_mem_rootSystem coxeterA₃ (map_mem_rootSystem (typeAffineA₃.simple 1 *
      typeAffineA₃.simple 2 * typeAffineA₃.simple 1) ih.2)
    rw [hr, coxeterA₃_apply] at h
    rw [hr', coxeterA₃_apply] at h'
    constructor
    · convert h using 1
      funext t
      fin_cases t <;> simp <;> ring
    · convert h' using 1
      funext t
      fin_cases t <;> simp <;> ring

end Published3.Coxeter
