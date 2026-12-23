/-
Ng's lemma on the Burau representation inside the action on cords.
-/
import Canon.KnotContact.BraidAction
import Mathlib.Tactic

/-!
# The matrices of a braid and Burau's representation

At the values of the cords that make all entries of the matrix `A` of the knot DGA proportional to
`1 - μ`, with weights on the strands, the matrices `Φ^L` and `Φ^R` of a word are the product of
Burau's matrices of the letters at `μ`, respectively transposed at `μ⁻¹`, up to diagonal factors.

* `KnotContact.burauPoint`, `KnotContact.burauLetter`, `KnotContact.matrices_burau_word`.
-/

namespace KnotContact

open FreeAlgebra Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The value of the cords at `μ` and the weights `v`: all entries of `A` are proportional. -/
def burauPoint (μ : K) (v : Fin n → Kˣ) : CordAlgebra K (Fin n) →ₐ[K] K :=
  FreeAlgebra.lift K fun p =>
    (if p.1.1 < p.1.2 then 1 - μ else -((1 - μ) / μ)) * (v p.1.1 : K) / (v p.1.2 : K)

theorem burauPoint_cord (μ : K) (v : Fin n → Kˣ) (i j : Fin n) :
    burauPoint μ v (cord K i j) = if i = j then 0 else
      (if i < j then 1 - μ else -((1 - μ) / μ)) * (v i : K) / (v j : K) := by
  by_cases h : i = j <;> simp [burauPoint, cord, h]

/-- Burau's matrix of a letter at `t`. -/
def burauLetter (t : K) : Fin (n - 1) × Bool → Matrix (Fin n) (Fin n) K
  | (k, true) => blockMatrix (letterFst k) (letterSnd k) (1 - t) t 1 0
  | (k, false) => blockMatrix (letterFst k) (letterSnd k) 0 1 t⁻¹ (1 - t⁻¹)

/-- The weights after a letter. -/
def letterWeights (μ : Kˣ) (v : Fin n → Kˣ) : Fin (n - 1) × Bool → Fin n → Kˣ
  | (k, true) => fun i => if i = letterFst k then v (letterSnd k) * μ⁻¹
      else if i = letterSnd k then v (letterFst k) else v i
  | (k, false) => fun i => if i = letterFst k then v (letterSnd k)
      else if i = letterSnd k then v (letterFst k) * μ else v i

private theorem strands_cases (k : Fin (n - 1)) (i : Fin n) :
    i = letterFst k ∨ i = letterSnd k ∨
      (i ≠ letterFst k ∧ i ≠ letterSnd k ∧
        (i < letterFst k ∧ i < letterSnd k ∧ ¬ letterFst k < i ∧ ¬ letterSnd k < i ∨
          ¬ i < letterFst k ∧ ¬ i < letterSnd k ∧ letterFst k < i ∧ letterSnd k < i)) := by
  simp only [letterFst, letterSnd, Fin.ext_iff, Fin.lt_def, ne_eq]
  omega

private theorem letterFst_lt (k : Fin (n - 1)) : (letterFst k : Fin n) < letterSnd k ∧
    ¬ (letterSnd k : Fin n) < letterFst k ∧ (letterFst k : Fin n) ≠ letterSnd k ∧
    (letterSnd k : Fin n) ≠ letterFst k := by
  simp only [letterFst, letterSnd, Fin.ext_iff, Fin.lt_def, ne_eq]
  omega

theorem burauPoint_letter (μ : Kˣ) (v : Fin n → Kˣ) (g : Fin (n - 1) × Bool) :
    (burauPoint (μ : K) v).comp (letterAction K n g) =
        burauPoint (μ : K) (letterWeights μ v g) := by
  obtain ⟨k, b⟩ := g
  apply FreeAlgebra.hom_ext
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨h₁, h₂, h₃, h₄⟩ := letterFst_lt k
  have hμ : (μ : K) ≠ 0 := μ.ne_zero
  have hv : ∀ m, (v m : K) ≠ 0 := fun m => (v m).ne_zero
  have he : ∀ u, burauPoint (μ : K) u (ι K ⟨(i, j), hij⟩) =
      (if i < j then 1 - (μ : K) else -((1 - (μ : K)) / μ)) * (u i : K) / (u j : K) := fun u => by
    simp [burauPoint]
  simp only [Function.comp_apply, AlgHom.comp_apply]
  rw [he]
  cases b <;>
    simp only [letterAction, FreeAlgebra.lift_ι_apply, crossingImage, inverseCrossingImage,
      letterWeights] <;>
    rcases strands_cases k i with rfl | rfl | ⟨a₁, a₂, ⟨a₃, a₄, a₅, a₆⟩ | ⟨a₃, a₄, a₅, a₆⟩⟩ <;>
    rcases strands_cases k j with rfl | rfl | ⟨c₁, c₂, ⟨c₃, c₄, c₅, c₆⟩ | ⟨c₃, c₄, c₅, c₆⟩⟩ <;>
    first
      | exact absurd rfl hij
      | (simp [burauPoint_cord, *, Units.val_inv_eq_inv_val, eq_comm] <;>
          (try field_simp) <;> (try ring))

set_option linter.unnecessarySeqFocus false in
theorem leftMatrix_letter (μ : Kˣ) (v : Fin n → Kˣ) (g : Fin (n - 1) × Bool) :
    (letterLeft K n g).map (burauPoint (μ : K) v) =
      diagonal (fun i => (letterWeights μ v g i : K)) * burauLetter (μ : K) g *
        diagonal (fun i => ((v i)⁻¹ : Kˣ).1) := by
  obtain ⟨k, b⟩ := g
  obtain ⟨h₁, h₂, h₃, h₄⟩ := letterFst_lt k
  have hμ : (μ : K) ≠ 0 := μ.ne_zero
  have hv : ∀ m, (v m : K) ≠ 0 := fun m => (v m).ne_zero
  ext i j
  rw [Matrix.map_apply, mul_diagonal, diagonal_mul]
  cases b <;>
    simp only [letterLeft, burauLetter, blockMatrix, letterWeights] <;>
    rcases strands_cases k i with rfl | rfl | ⟨a₁, a₂, -⟩ <;>
    rcases strands_cases k j with rfl | rfl | ⟨c₁, c₂, -⟩ <;>
    simp [burauPoint_cord, *, Units.val_inv_eq_inv_val, Ne.symm] <;>
    (try split_ifs) <;> (try subst_vars) <;> (try simp [*]) <;> (try field_simp) <;>
    (try ring)

set_option linter.unnecessarySeqFocus false in
theorem rightMatrix_letter (μ : Kˣ) (v : Fin n → Kˣ) (g : Fin (n - 1) × Bool) :
    (letterRight K n g).map (burauPoint (μ : K) v) =
      diagonal (fun i => (v i : K)) * (burauLetter (μ : K)⁻¹ g).transpose *
        diagonal (fun i => ((letterWeights μ v g i)⁻¹ : Kˣ).1) := by
  obtain ⟨k, b⟩ := g
  obtain ⟨h₁, h₂, h₃, h₄⟩ := letterFst_lt k
  have hμ : (μ : K) ≠ 0 := μ.ne_zero
  have hv : ∀ m, (v m : K) ≠ 0 := fun m => (v m).ne_zero
  ext i j
  rw [Matrix.map_apply, mul_diagonal, diagonal_mul, transpose_apply]
  cases b <;>
    simp only [letterRight, burauLetter, blockMatrix, letterWeights] <;>
    rcases strands_cases k i with rfl | rfl | ⟨a₁, a₂, -⟩ <;>
    rcases strands_cases k j with rfl | rfl | ⟨c₁, c₂, -⟩ <;>
    simp [burauPoint_cord, *, Units.val_inv_eq_inv_val, Ne.symm] <;>
    (try split_ifs) <;> (try subst_vars) <;> (try contradiction) <;> (try simp [*]) <;>
    (try field_simp) <;> (try ring)

/-- The weights after a word. -/
def wordWeights (μ : Kˣ) : (Fin n → Kˣ) → List (Fin (n - 1) × Bool) → Fin n → Kˣ
  | v, [] => v
  | v, g :: w => wordWeights μ (letterWeights μ v g) w

/-- **Ng's lemma**: at `burauPoint μ v` the braid moves the weights, `Φ^L` is Burau's product at `μ`
and `Φ^R` the transposed one at `μ⁻¹`, up to the diagonal matrices of the weights. -/
theorem matrices_burau_word (μ : Kˣ) (v : Fin n → Kˣ) (w : List (Fin (n - 1) × Bool)) :
    let v' := wordWeights μ v w
    (burauPoint (μ : K) v).comp (braidAction K n w) = burauPoint (μ : K) v' ∧
      (leftMatrix K n w).map (burauPoint (μ : K) v) =
        diagonal (fun i => (v' i : K)) * (w.reverse.map (burauLetter (μ : K))).prod *
          diagonal (fun i => ((v i)⁻¹ : Kˣ).1) ∧
      (rightMatrix K n w).map (burauPoint (μ : K) v) =
        diagonal (fun i => (v i : K)) * ((w.reverse.map (burauLetter (μ : K)⁻¹)).prod).transpose *
          diagonal (fun i => ((v' i)⁻¹ : Kˣ).1) := by
  induction w generalizing v with
  | nil =>
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp [wordWeights, leftMatrix, rightMatrix, Matrix.map_one]
  | cons g w ih =>
    intro v'
    simp only [v', wordWeights]
    obtain ⟨h₁, h₂, h₃⟩ := ih (letterWeights μ v g)
    have hg := burauPoint_letter μ v g
    have hd : ∀ u : Fin n → Kˣ, diagonal (fun i => ((u i)⁻¹ : Kˣ).1) *
        diagonal (fun i => (u i : K)) = 1 :=
      fun u => by simp [diagonal_mul_diagonal, diagonal_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [braidAction, ← AlgHom.comp_assoc, hg, h₁]
    · rw [leftMatrix, Matrix.map_mul, Matrix.map_map, leftMatrix_letter,
        show (⇑(burauPoint (μ : K) v) ∘ ⇑(letterAction K n g)) =
          ⇑(burauPoint (μ : K) (letterWeights μ v g)) from congrArg DFunLike.coe hg, h₂,
        List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal fun i => ((letterWeights μ v g i)⁻¹ : Kˣ).1), hd,
        Matrix.one_mul]
    · rw [rightMatrix, Matrix.map_mul, Matrix.map_map, rightMatrix_letter,
        show (⇑(burauPoint (μ : K) v) ∘ ⇑(letterAction K n g)) =
          ⇑(burauPoint (μ : K) (letterWeights μ v g)) from congrArg DFunLike.coe hg, h₃,
        List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton,
        transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal fun i => ((letterWeights μ v g i)⁻¹ : Kˣ).1), hd,
        Matrix.one_mul]

end KnotContact
