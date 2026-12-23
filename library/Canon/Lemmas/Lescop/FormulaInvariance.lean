/-
Lescop's surgery sum under renumbering and changes of sign.
-/
import Canon.Lemmas.Lescop.FormulaSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The surgery sum under renumbering and changes of sign

Renumbering the components of a link permutes the rows and columns of its linking matrix, and
reversing a component changes the sign of a row and of the column with it.  Neither changes the
minors of the matrix or the figure-eight linking, so neither changes the surgery sum when the
coefficients `ζ` follow the components.

## Main results

* `Lescop.figureEightOn_eq_figureEightLinking`: any numbering gives the figure-eight linking.
* `Lescop.formulaSum_conj`: the surgery sum of a renumbered and re-signed matrix.
-/

noncomputable section

namespace Lescop

variable {ι κ : Type*}

/-- The weight of a cycle in a re-signed, renumbered matrix. -/
theorem cycleWeight_conj {R : Type*} [CommRing R] {E : Matrix ι ι R} {E' : Matrix κ κ R}
    (e : κ → ι) (d : κ → R) (hd : ∀ a, d a * d a = 1)
    (h : ∀ a b, E' a b = d a * E (e a) (e b) * d b) (l : List κ) :
    cycleWeight E' l = cycleWeight E (l.map e) := by
  have key : ∀ l₁ l₂ : List κ, l₁.length = l₂.length →
      (List.zipWith (fun a b => E' a b) l₁ l₂).prod = (l₁.map d).prod * (l₂.map d).prod *
        (List.zipWith (fun i j => E i j) (l₁.map e) (l₂.map e)).prod := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ hl; rw [List.eq_nil_of_length_eq_zero hl.symm]; simp
    | cons a l₁ ih =>
      rintro (_ | ⟨b, l₂⟩) hl
      · simp at hl
      · simp only [List.map_cons, List.zipWith_cons_cons, List.prod_cons]
        rw [ih l₂ (by simpa using hl), h a b]
        ring
  unfold cycleWeight
  rw [key _ _ (List.length_rotate l 1).symm, List.map_rotate, List.map_rotate,
    ((l.map d).rotate_perm 1).prod_eq]
  have hsq : (l.map d).prod * (l.map d).prod = 1 := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.prod_cons, mul_mul_mul_comm, hd, ih, one_mul]
  rw [hsq, one_mul]

/-- The figure-eight linking of a re-signed, renumbered matrix. -/
theorem figureEightLinking_conj {m n : ℕ} {E : Matrix (Fin n) (Fin n) ℤ}
    {E' : Matrix (Fin m) (Fin m) ℤ} (e : Fin m ≃ Fin n) (d : Fin m → ℤ)
    (hd : ∀ a, d a * d a = 1) (h : ∀ a b, E' a b = d a * E (e a) (e b) * d b) :
    figureEightLinking E' = figureEightLinking E := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  refine congrArg₂ (· + ·) ?_ rfl
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun σ => Finset.sum_congr rfl fun k _ => ?_
  rw [cycleWeight_conj e d hd h, cycleWeight_conj e d hd h, List.map_append, List.map_take,
    List.map_take, List.map_drop, List.map_ofFn]
  rfl

/-- Any numbering of a set of indices gives its figure-eight linking. -/
theorem figureEightOn_eq_figureEightLinking (E : Matrix ι ι ℤ) (J : Finset ι) {k : ℕ}
    (f : Fin k ≃ J) :
    figureEightOn E J = figureEightLinking (E.submatrix (fun a => (f a : ι)) fun a => f a) :=
  figureEightLinking_conj (J.equivFin.symm.trans f.symm) (fun _ => 1) (fun _ => one_mul 1)
    fun a b => by simp

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The determinant of a re-signed, renumbered matrix. -/
theorem det_conj {E : Matrix ι ι ℤ} {E' : Matrix κ κ ℤ} (e : κ ≃ ι) (d : κ → ℤ)
    (hd : ∀ a, d a * d a = 1) (h : ∀ a b, E' a b = d a * E (e a) (e b) * d b) :
    E'.det = E.det := by
  have hE' : E' = Matrix.diagonal d * E.submatrix e e * Matrix.diagonal d := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, h]
  rw [hE', Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_submatrix_equiv_self,
    mul_comm (∏ a, d a) E.det, mul_assoc, ← Finset.prod_mul_distrib]
  simp [hd]

/-- **The surgery sum of a re-signed, renumbered matrix.** -/
theorem formulaSum_conj {E : Matrix ι ι ℤ} {E' : Matrix κ κ ℤ} (e : κ ≃ ι) (d : κ → ℤ)
    (hd : ∀ a, d a * d a = 1) (h : ∀ a b, E' a b = d a * E (e a) (e b) * d b)
    {ζ : Finset ι → ℚ} {ζ' : Finset κ → ℚ} (hζ : ∀ J, J.Nonempty → ζ' J = ζ (J.map e.toEmbedding)) :
    formulaSum E' ζ' = formulaSum E ζ := by
  refine Finset.sum_equiv e.finsetCongr (fun J => by simp [Equiv.finsetCongr_apply])
    fun J hJ => ?_
  rw [Finset.mem_filter] at hJ
  rw [Equiv.finsetCongr_apply, hζ J hJ.2, Finset.card_map]
  have hdet : (E'.submatrix (Subtype.val : {i // i ∉ J} → κ) Subtype.val).det =
      (E.submatrix (Subtype.val : {i // i ∉ J.map e.toEmbedding} → ι) Subtype.val).det :=
    det_conj (Equiv.subtypeEquiv e fun a => by simp) (fun a => d a) (fun a => hd a)
      fun a b => by simp [h]
  let f : Fin J.card ≃ (J.map e.toEmbedding : Finset ι) :=
    J.equivFin.symm.trans (Equiv.subtypeEquiv e fun a => by simp)
  rw [hdet, figureEightOn_eq_figureEightLinking E (J.map e.toEmbedding) f]
  congr 4
  exact congrArg _ (figureEightLinking_conj (Equiv.refl _) (fun a => d (J.equivFin.symm a))
    (fun a => hd _) fun a b => by simp [h, f])

end Lescop
