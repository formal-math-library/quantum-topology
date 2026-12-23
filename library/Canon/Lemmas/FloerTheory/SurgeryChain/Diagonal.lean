/-
Changing the diagonal of an integral matrix one step at a time without losing the determinant.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-!
# Walking along the diagonal

Let `B` be a square integral matrix and add a variable diagonal `f`.  The determinant is affine in
each entry of `f`, with the principal minor of the complementary indices as its slope.  So if all
these minors vanish, each entry may be changed by one without changing the determinant, and a
property which descends along such steps and holds wherever the determinant and some minor are not
zero holds wherever the determinant is not zero: otherwise it would fail for every diagonal, but
for some diagonal the determinant and a minor are both not zero.

## Main results

* `FloerTheory.SurgeryChain.det_add_diagonal_update`: the determinant is affine in each entry.
* `FloerTheory.SurgeryChain.induction_diagonal`: the induction.
-/

open Matrix Polynomial

namespace FloerTheory.SurgeryChain

variable {n : ℕ}

/-- The determinant is affine in each diagonal entry, the slope being a principal minor. -/
theorem det_add_diagonal_update (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (f : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) (δ : ℤ) :
    (B + diagonal (Function.update f i (f i + δ))).det =
      (B + diagonal f).det + δ * ((B + diagonal f).submatrix i.succAbove i.succAbove).det := by
  set A := B + diagonal f
  have h : B + diagonal (Function.update f i (f i + δ)) =
      A.updateRow i (A i + δ • Pi.single i (1 : ℤ)) := by
    ext a b
    rcases eq_or_ne a i with rfl | ha
    · rcases eq_or_ne a b with rfl | hb
      · simp [A, add_assoc]
      · simp [A, hb, hb.symm]
    · simp [A, ha, Matrix.diagonal_apply]
  rw [h, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, ← adjugate_apply,
    adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
  simp

/-- Some diagonal gives both the determinant and the last principal minor a value other than
zero. -/
theorem exists_det_add_diagonal_ne_zero (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    ∃ f : Fin (n + 1) → ℤ, (B + diagonal f).det ≠ 0 ∧
      ((B + diagonal f).submatrix (Fin.last n).succAbove (Fin.last n).succAbove).det ≠ 0 := by
  set S := B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove
  have hne : (-B).charpoly * (-S).charpoly ≠ 0 :=
    ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero
  obtain ⟨t, ht⟩ := (finite_setOfPred_isRoot hne).exists_notMem
  obtain ⟨h₁, h₂⟩ : (-B).charpoly.eval t ≠ 0 ∧ (-S).charpoly.eval t ≠ 0 := by
    simpa [Polynomial.IsRoot, not_or] using ht
  have heval : ∀ (m : ℕ) (C : Matrix (Fin m) (Fin m) ℤ),
      (-C).charpoly.eval t = (C + diagonal fun _ => t).det := fun m C => by
    rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm, scalar_apply]
  rw [heval] at h₁ h₂
  refine ⟨fun _ => t, h₁, ?_⟩
  rwa [submatrix_add, Pi.add_apply, Pi.add_apply,
    submatrix_diagonal _ _ Fin.succAbove_right_injective]

/-- A set of diagonals closed under steps in either direction along each axis contains every
diagonal, if it contains one. -/
theorem mem_of_forall_step {ι : Type*} [Fintype ι] [DecidableEq ι] {S : (ι → ℤ) → Prop}
    (hS : ∀ f, S f → ∀ i δ, δ = 1 ∨ δ = -1 → S (Function.update f i (f i + δ)))
    {f : ι → ℤ} (hf : S f) (g : ι → ℤ) : S g := by
  have hset : ∀ f, S f → ∀ i (v : ℤ), S (Function.update f i v) := by
    intro f hf i v
    obtain ⟨m, rfl⟩ : ∃ m, v = f i + m := ⟨v - f i, by ring⟩
    induction m using Int.induction_on with
    | zero => rwa [add_zero, Function.update_eq_self]
    | succ m ih => simpa [add_assoc] using hS _ ih i 1 (Or.inl rfl)
    | pred m ih => simpa [add_assoc, sub_eq_add_neg] using hS _ ih i (-1) (Or.inr rfl)
  suffices h : ∀ s : Finset ι, S (s.piecewise g f) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert j s _ ih =>
    rw [Finset.piecewise_insert]
    exact hset _ ih j _

/-- **Induction along the diagonal.**  A property which holds where the determinant and a
principal minor are not zero, and descends along steps where all minors vanish, holds wherever
the determinant is not zero. -/
theorem induction_diagonal (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    {Q : (Fin (n + 1) → ℤ) → Prop}
    (hminor : ∀ (f : Fin (n + 1) → ℤ) (i : Fin (n + 1)), (B + diagonal f).det ≠ 0 →
      ((B + diagonal f).submatrix i.succAbove i.succAbove).det ≠ 0 → Q f)
    (hstep : ∀ (f : Fin (n + 1) → ℤ) i δ, δ = 1 ∨ δ = -1 → (B + diagonal f).det ≠ 0 →
      (B + diagonal (Function.update f i (f i + δ))).det ≠ 0 →
      Q (Function.update f i (f i + δ)) → Q f)
    {f : Fin (n + 1) → ℤ} (hf : (B + diagonal f).det ≠ 0) : Q f := by
  by_contra hQ
  obtain ⟨g, hg, hg'⟩ := exists_det_add_diagonal_ne_zero B
  refine (mem_of_forall_step (S := fun f => ¬ Q f ∧ (B + diagonal f).det ≠ 0) ?_ ⟨hQ, hf⟩ g).1
    (hminor g _ hg hg')
  rintro f ⟨hQ, hf⟩ i δ hδ
  have hd : (B + diagonal (Function.update f i (f i + δ))).det ≠ 0 := by
    rw [det_add_diagonal_update]
    by_cases hm : ((B + diagonal f).submatrix i.succAbove i.succAbove).det = 0
    · rwa [hm, mul_zero, add_zero]
    · exact absurd (hminor f i hf hm) hQ
  exact ⟨fun h => hQ (hstep f i δ hδ hf hd h), hd⟩

end FloerTheory.SurgeryChain
