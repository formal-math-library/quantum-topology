/-
Bounds on the antisymmetrised product of the direction forms.
-/
import Canon.Lemmas.Jacobi.Convergence.Form
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Bounds on the product of the direction forms

The solid angle form at `y` sees its arguments modulo `y` and is at most the product of their
sizes divided by `‖y‖²`.  So the antisymmetrised product of these forms on vectors whose images
are, modulo the differences, at most a constant times their lengths is bounded, and it is small
if each of its terms has a small factor.  On a triangular family of vectors it is the product of
the diagonal times its value on the basis.

## Main results

* `Jacobi.Universality.pairForm_triangular`: the value on a triangular family.
* `Jacobi.Universality.abs_pairForm_le`: the bound.
* `Jacobi.Universality.abs_pairForm_le_of_column`: one small vector.
* `Jacobi.Universality.abs_pairForm_le_of_card`: more small vectors than large rows.
-/

open Manifold
open scoped Nat

noncomputable section

namespace Jacobi.Universality

open Convergence (Space pairForm pairForm_apply solidAngleForm_rescale solidAngleForm_apply)

/-- The solid angle form at `y` on two vectors of sizes `α ‖y‖` and `β ‖y‖` modulo `y` is at most
`α β`. -/
theorem abs_solidAngleForm_le {y A B : Space} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∃ l : ℝ, ‖A - l • y‖ ≤ α * ‖y‖) (hB : ∃ l : ℝ, ‖B - l • y‖ ≤ β * ‖y‖) :
    |solidAngleForm y ![A, B]| ≤ α * β := by
  obtain ⟨l, hl⟩ := hA
  obtain ⟨m, hm⟩ := hB
  rcases eq_or_ne y 0 with rfl | hy
  · rw [solidAngleForm_apply]
    simpa using mul_nonneg hα hβ
  have h1 := solidAngleForm_rescale one_pos (-l) (-m) y A B
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1
  have hvol : |spaceVolume ![y, A - l • y, B - m • y]| ≤ ‖y‖ * (α * ‖y‖) * (β * ‖y‖) := by
    have : Fact (Module.finrank ℝ Space = 3) := ⟨finrank_euclideanSpace_fin⟩
    refine ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.abs_volumeForm_apply_le
      ![y, A - l • y, B - m • y]).trans ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    gcongr
  have hy' : (0 : ℝ) < ‖y‖ := norm_pos_iff.2 hy
  have h4 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have hpos : 0 < 4 * Real.pi * ‖y‖ ^ 3 := by positivity
  rw [← h1, solidAngleForm_apply, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  refine hvol.trans ?_
  calc ‖y‖ * (α * ‖y‖) * (β * ‖y‖) = 1 * (‖y‖ ^ 3 * (α * β)) := by ring
    _ ≤ 4 * Real.pi * (‖y‖ ^ 3 * (α * β)) := by gcongr
    _ = 4 * Real.pi * ‖y‖ ^ 3 * (α * β) := by ring

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

/-- The value on a triangular family of vectors is the product of the diagonal times the value
on the basis. -/
theorem pairForm_triangular (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (b : Module.Basis H ℝ M) (idx : H → ℕ) (q : H → M)
    (hq : ∀ a a', b.repr (q a) a' ≠ 0 → a' = a ∨ idx a < idx a') :
    pairForm hp hT y L q = (∏ a, b.repr (q a) a) * pairForm hp hT y L b := by
  conv_lhs => rw [(pairForm hp hT y L).eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm, Module.Basis.det_apply, Matrix.det_apply]
  congr 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm H)]
  · simp [Module.Basis.toMatrix_apply]
  · intro σ _ hσ
    obtain ⟨a, ha⟩ : ∃ a, b.repr (q a) (σ a) = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := not_forall.1 fun h => hσ (Equiv.ext h)
      have hle : ∀ x, idx x ≤ idx (σ x) := fun x => by
        rcases hq x (σ x) (hne x) with h | h
        · rw [h]
        · exact h.le
      have hlt : ∑ x, idx x < ∑ x, idx (σ x) := Finset.sum_lt_sum (fun x _ => hle x)
        ⟨a, Finset.mem_univ _, (hq a (σ a) (hne a)).resolve_left ha⟩
      exact hlt.ne (Equiv.sum_comp σ idx).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rwa [Module.Basis.toMatrix_apply]), smul_zero]
  · simp

variable {y : H → Space} {L : H → M →ₗ[ℝ] Space} {w : H → M} {Λ G : ℝ}

/-- The product is bounded if the images of the vectors are, modulo the differences, at most `Λ`
times their lengths. -/
theorem abs_pairForm_le (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hw : ∀ h a, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ Λ * ‖y h‖) :
    |pairForm hp hT y L w| ≤ ((Fintype.card H)! : ℝ) * max 1 Λ ^ (2 * Fintype.card H) := by
  rw [pairForm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hw' : ∀ h a, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ max 1 Λ * ‖y h‖ := fun h a => by
    obtain ⟨l, hl⟩ := hw h a
    exact ⟨l, hl.trans (by gcongr; exact le_max_right _ _)⟩
  have h1 : (1 : ℝ) ≤ max 1 Λ := le_max_left _ _
  refine (Finset.sum_le_card_nsmul _ _ (max 1 Λ ^ (2 * Fintype.card H)) fun σ _ => ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul])
  rw [abs_mul, show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul,
    Finset.abs_prod]
  calc ∏ h ∈ T, |solidAngleForm (y h) ![L h (w (σ h)), L h (w (σ (p h)))]|
      ≤ ∏ _h ∈ T, max 1 Λ ^ 2 := Finset.prod_le_prod (fun h _ => abs_nonneg _) fun h _ =>
        (abs_solidAngleForm_le (by linarith) (by linarith) (hw' h _) (hw' h _)).trans_eq
          (sq _).symm
    _ ≤ max 1 Λ ^ (2 * Fintype.card H) := by
      rw [Finset.prod_const, ← pow_mul]
      exact pow_le_pow_right₀ h1 (by gcongr; exact Finset.card_le_univ _)

/-- The product is small if each of its terms has a factor with a small slot. -/
theorem abs_pairForm_le_of_forall_perm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hw : ∀ h a, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ Λ * ‖y h‖) (hG0 : 0 ≤ G)
    (hG : ∀ σ : Equiv.Perm H, ∃ h ∈ T,
      (∃ l : ℝ, ‖L h (w (σ h)) - l • y h‖ ≤ G * ‖y h‖) ∨
        ∃ l : ℝ, ‖L h (w (σ (p h))) - l • y h‖ ≤ G * ‖y h‖) :
    |pairForm hp hT y L w| ≤ ((Fintype.card H)! : ℝ) * max 1 Λ ^ (2 * Fintype.card H) * G := by
  rw [pairForm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hw' : ∀ h a, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ max 1 Λ * ‖y h‖ := fun h a => by
    obtain ⟨l, hl⟩ := hw h a
    exact ⟨l, hl.trans (by gcongr; exact le_max_right _ _)⟩
  have h1 : (1 : ℝ) ≤ max 1 Λ := le_max_left _ _
  refine (Finset.sum_le_card_nsmul _ _ (max 1 Λ ^ (2 * Fintype.card H) * G) fun σ _ => ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc])
  rw [abs_mul, show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul,
    Finset.abs_prod]
  obtain ⟨h₀, hh₀, hsmall⟩ := hG σ
  rw [← Finset.mul_prod_erase _ _ hh₀]
  have hfac : |solidAngleForm (y h₀) ![L h₀ (w (σ h₀)), L h₀ (w (σ (p h₀)))]| ≤ max 1 Λ * G := by
    rcases hsmall with h | h
    · exact (abs_solidAngleForm_le hG0 (by linarith) h (hw' h₀ _)).trans_eq (mul_comm _ _)
    · exact abs_solidAngleForm_le (by linarith) hG0 (hw' h₀ _) h
  calc _ ≤ max 1 Λ * G * ∏ _h ∈ T.erase h₀, max 1 Λ ^ 2 :=
        mul_le_mul hfac (Finset.prod_le_prod (fun h _ => abs_nonneg _) fun h _ =>
          (abs_solidAngleForm_le (by linarith) (by linarith) (hw' h _) (hw' h _)).trans_eq
            (sq _).symm) (Finset.prod_nonneg fun h _ => abs_nonneg _) (by positivity)
    _ = max 1 Λ ^ (1 + 2 * (T.erase h₀).card) * G := by
      rw [Finset.prod_const, ← pow_mul, pow_add, pow_one]
      ring
    _ ≤ max 1 Λ ^ (2 * Fintype.card H) * G := by
      have hc := Finset.card_erase_of_mem hh₀
      have hle := Finset.card_le_univ T
      have hpos := Finset.card_pos.2 ⟨h₀, hh₀⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hG0

/-- The product is small if the image of one of the vectors is small in every row. -/
theorem abs_pairForm_le_of_column (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hw : ∀ h a, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ Λ * ‖y h‖) (hG0 : 0 ≤ G) (a₀ : H)
    (hcol : ∀ h, ∃ l : ℝ, ‖L h (w a₀) - l • y h‖ ≤ G * ‖y h‖) :
    |pairForm hp hT y L w| ≤ ((Fintype.card H)! : ℝ) * max 1 Λ ^ (2 * Fintype.card H) * G := by
  refine abs_pairForm_le_of_forall_perm hp hT hw hG0 fun σ => ?_
  by_cases h : σ.symm a₀ ∈ T
  · exact ⟨_, h, Or.inl (by rw [σ.apply_symm_apply]; exact hcol _)⟩
  · exact ⟨p (σ.symm a₀), (hT _).2 (by rwa [hp]),
      Or.inr (by rw [hp, σ.apply_symm_apply]; exact hcol _)⟩

/-- The product is small if more vectors than there are rows in `inner` have small images in all
other rows, the differences and maps of the two halves of an edge being opposite. -/
theorem abs_pairForm_le_of_card (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hy : ∀ h, y (p h) = -y h) (hL : ∀ h, L (p h) = -L h)
    (hw : ∀ h a, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ Λ * ‖y h‖) (hG0 : 0 ≤ G)
    (inner cols : Finset H) (hcard : inner.card < cols.card)
    (hcol : ∀ h ∉ inner, ∀ a ∈ cols, ∃ l : ℝ, ‖L h (w a) - l • y h‖ ≤ G * ‖y h‖) :
    |pairForm hp hT y L w| ≤ ((Fintype.card H)! : ℝ) * max 1 Λ ^ (2 * Fintype.card H) * G := by
  refine abs_pairForm_le_of_forall_perm hp hT hw hG0 fun σ => ?_
  obtain ⟨h, hσ, hin⟩ : ∃ h, σ h ∈ cols ∧ h ∉ inner := by
    by_contra hne
    push Not at hne
    refine absurd (Finset.card_le_card_of_injOn σ.symm (fun a ha => hne _ ?_)
      σ.symm.injective.injOn) (not_le.2 hcard)
    rwa [σ.apply_symm_apply]
  by_cases h0 : h ∈ T
  · exact ⟨h, h0, Or.inl (hcol h hin _ hσ)⟩
  · refine ⟨p h, (hT _).2 (by rwa [hp]), Or.inr ?_⟩
    obtain ⟨l, hl⟩ := hcol h hin _ hσ
    refine ⟨l, ?_⟩
    rw [hp, hy, hL, norm_neg, LinearMap.neg_apply, smul_neg, ← neg_sub', norm_neg]
    exact hl

end Jacobi.Universality
