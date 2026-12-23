/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Solutions

/-!
# The solutions of a relation with the square of a matrix of non-zero trace

Let `R₁ c² R₂ = 1` be a relation whose other words do not involve the letter `c`.  The square of the
matrix `C` at `c` is then a polynomial `D` in the other matrices, and `C` is `D + 1` divided by the
trace of `C`.  So a homogeneous polynomial in `C` is, up to a power of this trace, a polynomial in
the other matrices, and the solutions behave as a double cover of an irreducible set.

## Main definitions and results

* `FurtherNotions.SurfaceCharacters.IsSquareSolution c R₁ R₂ X`: the solutions.
* `FurtherNotions.SurfaceCharacters.eval_eq_zero_of_isSquareSolution`: a factor which does not involve
  the letter can be cancelled.
-/

open Matrix CharacterVariety MvPolynomial

namespace FurtherNotions.SurfaceCharacters

/-- The square of a matrix of determinant one, plus the identity, is a multiple of the matrix. -/
theorem mul_self_add_one {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.det = 1) :
    C * C + 1 = C.trace • C := by
  rw [mul_self_eq_trace_smul_sub_det_smul_one, hC, one_smul, sub_add_cancel]

/-- A matrix of determinant one whose trace is not `-2` is a square. -/
theorem exists_mul_self_eq {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : D.det = 1) {t : ℂ}
    (ht : D.trace + 2 = t * t) (ht0 : t ≠ 0) :
    (t⁻¹ • (D + 1)).det = 1 ∧ (t⁻¹ • (D + 1)) * (t⁻¹ • (D + 1)) = D ∧
      (t⁻¹ • (D + 1)).trace = t := by
  have h2 : (D + 1).det = t * t := by
    rw [← ht]
    rw [det_fin_two] at hD ⊢
    simp only [Matrix.add_apply, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
      add_zero, one_ne_zero, trace_fin_two]
    linear_combination hD
  refine ⟨?_, ?_, ?_⟩
  · rw [det_smul_fin_two, h2]
    field_simp
  · have h3 : (D + 1) * (D + 1) = (t * t) • D := by
      rw [← ht, add_smul, ← mul_self_add_one hD, two_smul]
      noncomm_ring
    rw [smul_mul_smul_comm, h3, smul_smul, show t⁻¹ * t⁻¹ * (t * t) = 1 by field_simp, one_smul]
  · rw [trace_smul, trace_add, trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat, ht]
    field_simp

variable {α : Type*}

/-- A family of matrices of determinant one which solves the relation `R₁ c² R₂ = 1` and whose
matrix at `c` has non-zero trace. -/
structure IsSquareSolution (c : α) (R₁ R₂ : List (α × Bool))
    (X : α → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The determinants are one. -/
  det : ∀ a, (X a).det = 1
  /-- The relation holds. -/
  rel : listMatrix X R₁ * (X c * X c) * listMatrix X R₂ = 1
  /-- The matrix of the square has non-zero trace. -/
  ne : (X c).trace ≠ 0

variable {c d : α} {R₁ R₂ : List (α × Bool)}

/-- The square of the matrix at `c` is determined by the other matrices of a solution. -/
theorem IsSquareSolution.mul_self_eq {X : α → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsSquareSolution c R₁ R₂ X) :
    X c * X c = (listMatrix X R₂ * listMatrix X R₁).adjugate := by
  have h1 : (listMatrix X R₁).adjugate * (listMatrix X R₁ * (X c * X c) * listMatrix X R₂) *
      (listMatrix X R₂).adjugate = (listMatrix X R₁).adjugate * (listMatrix X R₂).adjugate := by
    rw [h.rel, mul_one]
  rw [adjugate_mul_distrib, ← h1, mul_assoc (listMatrix X R₁),
    ← mul_assoc (listMatrix X R₁).adjugate, adjugate_mul, det_listMatrix h.det, one_smul, one_mul,
    mul_assoc, mul_adjugate, det_listMatrix h.det, one_smul, mul_one]

/-- **A factor which does not involve the square can be cancelled.**  If the product of a polynomial
`κ` which does not involve the matrix at `c` with a polynomial `f` vanishes at the solutions, and
`κ` does not vanish at one of them, then `f` vanishes at the solutions. -/
theorem eval_eq_zero_of_isSquareSolution [DecidableEq α] (hcd : c ≠ d) (hR₁ : ∀ p ∈ R₁, p.1 ≠ c)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ c) {κ f : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hκ : ∀ X M, eval (coordinates (Function.update X c M)) κ = eval (coordinates X) κ)
    {X₀ : α → Matrix (Fin 2) (Fin 2) ℂ} (hX₀ : IsSquareSolution c R₁ R₂ X₀)
    (hκ₀ : eval (coordinates X₀) κ ≠ 0)
    (h : ∀ X, IsSquareSolution c R₁ R₂ X → eval (coordinates X) κ * eval (coordinates X) f = 0)
    {X : α → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsSquareSolution c R₁ R₂ X) :
    eval (coordinates X) f = 0 := by
  obtain ⟨N, F, hF, hF'⟩ := exists_parity hcd f
  let G : Bool → MvPolynomial (α × Fin 2 × Fin 2) ℂ := fun ε => ∑ δ, F ε δ
  have hG : ∀ ε s (X : α → Matrix (Fin 2) (Fin 2) ℂ),
      eval (coordinates (Function.update X c (s • X c))) (G ε) =
        s ^ (2 * N + ε.toNat) * eval (coordinates X) (G ε) := fun ε s X => by
    have h1 : Function.update X c (s • X c) = scale c d s 1 X := by
      funext e
      by_cases hed : e = d
      · rw [hed, scale_right, one_smul, Function.update_of_ne hcd.symm]
      · rw [scale, Function.update_of_ne hed]
    simp only [G, map_sum, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by rw [hF ε δ, one_pow, mul_one]
  have hsum : ∀ X : α → Matrix (Fin 2) (Fin 2) ℂ, (∀ a, (X a).det = 1) →
      eval (coordinates X) f = eval (coordinates X) (G false) + eval (coordinates X) (G true) :=
    fun X hX => by
      rw [hF' X (hX c) (hX d), Fintype.sum_bool, add_comm]
      simp only [G, map_sum]
  have key : ∀ ε, eval (coordinates X) (G ε) = 0 := by
    intro ε
    by_contra hε
    choose Y hY hY0 hY1 using fun a =>
      exists_curve (⟨X a, hX.det a⟩ : SpecialLinearGroup (Fin 2) ℂ) ⟨X₀ a, hX₀.det a⟩
    have hY0' : (fun a => (Y a 0).1) = X := funext fun a => by rw [hY0]
    have hY1' : (fun a => (Y a 1).1) = X₀ := funext fun a => by rw [hY1]
    let D : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
      (listMatrix (fun a => (Y a z).1) R₂ * listMatrix (fun a => (Y a z).1) R₁).adjugate
    have hD : IsHolomorphicMatrix D :=
      ((IsHolomorphicMatrix.listMatrix hY R₂).mul (IsHolomorphicMatrix.listMatrix hY R₁)).adjugate
    let Ψ : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
      Function.update (fun a => (Y a z).1) c (D z + 1)
    have hΨ : ∀ a, IsHolomorphicMatrix fun z => Ψ z a := fun a => by
      by_cases ha : a = c
      · subst ha
        simp only [Ψ, Function.update_self]
        exact fun i j => (hD i j).add (differentiable_const _)
      · simp only [Ψ, Function.update_of_ne ha]
        exact hY a
    have hD0 : D 0 + 1 = (X c).trace • X c := by
      rw [← mul_self_add_one (hX.det c), hX.mul_self_eq]
      simp only [D, hY0']
    obtain ⟨z, hz⟩ := exists_mul_ne_zero
      ((differentiable_eval_coordinates hΨ (G ε)).fun_mul (hD.trace.add_const 2))
      (differentiable_eval_coordinates hY κ)
      ⟨0, by
        refine mul_ne_zero ?_ ?_
        · simp only [Ψ, hY0', hD0, hG]
          exact mul_ne_zero (pow_ne_zero _ hX.ne) hε
        · have h1 := congrArg Matrix.trace hD0
          rw [trace_add, trace_one, Fintype.card_fin, Nat.cast_ofNat, trace_smul] at h1
          rw [h1]
          exact mul_ne_zero hX.ne hX.ne⟩
      ⟨1, by rwa [hY1']⟩
    obtain ⟨⟨hGz, hDz⟩, hκz⟩ : (eval (coordinates (Ψ z)) (G ε) ≠ 0 ∧ (D z).trace + 2 ≠ 0) ∧
        eval (coordinates fun a => (Y a z).1) κ ≠ 0 := by
      simpa only [mul_ne_zero_iff] using hz
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self ((D z).trace + 2)
    have ht0 : t ≠ 0 := fun h => hDz (by rw [ht, h, mul_zero])
    have hdetY : ∀ a, ((fun a => (Y a z).1) a).det = 1 := fun a => (Y a z).2
    have hdetD : (D z).det = 1 := by
      simp only [D, det_adjugate, det_mul, det_listMatrix hdetY]
      simp
    obtain ⟨hC1, hC2, hC3⟩ := exists_mul_self_eq hdetD ht ht0
    set C := t⁻¹ • (D z + 1) with hC
    -- the two solutions with these other matrices
    have hsol : ∀ s : ℂ, s * s = 1 →
        IsSquareSolution c R₁ R₂ (Function.update (fun a => (Y a z).1) c (s • C)) := by
      intro s hs
      refine ⟨fun a => ?_, ?_, ?_⟩
      · by_cases ha : a = c
        · rw [ha, Function.update_self, det_smul_fin_two, pow_two, hs, one_mul, hC1]
        · rw [Function.update_of_ne ha]
          exact hdetY a
      · rw [listMatrix_congr fun p hp => Function.update_of_ne (hR₁ p hp) _ _,
          listMatrix_congr fun p hp => Function.update_of_ne (hR₂ p hp) _ _, Function.update_self,
          smul_mul_smul_comm, hs, one_smul, hC2]
        exact mul_adjugate_mul_mul_eq_one (det_listMatrix hdetY R₁) (det_listMatrix hdetY R₂)
      · rw [Function.update_self, trace_smul, hC3, smul_eq_mul]
        exact mul_ne_zero (fun h => by rw [h, mul_zero] at hs; exact zero_ne_one hs) ht0
    have hval : ∀ s : ℂ, s * s = 1 →
        eval (coordinates (Function.update (fun a => (Y a z).1) c (s • C))) f = 0 := fun s hs => by
      have h1 := h _ (hsol s hs)
      rw [hκ] at h1
      exact (mul_eq_zero.1 h1).resolve_left hκz
    have h1 := hval 1 (by norm_num)
    have h2 := hval (-1) (by norm_num)
    set W := Function.update (fun a => (Y a z).1) c C with hW
    have hWs : ∀ s : ℂ, Function.update (fun a => (Y a z).1) c (s • C) =
        Function.update W c (s • W c) := fun s => by
      rw [hW, Function.update_self, Function.update_idem]
    rw [hsum _ (hsol 1 (by norm_num)).det, hWs, hG, hG] at h1
    rw [hsum _ (hsol (-1) (by norm_num)).det, hWs, hG, hG] at h2
    have hGW : eval (coordinates W) (G ε) = 0 := by
      simp only [Bool.toNat_false, Bool.toNat_true, add_zero, one_pow, one_mul, pow_succ, pow_mul,
        mul_neg, mul_one, neg_mul] at h1 h2
      cases ε
      · linear_combination (h1 + h2) / 2
      · linear_combination (h1 - h2) / 2
    refine hGz ?_
    have h3 : Ψ z = Function.update W c (t • W c) := by
      rw [hW, Function.update_self, Function.update_idem, hC, smul_smul, mul_inv_cancel₀ ht0,
        one_smul]
    rw [h3, hG, hGW, mul_zero]
  rw [hsum X hX.det, key, key, add_zero]

end FurtherNotions.SurfaceCharacters
