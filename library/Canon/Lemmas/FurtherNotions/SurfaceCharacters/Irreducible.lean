/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Handle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The solutions with a handle that does not commute form an irreducible set

The result of `Canon.Lemmas.FurtherNotions.SurfaceCharacters.Handle` is extended from the polynomials
which do not see the signs of the matrices `A` and `B` of the handle to all polynomials.  A matrix
with two distinct eigenvalues commutes with a curve of matrices of determinant one from the identity
to its negative.  If `B` is such a matrix, multiplying `A` by the curve leads from a solution to the
one with the opposite sign of `A` through solutions with the same commutator; likewise for `A`.

## Main results

* `FurtherNotions.SurfaceCharacters.exists_torus`: the curve.
* `FurtherNotions.SurfaceCharacters.eval_eq_zero_of_isEven_mul`: an even factor can be cancelled.
* `FurtherNotions.SurfaceCharacters.eq_zero_or_eq_zero_of_mul`: the solutions form an irreducible set.
-/

open Matrix CharacterVariety MvPolynomial

namespace FurtherNotions.SurfaceCharacters

/-- **The torus through the identity which commutes with a matrix.**  A matrix of determinant one
with two distinct eigenvalues commutes with an entire curve of matrices of determinant one which
runs through the identity and changes its sign after the time `π i`. -/
theorem exists_torus {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det = 1) (hτ : B.trace ^ 2 ≠ 4) :
    ∃ T : ℂ → Matrix (Fin 2) (Fin 2) ℂ, IsHolomorphicMatrix T ∧ T 0 = 1 ∧
      (∀ w, (T w).det = 1) ∧ (∀ w, T w * B = B * T w) ∧
      ∀ w, T (w + Real.pi * Complex.I) = -T w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (B.trace ^ 2 - 4)
  have hd0 : d ≠ 0 := fun h => hτ (by rw [h, mul_zero, sub_eq_zero] at hd; exact hd)
  let p : ℂ → ℂ := fun w => ((B.trace + d) / 2 * Complex.exp (-w) -
    (B.trace - d) / 2 * Complex.exp w) / d
  let q : ℂ → ℂ := fun w => (Complex.exp w - Complex.exp (-w)) / d
  have hp : Differentiable ℂ p := by fun_prop
  have hq : Differentiable ℂ q := by fun_prop
  refine ⟨fun w => p w • 1 + q w • B, fun i j => ?_, ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · exact (hp.mul (differentiable_const _)).add (hq.mul (differentiable_const _))
  · have h1 : p 0 = 1 := by
      simp only [p, neg_zero, Complex.exp_zero, mul_one]
      field_simp
      ring
    have h2 : q 0 = 0 := by simp [q]
    simp [h1, h2]
  · have hE : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
    have h1 : (p w • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q w • B).det =
        p w ^ 2 + p w * q w * B.trace + q w ^ 2 * B.det := by
      rw [det_fin_two, det_fin_two, trace_fin_two]
      simp
      ring
    rw [h1, hB]
    simp only [p, q]
    field_simp
    generalize Complex.exp w = E at *
    generalize Complex.exp (-w) = E' at *
    linear_combination (2 * E * E' - E' ^ 2 - E ^ 2) * hd + 4 * d ^ 2 * hE
  · rw [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      mul_smul_comm]
  · have h1 : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have h2 : Complex.exp (-(w + Real.pi * Complex.I)) = -Complex.exp (-w) := by
      rw [Complex.exp_neg, h1, Complex.exp_neg, inv_neg]
    have h3 : p (w + Real.pi * Complex.I) = -p w := by
      simp only [p, h1, h2]
      ring
    have h4 : q (w + Real.pi * Complex.I) = -q w := by
      simp only [q, h1, h2]
      ring
    change p (w + _) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + q (w + _) • B = -(p w • 1 + q w • B)
    rw [h3, h4, neg_smul, neg_smul, neg_add]

/-- If a polynomial vanishes at one of any two points of an entire curve whose parameters differ by
a constant `u`, then it vanishes along the curve. -/
theorem eval_eq_zero_of_curve {α : Type*} {Y : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ c, IsHolomorphicMatrix fun z => Y z c) (u : ℂ)
    {f : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (h : ∀ w, eval (coordinates (Y w)) f * eval (coordinates (Y (w + u))) f = 0) (w : ℂ) :
    eval (coordinates (Y w)) f = 0 := by
  by_contra hw
  have hd := differentiable_eval_coordinates hY f
  obtain ⟨z, hz⟩ := exists_mul_ne_zero hd (hd.comp (differentiable_id.add_const u)) ⟨w, hw⟩
    ⟨w - u, by
      change eval (coordinates (Y (w - u + u))) f ≠ 0
      rwa [sub_add_cancel]⟩
  exact hz (h z)

variable {α : Type*} [DecidableEq α] {a b : α} {R₁ R₂ : List (α × Bool)}

/-- **Changing the sign of the first matrix of the handle.**  If `f(X) f(X') = 0` for every
solution `X`, where `X'` has the opposite sign at `a`, then `f` vanishes at the solutions whose
matrix at `b` has two distinct eigenvalues. -/
theorem eval_eq_zero_of_scale_left (hab : a ≠ b) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) {f : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (h : ∀ X, IsHandleSolution a b R₁ R₂ X →
      eval (coordinates X) f * eval (coordinates (scale a b (-1) 1 X)) f = 0)
    {X : α → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsHandleSolution a b R₁ R₂ X)
    (hτ : (X b).trace ^ 2 ≠ 4) : eval (coordinates X) f = 0 := by
  obtain ⟨T, hT, hT0, hTdet, hTB, hTu⟩ := exists_torus (hX.det b) hτ
  let Y : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ := fun w => Function.update X a (X a * T w)
  have hYa : ∀ w, Y w a = X a * T w := fun w => Function.update_self ..
  have hYc : ∀ w c, c ≠ a → Y w c = X c := fun w c hc => Function.update_of_ne hc ..
  have hYsol : ∀ w, IsHandleSolution a b R₁ R₂ (Y w) := fun w => by
    refine hX.congr hR₁ hR₂ (fun c hca _ => hYc w c hca) ?_ ?_ ?_
    · rw [hYa, det_mul, hX.det, hTdet, mul_one]
    · rw [hYc w b hab.symm, hX.det]
    · rw [hYa, hYc w b hab.symm, adjugate_mul_distrib, mul_assoc (X a), hTB, ← mul_assoc (X a),
        mul_assoc (X a * X b), ← mul_assoc (T w), mul_adjugate, hTdet, one_smul, one_mul]
  have hYhol : ∀ c, IsHolomorphicMatrix fun z => Y z c := fun c => by
    by_cases hc : c = a
    · subst hc
      simp only [hYa]
      exact IsHolomorphicMatrix.mul (fun i j => differentiable_const _) hT
    · simp only [hYc _ c hc]
      exact fun i j => differentiable_const _
  have hYu : ∀ w, Y (w + Real.pi * Complex.I) = scale a b (-1) 1 (Y w) := fun w => by
    funext c
    by_cases hca : c = a
    · rw [hca, scale_left hab, hYa, hYa, hTu, mul_neg, neg_smul, one_smul]
    · rw [hYc _ c hca]
      by_cases hcb : c = b
      · rw [hcb, scale_right, one_smul, hYc w b hab.symm]
      · rw [scale_of_ne hca hcb, hYc w c hca]
  have hY0 : Y 0 = X := by
    simp only [Y, hT0, mul_one, Function.update_eq_self]
  rw [← hY0]
  exact eval_eq_zero_of_curve hYhol (Real.pi * Complex.I)
    (fun w => by rw [hYu]; exact h _ (hYsol w)) 0

/-- **Changing the sign of the second matrix of the handle.**  If `f(X) f(X') = 0` for every
solution `X`, where `X'` has the opposite sign at `b`, then `f` vanishes at the solutions whose
matrix at `a` has two distinct eigenvalues. -/
theorem eval_eq_zero_of_scale_right (hab : a ≠ b) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) {f : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (h : ∀ X, IsHandleSolution a b R₁ R₂ X →
      eval (coordinates X) f * eval (coordinates (scale a b 1 (-1) X)) f = 0)
    {X : α → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsHandleSolution a b R₁ R₂ X)
    (hτ : (X a).trace ^ 2 ≠ 4) : eval (coordinates X) f = 0 := by
  obtain ⟨T, hT, hT0, hTdet, hTA, hTu⟩ := exists_torus (hX.det a) hτ
  let Y : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ := fun w => Function.update X b (X b * T w)
  have hYb : ∀ w, Y w b = X b * T w := fun w => Function.update_self ..
  have hYc : ∀ w c, c ≠ b → Y w c = X c := fun w c hc => Function.update_of_ne hc ..
  have hTA' : ∀ w, T w * (X a).adjugate = (X a).adjugate * T w := fun w => by
    have h1 : (X a).adjugate * (T w * X a) * (X a).adjugate =
        (X a).adjugate * (X a * T w) * (X a).adjugate := by rw [hTA]
    rw [← mul_assoc (X a).adjugate (X a), adjugate_mul, hX.det, one_smul, one_mul,
      mul_assoc (X a).adjugate, mul_assoc (T w), mul_adjugate, hX.det, one_smul, mul_one] at h1
    exact h1.symm
  have hYsol : ∀ w, IsHandleSolution a b R₁ R₂ (Y w) := fun w => by
    refine hX.congr hR₁ hR₂ (fun c _ hcb => hYc w c hcb) ?_ ?_ ?_
    · rw [hYc w a hab, hX.det]
    · rw [hYb, det_mul, hX.det, hTdet, mul_one]
    · rw [hYb, hYc w a hab, adjugate_mul_distrib, ← mul_assoc (X a), mul_assoc (X a * X b), hTA',
        ← mul_assoc (X a * X b), mul_assoc (X a * X b * (X a).adjugate), ← mul_assoc (T w),
        mul_adjugate, hTdet, one_smul, one_mul]
  have hYhol : ∀ c, IsHolomorphicMatrix fun z => Y z c := fun c => by
    by_cases hc : c = b
    · subst hc
      simp only [hYb]
      exact IsHolomorphicMatrix.mul (fun i j => differentiable_const _) hT
    · simp only [hYc _ c hc]
      exact fun i j => differentiable_const _
  have hYu : ∀ w, Y (w + Real.pi * Complex.I) = scale a b 1 (-1) (Y w) := fun w => by
    funext c
    by_cases hcb : c = b
    · rw [hcb, scale_right, hYb, hYb, hTu, mul_neg, neg_smul, one_smul]
    · rw [hYc _ c hcb]
      by_cases hca : c = a
      · rw [hca, scale_left hab, one_smul, hYc w a hab]
      · rw [scale_of_ne hca hcb, hYc w c hcb]
  have hY0 : Y 0 = X := by
    simp only [Y, hT0, mul_one, Function.update_eq_self]
  rw [← hY0]
  exact eval_eq_zero_of_curve hYhol (Real.pi * Complex.I)
    (fun w => by rw [hYu]; exact h _ (hYsol w)) 0

/-- **An even factor can be cancelled.**  If the product of an even polynomial `κ` with a polynomial
`f` vanishes at the solutions, and `κ` does not vanish at one of them, then `f` vanishes at the
solutions. -/
theorem eval_eq_zero_of_isEven_mul (hab : a ≠ b) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) {κ f : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hκ : IsEven a b R₁ R₂ κ) {X₀ : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hX₀ : IsHandleSolution a b R₁ R₂ X₀) (hκ₀ : eval (coordinates X₀) κ ≠ 0)
    (h : ∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) κ * eval (coordinates X) f = 0)
    {X : α → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsHandleSolution a b R₁ R₂ X) :
    eval (coordinates X) f = 0 := by
  obtain ⟨N, F, hF, hsum, havg⟩ := exists_parity_average hab f
  have hzero : ∀ ε δ, ∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) (F ε δ) = 0 := by
    intro ε δ
    have heven : IsEven a b R₁ R₂ (F ε δ ^ 2) := fun X _ σ τ => by
      rw [map_pow, map_pow, hF ε δ, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, pow_mul,
        mul_comm _ 2, pow_mul, pow_two (sgn σ), pow_two (sgn τ), sgn_mul_self, sgn_mul_self,
        one_pow, one_pow, one_mul, one_mul]
    have hprod : ∀ X, IsHandleSolution a b R₁ R₂ X →
        eval (coordinates X) κ * eval (coordinates X) (F ε δ ^ 2) = 0 := fun X hX => by
      have h1 : eval (coordinates X) κ * (4 * eval (coordinates X) (F ε δ)) = 0 := by
        rw [havg X (hX.det a) (hX.det b) ε δ, Finset.mul_sum]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun τ _ => ?_
        rw [← hκ X hX σ τ, mul_left_comm,
          h _ (hX.scale hab hR₁ hR₂ (sgn_mul_self σ) (sgn_mul_self τ)), mul_zero]
      rw [map_pow]
      linear_combination (eval (coordinates X) (F ε δ) / 4) * h1
    rcases eq_zero_or_eq_zero_of_isEven hab hR₁ hR₂ hκ heven hprod with h1 | h1
    · exact absurd (h1 X₀ hX₀) hκ₀
    · intro X hX
      have h2 := h1 X hX
      rwa [map_pow, pow_eq_zero_iff two_ne_zero] at h2
  rw [hsum X (hX.det a) (hX.det b)]
  exact Finset.sum_eq_zero fun ε _ => Finset.sum_eq_zero fun δ _ => hzero ε δ X hX

/-- The polynomial whose value at a family is the value of `f` at the family with the matrices of
two letters multiplied by scalars. -/
noncomputable def twist (a b : α) (s t : ℂ) (f : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :
    MvPolynomial (α × Fin 2 × Fin 2) ℂ :=
  aeval (fun q => if q.1 = b then C t * X q else if q.1 = a then C s * X q else X q) f

/-- The value of the polynomial with scalars. -/
theorem eval_twist (hab : a ≠ b) (s t : ℂ) (f : MvPolynomial (α × Fin 2 × Fin 2) ℂ)
    (X : α → Matrix (Fin 2) (Fin 2) ℂ) :
    eval (coordinates X) (twist a b s t f) = eval (coordinates (scale a b s t X)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [twist]
  | add p q hp hq =>
    rw [twist] at hp hq ⊢
    rw [map_add, map_add, hp, hq, map_add]
  | mul_X p q hp =>
    rw [twist] at hp ⊢
    rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
    congr 1
    obtain ⟨c, i, j⟩ := q
    by_cases hcb : c = b
    · subst hcb
      simp [coordinates, scale_right]
    · by_cases hca : c = a
      · subst hca
        simp [coordinates, scale_left hab, hab]
      · simp [coordinates, scale_of_ne hca hcb, hca, hcb]

/-- Multiplying by scalars twice is multiplying by their products. -/
theorem scale_scale (hab : a ≠ b) (s t s' t' : ℂ) (X : α → Matrix (Fin 2) (Fin 2) ℂ) :
    scale a b s t (scale a b s' t' X) = scale a b (s * s') (t * t') X := by
  funext c
  by_cases hcb : c = b
  · rw [hcb, scale_right, scale_right, scale_right, smul_smul]
  · by_cases hca : c = a
    · rw [hca, scale_left hab, scale_left hab, scale_left hab, smul_smul]
    · rw [scale_of_ne hca hcb, scale_of_ne hca hcb, scale_of_ne hca hcb]

/-- **The solutions with a handle that does not commute form an irreducible set.**  Suppose that
some solution has a matrix with distinct eigenvalues at `a`, and some solution at `b`.  If the
product of two polynomials vanishes at the solutions, then one of the two does. -/
theorem eq_zero_or_eq_zero_of_mul (hab : a ≠ b) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) {X₁ X₂ : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hX₁ : IsHandleSolution a b R₁ R₂ X₁) (hτ₁ : (X₁ a).trace ^ 2 ≠ 4)
    (hX₂ : IsHandleSolution a b R₁ R₂ X₂) (hτ₂ : (X₂ b).trace ^ 2 ≠ 4)
    {f g : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hfg : ∀ X, IsHandleSolution a b R₁ R₂ X →
      eval (coordinates X) f * eval (coordinates X) g = 0) :
    (∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) f = 0) ∨
      ∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) g = 0 := by
  -- the product of the values at the four families with signs
  let norm : MvPolynomial (α × Fin 2 × Fin 2) ℂ → MvPolynomial (α × Fin 2 × Fin 2) ℂ := fun f =>
    f * twist a b 1 (-1) f * (twist a b (-1) 1 f * twist a b (-1) (-1) f)
  have hnorm : ∀ f X, eval (coordinates X) (norm f) =
      eval (coordinates X) f * eval (coordinates (scale a b 1 (-1) X)) f *
        (eval (coordinates (scale a b (-1) 1 X)) f *
          eval (coordinates (scale a b (-1) (-1) X)) f) := fun f X => by
    simp only [norm, map_mul, eval_twist hab]
  have hone : ∀ X : α → Matrix (Fin 2) (Fin 2) ℂ, scale a b 1 1 X = X := fun X => by simp [scale]
  have heven : ∀ f, IsEven a b R₁ R₂ (norm f) := fun f X _ σ τ => by
    rw [hnorm, hnorm]
    cases σ <;> cases τ <;> simp only [sgn, cond_true, cond_false, scale_scale hab, mul_one,
      mul_neg, neg_neg, hone] <;> ring
  -- the trace conditions are even
  let κ : α → MvPolynomial (α × Fin 2 × Fin 2) ℂ := fun c => (generatorMatrix ℂ c).trace ^ 2 - C 4
  have hκ : ∀ c X, eval (coordinates X) (κ c) = (X c).trace ^ 2 - 4 := fun c X => by
    simp [κ, generatorMatrix, coordinates, trace_fin_two]
  have hκeven : ∀ c, c = a ∨ c = b → IsEven a b R₁ R₂ (κ c) := fun c hc X _ σ τ => by
    rw [hκ, hκ]
    rcases hc with rfl | rfl
    · rw [scale_left hab, trace_smul, smul_eq_mul, mul_pow, pow_two (sgn σ), sgn_mul_self, one_mul]
    · rw [scale_right, trace_smul, smul_eq_mul, mul_pow, pow_two (sgn τ), sgn_mul_self, one_mul]
  -- a polynomial whose norm vanishes at the solutions vanishes there
  have key : ∀ f, (∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) (norm f) = 0) →
      ∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) f = 0 := by
    intro f hf
    have h1 : ∀ X, IsHandleSolution a b R₁ R₂ X →
        eval (coordinates X) (f * twist a b 1 (-1) f) = 0 := fun X hX =>
      eval_eq_zero_of_isEven_mul hab hR₁ hR₂ (hκeven b (Or.inr rfl)) hX₂
        (by rw [hκ]; exact sub_ne_zero.2 hτ₂) (fun Y hY => by
          by_cases hτ : (Y b).trace ^ 2 = 4
          · rw [hκ, hτ, sub_self, zero_mul]
          · refine mul_eq_zero_of_right _
              (eval_eq_zero_of_scale_left hab hR₁ hR₂ (fun Z hZ => ?_) hY hτ)
            have h2 := hf Z hZ
            rw [hnorm] at h2
            simp only [map_mul, eval_twist hab, scale_scale hab, mul_one, one_mul]
            exact h2) hX
    exact fun X hX =>
      eval_eq_zero_of_isEven_mul hab hR₁ hR₂ (hκeven a (Or.inl rfl)) hX₁
        (by rw [hκ]; exact sub_ne_zero.2 hτ₁) (fun Y hY => by
          by_cases hτ : (Y a).trace ^ 2 = 4
          · rw [hκ, hτ, sub_self, zero_mul]
          · refine mul_eq_zero_of_right _
              (eval_eq_zero_of_scale_right hab hR₁ hR₂ (fun Z hZ => ?_) hY hτ)
            have h2 := h1 Z hZ
            rwa [map_mul, eval_twist hab] at h2) hX
  refine (eq_zero_or_eq_zero_of_isEven hab hR₁ hR₂ (heven f) (heven g) fun X hX => ?_).imp
    (key f) (key g)
  rw [hnorm, hnorm]
  linear_combination (eval (coordinates (scale a b 1 (-1) X)) f *
    (eval (coordinates (scale a b (-1) 1 X)) f * eval (coordinates (scale a b (-1) (-1) X)) f) *
    (eval (coordinates (scale a b 1 (-1) X)) g * (eval (coordinates (scale a b (-1) 1 X)) g *
      eval (coordinates (scale a b (-1) (-1) X)) g))) * hfg X hX

end FurtherNotions.SurfaceCharacters
