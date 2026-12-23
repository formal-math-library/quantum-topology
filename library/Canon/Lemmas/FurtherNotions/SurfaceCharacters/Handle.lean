/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.UnitaryChartReach
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Curves

/-!
# The solutions of a relation with a handle that does not commute

Let `R₁ [a, b] R₂ = 1` be a relation whose other words do not involve the letters `a` and `b` of the
handle.  The solutions in matrices of determinant one at which the matrices at `a` and `b` do not
commute are, up to the scalars of these two matrices, the values of polynomials in matrices of
determinant one (`CharacterVariety.handleChart`, `CharacterVariety.exists_handleChart_eq`).  Hence
two polynomials which do not change when the matrices of the handle change their signs, and whose
product vanishes at these solutions, do not both take a non-zero value there.

## Main definitions and results

* `FurtherNotions.SurfaceCharacters.IsHandleSolution a b R₁ R₂ X`: the solutions.
* `FurtherNotions.SurfaceCharacters.IsEven a b R₁ R₂ f`: polynomials which do not see the signs.
* `FurtherNotions.SurfaceCharacters.eq_zero_or_eq_zero_of_isEven`: the result for such polynomials.
-/

open Matrix CharacterVariety MvPolynomial

namespace FurtherNotions.SurfaceCharacters

variable {α : Type*} [DecidableEq α] {a b : α} {R₁ R₂ : List (α × Bool)}

/-- A family of matrices of determinant one which solves the relation `R₁ [a, b] R₂ = 1` and
whose matrices at `a` and `b` do not commute. -/
structure IsHandleSolution (a b : α) (R₁ R₂ : List (α × Bool))
    (X : α → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The determinants are one. -/
  det : ∀ c, (X c).det = 1
  /-- The relation holds. -/
  rel : listMatrix X R₁ * (X a * X b * (X a).adjugate * (X b).adjugate) * listMatrix X R₂ = 1
  /-- The handle does not commute. -/
  ne : X a * X b ≠ X b * X a

/-- The commutator of two matrices of determinant one is the identity exactly when they commute. -/
theorem mul_mul_adjugate_mul_adjugate_eq_one_iff {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.det = 1) (hB : B.det = 1) :
    A * B * A.adjugate * B.adjugate = 1 ↔ A * B = B * A := by
  constructor
  · intro h
    have h1 := congrArg (fun M => M * B * A) h
    simp only [one_mul] at h1
    rw [← h1, mul_assoc (A * B * A.adjugate), adjugate_mul, hB, one_smul, mul_one,
      mul_assoc (A * B), adjugate_mul, hA, one_smul, mul_one]
  · intro h
    rw [h, mul_assoc B, mul_adjugate, hA, one_smul, mul_one, mul_adjugate, hB, one_smul]

/-- A family which differs from a solution at the letters of the handle only, where it has the same
commutator, is a solution. -/
theorem IsHandleSolution.congr {X X' : α → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsHandleSolution a b R₁ R₂ X) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) (hother : ∀ c, c ≠ a → c ≠ b → X' c = X c)
    (ha : (X' a).det = 1) (hb : (X' b).det = 1)
    (hcomm : X' a * X' b * (X' a).adjugate * (X' b).adjugate =
      X a * X b * (X a).adjugate * (X b).adjugate) : IsHandleSolution a b R₁ R₂ X' where
  det c := by
    by_cases hca : c = a
    · rw [hca, ha]
    · by_cases hcb : c = b
      · rw [hcb, hb]
      · rw [hother c hca hcb, h.det]
  rel := by
    rw [listMatrix_congr fun p hp => hother p.1 (hR₁ p hp).1 (hR₁ p hp).2,
      listMatrix_congr fun p hp => hother p.1 (hR₂ p hp).1 (hR₂ p hp).2, hcomm, h.rel]
  ne hne := h.ne <| by
    rwa [← mul_mul_adjugate_mul_adjugate_eq_one_iff ha hb, hcomm,
      mul_mul_adjugate_mul_adjugate_eq_one_iff (h.det a) (h.det b)] at hne

/-- Multiplying the matrices of the handle of a solution by signs gives a solution. -/
theorem IsHandleSolution.scale {X : α → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsHandleSolution a b R₁ R₂ X) (hab : a ≠ b) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) {s t : ℂ} (hs : s * s = 1) (ht : t * t = 1) :
    IsHandleSolution a b R₁ R₂ (scale a b s t X) := by
  refine h.congr hR₁ hR₂ (fun c hca hcb => scale_of_ne hca hcb s t X) ?_ ?_ ?_
  · rw [scale_left hab, det_smul_fin_two, pow_two, hs, one_mul, h.det]
  · rw [scale_right, det_smul_fin_two, pow_two, ht, one_mul, h.det]
  · rw [scale_left hab, scale_right, adjugate_smul_fin_two, adjugate_smul_fin_two,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      show s * t * s * t = (s * s) * (t * t) by ring, hs, ht, one_mul, one_smul]

/-- A polynomial is even on the solutions: its values do not change when the matrices of the
handle change their signs. -/
def IsEven (a b : α) (R₁ R₂ : List (α × Bool)) (f : MvPolynomial (α × Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ X, IsHandleSolution a b R₁ R₂ X → ∀ σ τ,
    eval (coordinates (scale a b (sgn σ) (sgn τ) X)) f = eval (coordinates X) f

/-- An even polynomial is bihomogeneous of even degrees on the solutions. -/
theorem IsEven.exists_isBihomogeneous {f : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hf : IsEven a b R₁ R₂ f) (hab : a ≠ b) :
    ∃ (N : ℕ) (F : MvPolynomial (α × Fin 2 × Fin 2) ℂ), IsBihomogeneous a b N N F ∧
      ∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) F = eval (coordinates X) f := by
  obtain ⟨N, F, hF, -, havg⟩ := exists_parity_average hab f
  refine ⟨2 * N, F false false, hF false false, fun X hX => ?_⟩
  have h := havg X (hX.det a) (hX.det b) false false
  simp only [hf X hX, Bool.toNat_false, pow_zero, one_mul, Fintype.sum_bool] at h
  linear_combination h / 4

/-- **Even polynomials on the solutions.**  If the product of two even polynomials vanishes at the
solutions whose handle does not commute, then one of the two does. -/
theorem eq_zero_or_eq_zero_of_isEven (hab : a ≠ b) (hR₁ : ∀ p ∈ R₁, p.1 ≠ a ∧ p.1 ≠ b)
    (hR₂ : ∀ p ∈ R₂, p.1 ≠ a ∧ p.1 ≠ b) {f g : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hf : IsEven a b R₁ R₂ f) (hg : IsEven a b R₁ R₂ g)
    (hfg : ∀ X, IsHandleSolution a b R₁ R₂ X →
      eval (coordinates X) f * eval (coordinates X) g = 0) :
    (∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) f = 0) ∨
      ∀ X, IsHandleSolution a b R₁ R₂ X → eval (coordinates X) g = 0 := by
  obtain ⟨N, F, hF, hF'⟩ := hf.exists_isBihomogeneous hab
  obtain ⟨M, G, hG, hG'⟩ := hg.exists_isBihomogeneous hab
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨X₁, hX₁, hf₁⟩, ⟨X₂, hX₂, hg₂⟩⟩ := hcon
  rw [← hF' X₁ hX₁] at hf₁
  rw [← hG' X₂ hX₂] at hg₂
  obtain ⟨P₁, s₁, t₁, hs₁, ht₁, hΨ₁⟩ := exists_handleChart_eq (fun c => ⟨X₁ c, hX₁.det c⟩)
    hX₁.rel hX₁.ne
  obtain ⟨P₂, s₂, t₂, hs₂, ht₂, hΨ₂⟩ := exists_handleChart_eq (fun c => ⟨X₂ c, hX₂.det c⟩)
    hX₂.rel hX₂.ne
  choose Y hY hY0 hY1 using fun c =>
    exists_curve (⟨X₁ c, hX₁.det c⟩ : SpecialLinearGroup (Fin 2) ℂ) ⟨X₂ c, hX₂.det c⟩
  choose Q hQ hQ0 hQ1 using fun j => exists_curve (P₁ j) (P₂ j)
  let Ψ : ℂ → α → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    handleChart a b R₁ R₂ (fun c => (Y c z).1) fun j => (Q j z).1
  have hΨ : ∀ c, IsHolomorphicMatrix fun z => Ψ z c :=
    isHolomorphicMatrix_handleChart a b R₁ R₂ hY hQ
  have hΨ0 : Ψ 0 = scale a b s₁ t₁ X₁ := by
    simp only [Ψ, hY0, hQ0]
    exact hΨ₁
  have hΨ1 : Ψ 1 = scale a b s₂ t₂ X₂ := by
    simp only [Ψ, hY1, hQ1]
    exact hΨ₂
  -- an entry of the commutator of the handle which does not vanish at the first solution
  obtain ⟨i, j, hij⟩ : ∃ i j, (X₁ a * X₁ b - X₁ b * X₁ a) i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hX₁.ne (sub_eq_zero.1 (Matrix.ext hcon))
  have hκ : Differentiable ℂ fun z => (Ψ z a * Ψ z b - Ψ z b * Ψ z a) i j :=
    (((hΨ a).mul (hΨ b)).sub ((hΨ b).mul (hΨ a))) i j
  -- a parameter at which nothing vanishes
  obtain ⟨z, hz⟩ := exists_mul_ne_zero
    ((differentiable_eval_coordinates hΨ F).fun_mul (differentiable_eval_coordinates hΨ G))
    (((hΨ a).det.fun_mul (hΨ b).det).fun_mul hκ)
    (exists_mul_ne_zero (differentiable_eval_coordinates hΨ F)
      (differentiable_eval_coordinates hΨ G)
      ⟨0, by
        rw [hΨ0, hF]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs₁) (pow_ne_zero _ ht₁)) hf₁⟩
      ⟨1, by
        rw [hΨ1, hG]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs₂) (pow_ne_zero _ ht₂)) hg₂⟩)
    ⟨0, by
      change (Ψ 0 a).det * (Ψ 0 b).det * (Ψ 0 a * Ψ 0 b - Ψ 0 b * Ψ 0 a) i j ≠ 0
      rw [hΨ0, scale_left hab, scale_right, det_smul_fin_two, det_smul_fin_two, hX₁.det, hX₁.det,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_comm t₁, ← smul_sub, Matrix.smul_apply,
        mul_one, mul_one, smul_eq_mul]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs₁) (pow_ne_zero _ ht₁))
        (mul_ne_zero (mul_ne_zero hs₁ ht₁) hij)⟩
  obtain ⟨⟨hFz, hGz⟩, ⟨hAz, hBz⟩, hκz⟩ : (eval (coordinates (Ψ z)) F ≠ 0 ∧
      eval (coordinates (Ψ z)) G ≠ 0) ∧ ((Ψ z a).det ≠ 0 ∧ (Ψ z b).det ≠ 0) ∧
      (Ψ z a * Ψ z b - Ψ z b * Ψ z a) i j ≠ 0 := by
    simpa only [mul_ne_zero_iff] using hz
  -- the solution found by dividing by square roots of the determinants
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (Ψ z a).det
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_eq_mul_self (Ψ z b).det
  have hu0 : u ≠ 0 := fun h => hAz (by rw [hu, h, mul_zero])
  have hv0 : v ≠ 0 := fun h => hBz (by rw [hv, h, mul_zero])
  set D := (listMatrix (fun c => (Y c z).1) R₂ * listMatrix (fun c => (Y c z).1) R₁).adjugate
    with hD
  have hdetY : ∀ c, ((fun c => (Y c z).1) c).det = 1 := fun c => (Y c z).2
  have hdetD : D.det = 1 := by
    rw [hD, det_adjugate, det_mul, det_listMatrix hdetY, det_listMatrix hdetY]
    simp
  have hΨb : Ψ z b = handleSnd D (Q 0 z).1 (Q 1 z).1 := Function.update_self ..
  have hΨa : Ψ z a = handleFst D (Ψ z b) (Q 2 z).1 := by
    rw [hΨb]
    exact (Function.update_of_ne hab _ _).trans (Function.update_self ..)
  have hΨc : ∀ c, c ≠ a → c ≠ b → Ψ z c = (Y c z).1 := fun c hca hcb =>
    (Function.update_of_ne hcb _ _).trans (Function.update_of_ne hca _ _)
  have hcomm : Ψ z a * Ψ z b * (Ψ z a).adjugate * (Ψ z b).adjugate =
      ((Ψ z a).det * (Ψ z b).det) • D := by
    have h := handleFst_mul_mul_adjugate_mul_adjugate hdetD
      (trace_mul_handleSnd D (Q 0 z).1 (Q 1 z).1) (Q 2 z).1
    rw [← hΨb, ← hΨa] at h
    exact h
  have hW : IsHandleSolution a b R₁ R₂ (scale a b u⁻¹ v⁻¹ (Ψ z)) := by
    refine ⟨fun c => ?_, ?_, ?_⟩
    · by_cases hca : c = a
      · rw [hca, scale_left hab, det_smul_fin_two, hu]
        field_simp
      · by_cases hcb : c = b
        · rw [hcb, scale_right, det_smul_fin_two, hv]
          field_simp
        · rw [scale_of_ne hca hcb, hΨc c hca hcb]
          exact (Y c z).2
    · have e : ∀ c, c ≠ a → c ≠ b → scale a b u⁻¹ v⁻¹ (Ψ z) c = (fun c => (Y c z).1) c :=
        fun c hca hcb => by rw [scale_of_ne hca hcb, hΨc c hca hcb]
      have e₁ : listMatrix (scale a b u⁻¹ v⁻¹ (Ψ z)) R₁ = listMatrix (fun c => (Y c z).1) R₁ :=
        listMatrix_congr fun p hp => e p.1 (hR₁ p hp).1 (hR₁ p hp).2
      have e₂ : listMatrix (scale a b u⁻¹ v⁻¹ (Ψ z)) R₂ = listMatrix (fun c => (Y c z).1) R₂ :=
        listMatrix_congr fun p hp => e p.1 (hR₂ p hp).1 (hR₂ p hp).2
      rw [e₁, e₂, scale_left hab, scale_right,
        adjugate_smul_fin_two, adjugate_smul_fin_two, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, hcomm, smul_smul, hu, hv,
        show u⁻¹ * v⁻¹ * u⁻¹ * v⁻¹ * (u * u * (v * v)) = 1 by field_simp, one_smul]
      exact mul_adjugate_mul_mul_eq_one (det_listMatrix hdetY R₁) (det_listMatrix hdetY R₂)
    · intro h
      rw [scale_left hab, scale_right, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm v⁻¹] at h
      have h1 := smul_right_injective _ (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hv0)) h
      exact hκz (by rw [h1, sub_self, Matrix.zero_apply])
  have h := hfg _ hW
  rw [← hF' _ hW, ← hG' _ hW, hF, hG] at h
  have hu' := inv_ne_zero hu0
  have hv' := inv_ne_zero hv0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')) hFz)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')) hGz) h

end FurtherNotions.SurfaceCharacters
