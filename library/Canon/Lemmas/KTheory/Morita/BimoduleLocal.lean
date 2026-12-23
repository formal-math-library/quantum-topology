/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.BimoduleInner
import Mathlib.Topology.UrysohnsLemma

/-!
# The inner products of a Morita bimodule at a point

The value at a point of the inner product `_A⟪x b, y⟫` of a Morita bimodule depends only on the
value of `b` at that point.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.innerLeft_op_smul_apply_eq_smul`.
* `KTheory.CompactOperatorBundle.MoritaBimodule.innerRight_op_smul_apply_eq_zero`.
-/

noncomputable section

open MulOpposite Set
open scoped InnerProductSpace

namespace KTheory.CompactOperatorBundle

variable {G X H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- The product of a section with a continuous function on a compact space. -/
theorem exists_smul_section [CompactSpace X] (f : C(X, ℂ)) (b : τ.Sections) :
    ∃ b' : τ.Sections, ∀ q, b' q = f (τ.proj q) • b q :=
  ⟨⟨_, τ.smul_comp_proj_mem_sectionAlgebra f f.continuous ‖f‖ f.norm_coe_le_norm b.2⟩, fun _ => rfl⟩

/-- A section that is zero at a point is a limit of its products with functions that are zero at
that point. -/
theorem exists_function_smul_near [CompactSpace X] [T2Space X] {b : τ.Sections} {q : P₂}
    (hb : b q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : C(X, ℂ)) (b' : τ.Sections), f (τ.proj q) = 0 ∧ (∀ q', b' q' = f (τ.proj q') • b q') ∧
      ‖b - b'‖ ≤ ε := by
  obtain ⟨N, hN, hNb⟩ := exists_continuous_norm_eq b.isSection.1 b.isSection.2.2.1
  have hd : Disjoint {τ.proj q} {x | ε ≤ N x} := by
    rw [disjoint_singleton_left, mem_ofPred_eq, hNb, hb, norm_zero]
    exact not_le.2 hε
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    (isClosed_le continuous_const hN) hd
  let F : C(X, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  obtain ⟨b', hb'⟩ := exists_smul_section F b
  refine ⟨F, b', by simpa [F] using hf₀ rfl, hb', (Sections.norm_le hε.le).2 fun q' => ?_⟩
  have h1 : (b - b') q' = ((1 - f (τ.proj q') : ℝ) : ℂ) • b q' := by
    rw [Sections.sub_apply, hb', Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rfl
  obtain ⟨h2, h3⟩ := hf (τ.proj q')
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h3)]
  by_cases h : ε ≤ N (τ.proj q')
  · rw [hf₁ h]
    simpa using hε.le
  · rw [hNb] at h
    nlinarith [norm_nonneg (b q')]

namespace MoritaBimodule

variable {E : MoritaBimodule σ τ}

theorem norm_innerLeft_self (x : E.Carrier) : ‖E.innerLeft x x‖ = ‖x‖ ^ 2 :=
  (CStarModule.norm_sq_eq σ.Sections).symm

theorem norm_innerRight_self (x : E.Carrier) : ‖E.innerRight x x‖ = ‖x‖ ^ 2 :=
  (CStarModule.norm_sq_eq τ.Sectionsᵐᵒᵖ).symm

theorem norm_op_smul_le (b : τ.Sections) (x : E.Carrier) : ‖op b • x‖ ≤ ‖b‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← norm_innerRight_self, innerRight_smul, innerRight_smul']
  calc ‖star b * E.innerRight x x * b‖ ≤ ‖star b‖ * ‖E.innerRight x x‖ * ‖b‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg b))
    _ = (‖b‖ * ‖x‖) ^ 2 := by
        rw [norm_star, norm_innerRight_self]
        ring

theorem isPositive_innerLeft (x : E.Carrier) (p : P₁) : (E.innerLeft x x p).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).1
    ((CStarModule.inner_self_nonneg (A := σ.Sections) (x := x)) p)

theorem isPositive_innerRight (x : E.Carrier) (q : P₂) : (E.innerRight x x q).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).1
    ((CStarModule.inner_self_nonneg (A := τ.Sectionsᵐᵒᵖ) (x := x)) q)

/-- The degenerate case of the inequality of Cauchy and Schwarz at a frame. -/
theorem innerLeft_apply_eq_zero_of_self {x : E.Carrier} {p : P₁} (h : E.innerLeft x x p = 0)
    (y : E.Carrier) : E.innerLeft x y p = 0 := by
  set S := E.innerLeft x y p with hS
  have hS' : E.innerLeft y x p = star S := by
    rw [hS, ← star_innerLeft]
    rfl
  have h1 (s : ℝ) (v : H₁) : 2 * s * ‖S v‖ ^ 2 ≤ RCLike.re ⟪v, E.innerLeft y y p v⟫_ℂ := by
    have h2 := (isPositive_innerLeft (y - (s : ℂ) • E.innerLeft y x • x) p).re_inner_nonneg_right v
    have h3 : E.innerLeft (y - (s : ℂ) • E.innerLeft y x • x)
        (y - (s : ℂ) • E.innerLeft y x • x) p =
          E.innerLeft y y p - ((2 * s : ℝ) : ℂ) • (star S * S) := by
      simp only [innerLeft_sub_left, innerLeft_sub_right, innerLeft_smul_left, innerLeft_smul_right,
        innerLeft_smul, innerLeft_smul', star_innerLeft, Sections.sub_apply, Sections.smul_apply,
        Sections.mul_apply, h, hS', ← hS]
      simp
      module
    have h4 : ⟪v, (star S * S) v⟫_ℂ = ((‖S v‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    have h5 : RCLike.re (((2 * s : ℝ) : ℂ) * ((‖S v‖ ^ 2 : ℝ) : ℂ)) = 2 * s * ‖S v‖ ^ 2 := by
      rw [← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    rw [h3, sub_apply, smul_apply, inner_sub_right, inner_smul_right, h4, map_sub, h5] at h2
    exact sub_nonneg.1 h2
  refine ContinuousLinearMap.ext fun v => norm_eq_zero.1 (by_contra fun h => ?_)
  have h2 : 0 < ‖S v‖ ^ 2 := by positivity
  set d := RCLike.re ⟪v, E.innerLeft y y p v⟫_ℂ
  have h3 := h1 ((d + 1) / (2 * ‖S v‖ ^ 2)) v
  rw [show 2 * ((d + 1) / (2 * ‖S v‖ ^ 2)) * ‖S v‖ ^ 2 = d + 1 by field_simp] at h3
  linarith

/-- The functions on `X` pass through the inner product with values in the sections of `σ`. -/
theorem innerLeft_op_smul_apply_of_function [CompactSpace X] (p : P₁) {f : C(X, ℂ)}
    {b b' : τ.Sections} (hb : ∀ q, b' q = f (τ.proj q) • b q) (x y : E.Carrier) :
    E.innerLeft (op b' • x) y p = f (σ.proj p) • E.innerLeft (op b • x) y p := by
  obtain ⟨T, hT⟩ := exists_smul_section f (E.innerLeft (op b • x) y)
  set S := E.innerLeft (op b' • x) y - T with hS
  obtain ⟨a, ha⟩ := exists_smul_section f (star S)
  have h1 : star S * E.innerLeft (op b' • x) y = a * E.innerLeft (op b • x) y := by
    rw [← innerLeft_smul, ← innerLeft_smul, E.central f (star S) a b b' x ha hb]
  have h2 : star S * T = a * E.innerLeft (op b • x) y := Sections.ext fun p => by
    rw [Sections.mul_apply, Sections.mul_apply, hT, ha, smul_mul_assoc, mul_smul_comm]
  have h3 : S = 0 := (CStarRing.star_mul_self_eq_zero_iff S).1 (by
    conv_lhs => rw [hS]
    rw [mul_sub, ← hS, h1, h2, sub_self])
  rw [← hT, sub_eq_zero.1 h3]

/-- **The inner product `_A⟪x b, y⟫` at a point** is zero if the section `b` is zero there. -/
theorem innerLeft_op_smul_apply_eq_zero [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    (h : σ.proj p = τ.proj q) {b : τ.Sections} (hb : b q = 0) (x y : E.Carrier) :
    E.innerLeft (op b • x) y p = 0 := by
  refine innerLeft_apply_eq_zero_of_self (norm_le_zero_iff.1 (le_of_forall_pos_le_add
    fun δ hδ => ?_)) y
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, (ε * ‖x‖) ^ 2 ≤ δ := by
    refine ⟨√δ / (‖x‖ + 1), by positivity, ?_⟩
    have h1 : √δ / (‖x‖ + 1) * ‖x‖ ≤ √δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg δ]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hδ.le)
  obtain ⟨f, b', hf, hb', hbb⟩ := exists_function_smul_near hb hε
  have h1 (z : E.Carrier) : E.innerLeft (op b' • x) z p = 0 :=
    (innerLeft_op_smul_apply_of_function p hb' x z).trans (by rw [h, hf, zero_smul])
  have h2 (z : E.Carrier) : E.innerLeft z (op b' • x) p = 0 := by
    have h3 := congrArg star (h1 z)
    rw [star_zero] at h3
    rw [← star_innerLeft]
    exact h3
  have h3 : E.innerLeft (op b • x) (op b • x) p =
      E.innerLeft (op (b - b') • x) (op (b - b') • x) p := by
    rw [sub_smul_right, innerLeft_sub_left, innerLeft_sub_right, Sections.sub_apply,
      Sections.sub_apply, h1, h2, sub_zero, sub_zero]
  rw [h3, zero_add]
  refine ((Sections.norm_apply_le _ p).trans_eq (norm_innerLeft_self _)).trans (le_trans ?_ hε')
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_op_smul_le _ x).trans
    (mul_le_mul_of_nonneg_right hbb (norm_nonneg x))) 2

/-- The inner product `_A⟪x b, y⟫` at a point depends linearly on the value of `b` there. -/
theorem innerLeft_op_smul_apply_eq_smul [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    (h : σ.proj p = τ.proj q) {b b' : τ.Sections} {c : ℂ} (hb : b q = c • b' q) (x y : E.Carrier) :
    E.innerLeft (op b • x) y p = c • E.innerLeft (op b' • x) y p := by
  have h1 := innerLeft_op_smul_apply_eq_zero (b := b - c • b') h
    (by rw [Sections.sub_apply, Sections.smul_apply, hb, sub_self]) x y
  rw [sub_smul_right, smul_right_smul, innerLeft_sub_left, innerLeft_smul_left,
    Sections.sub_apply, Sections.smul_apply] at h1
  exact sub_eq_zero.1 h1

/-- If the inner product of `x b` with itself is zero at a point in the sections of `σ`, it is zero
there in those of `τ`. -/
theorem innerRight_op_smul_apply_eq_zero [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    (h : σ.proj p = τ.proj q) {b : τ.Sections} {x : E.Carrier}
    (h₀ : E.innerLeft (op b • x) (op b • x) p = 0) :
    E.innerRight (op b • x) (op b • x) q = 0 := by
  set u : E.Carrier := op b • x with hu
  by_contra hq
  set r := ‖E.innerRight u u q‖ with hr
  have hr₀ : 0 < r := norm_pos_iff.2 hq
  obtain ⟨N, hN, hNp⟩ := exists_continuous_norm_eq (E.innerLeft u u).isSection.1
    (E.innerLeft u u).isSection.2.2.1
  have hd : Disjoint {x | r / 2 ≤ N x} {τ.proj q} := by
    rw [disjoint_singleton_right, mem_ofPred_eq, ← h, hNp, h₀, norm_zero]
    exact not_le.2 (half_pos hr₀)
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_le continuous_const hN) isClosed_singleton hd
  let F : C(X, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  obtain ⟨b', hb'⟩ := exists_smul_section F b
  have h1 (p' : P₁) : E.innerLeft (op b' • x) (op b' • x) p' =
      ((f (σ.proj p') ^ 2 : ℝ) : ℂ) • E.innerLeft u u p' := by
    have h2 : E.innerLeft u (op b' • x) p' = F (σ.proj p') • E.innerLeft u u p' := by
      have h3 := congrArg star (innerLeft_op_smul_apply_of_function p' hb' x u)
      rw [star_smul] at h3
      rw [← star_innerLeft, ← star_innerLeft u u]
      refine Eq.trans h3 ?_
      simp [F]
      rfl
    rw [innerLeft_op_smul_apply_of_function p' hb', ← hu, h2, smul_smul]
    simp [F, pow_two]
  have h2 : E.innerRight (op b' • x) (op b' • x) q = E.innerRight u u q := by
    have h3 : b' q = b q := by
      rw [hb']
      simp [F, hf₁ rfl]
    have h4 : star b' q = star b q := congrArg star h3
    simp only [hu, innerRight_smul, innerRight_smul', Sections.mul_apply, h3, h4]
  have h3 : r ≤ r / 2 := by
    have h4 : r ≤ ‖E.innerLeft (op b' • x) (op b' • x)‖ := by
      rw [hr, ← h2, norm_innerLeft_self, ← norm_innerRight_self]
      exact Sections.norm_apply_le _ q
    refine h4.trans ((Sections.norm_le (half_pos hr₀).le).2 fun p' => ?_)
    obtain ⟨h4, h5⟩ := hf (σ.proj p')
    rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases h6 : r / 2 ≤ N (σ.proj p')
    · rw [hf₀ h6]
      simpa using (half_pos hr₀).le
    · rw [hNp, not_le] at h6
      nlinarith [norm_nonneg (E.innerLeft u u p'), mul_nonneg h4 (sub_nonneg.2 h5)]
  linarith

end MoritaBimodule

end KTheory.CompactOperatorBundle
