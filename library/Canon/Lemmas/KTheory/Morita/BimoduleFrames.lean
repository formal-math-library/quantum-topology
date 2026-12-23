/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.BimoduleLocal
import Canon.Lemmas.KTheory.Morita.LocalFrames
import Canon.Lemmas.KTheory.UnitaryLimit

/-!
# Frames of a Morita bimodule

The fibre of a Morita bimodule over a point is identified, by frames of the two bundles of algebras,
with the compact operators from one Hilbert space to the other, uniquely up to a scalar.

## Main definitions

* `KTheory.CompactOperatorBundle.MoritaBimodule.IsFrame`: these identifications.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.IsFrame.exists_eq_smul`: their uniqueness.
-/

noncomputable section

open MulOpposite ContinuousLinearMap
open InnerProductSpace (rankOne)
open scoped InnerProductSpace

namespace KTheory.CompactOperatorBundle

variable {G X H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- Every compact operator is the value of a section at a given frame. -/
theorem exists_section_apply_eq [T2Space X] [LocallyCompactSpace X] (p : P₁) {K : H₁ →L[ℂ] H₁}
    (hK : IsCompactOperator K) : ∃ a : σ.Sections, a p = K := by
  obtain ⟨U, s, -, hx, -, hs, h⟩ := σ.exists_frames_sections (σ.proj p)
  obtain ⟨u, hu⟩ := σ.exists_act_eq _ p (hs _ hx)
  obtain ⟨a, ha⟩ := h ((u : H₁ →L[ℂ] H₁) * K * star (u : H₁ →L[ℂ] H₁))
    ((hK.clm_comp (u : H₁ →L[ℂ] H₁)).comp_clm (star (u : H₁ →L[ℂ] H₁)))
  refine ⟨a, ?_⟩
  have h1 := a.isSection.2.2.1 (s (σ.proj p)) u
  rw [hu, ha _ hx] at h1
  rw [h1]
  have h2 : star (u : H₁ →L[ℂ] H₁) * u = 1 := Unitary.star_mul_self_of_mem u.2
  calc star (u : H₁ →L[ℂ] H₁) * (u * K * star (u : H₁ →L[ℂ] H₁)) * u
      = (star (u : H₁ →L[ℂ] H₁) * u) * K * (star (u : H₁ →L[ℂ] H₁) * u) := by
        simp only [mul_assoc]
    _ = K := by rw [h2, one_mul, mul_one]

namespace MoritaBimodule

/-- A **frame** of a Morita bimodule `E` over frames `p` of `σ` and `q` of `τ` at one point: a
linear map from `E` to the operators from `H₂` to `H₁` that takes both inner products to those of
operators. -/
structure IsFrame (E : MoritaBimodule σ τ) (p : P₁) (q : P₂)
    (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) : Prop where
  /-- The two frames lie over the same point. -/
  proj_eq : σ.proj p = τ.proj q
  /-- The inner product with values in the sections of `σ` is `S T*`. -/
  comp_adjoint : ∀ x y, t x ∘L adjoint (t y) = E.innerLeft x y p
  /-- The inner product with values in the sections of `τ` is `S* T`. -/
  adjoint_comp : ∀ x y, adjoint (t x) ∘L t y = E.innerRight x y q

variable {E : MoritaBimodule σ τ} {p : P₁} {q : P₂} {t t' : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁}

omit [Nontrivial H₁] [Nontrivial H₂] in
/-- An operator with `D* D = 0` is zero. -/
theorem eq_zero_of_adjoint_comp {D : H₂ →L[ℂ] H₁} (h : adjoint D ∘L D = 0) : D = 0 := by
  refine ContinuousLinearMap.ext fun v => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  have h1 := congrArg (fun T : H₂ →L[ℂ] H₂ => RCLike.re ⟪v, T v⟫_ℂ) h
  simpa [adjoint_inner_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h1

/-- A linear map that takes the inner product with values in the sections of `τ` to that of
operators is linear over these sections. -/
theorem map_op_smul_of_adjoint_comp (h : ∀ x y, adjoint (t x) ∘L t y = E.innerRight x y q)
    (b : τ.Sections) (x : E.Carrier) : t (op b • x) = t x ∘L b q := by
  refine sub_eq_zero.1 (eq_zero_of_adjoint_comp ?_)
  have h1 (y : E.Carrier) : adjoint (t y) ∘L (t (op b • x) - t x ∘L b q) = 0 := by
    rw [comp_sub, h, ← comp_assoc, h, innerRight_smul]
    exact sub_self _
  rw [map_sub, sub_comp, h1, ContinuousLinearMap.adjoint_comp, comp_assoc, h1, comp_zero, sub_zero]

/-- Frames are linear over the sections of `τ`. -/
theorem IsFrame.map_op_smul (h : E.IsFrame p q t) (b : τ.Sections) (x : E.Carrier) :
    t (op b • x) = t x ∘L b q :=
  map_op_smul_of_adjoint_comp h.adjoint_comp b x

/-- Frames are linear over the sections of `σ`. -/
theorem IsFrame.map_smul (h : E.IsFrame p q t) (a : σ.Sections) (x : E.Carrier) :
    t (a • x) = a p ∘L t x := by
  refine sub_eq_zero.1 (adjoint.injective ((eq_zero_of_adjoint_comp ?_).trans (map_zero _).symm))
  have h1 (y : E.Carrier) : (t (a • x) - a p ∘L t x) ∘L adjoint (t y) = 0 := by
    rw [sub_comp, h.comp_adjoint, comp_assoc, h.comp_adjoint, innerLeft_smul]
    exact sub_self _
  rw [adjoint_adjoint, map_sub, comp_sub, h1, ContinuousLinearMap.adjoint_comp, ← comp_assoc, h1,
    zero_comp, sub_zero]

variable (E) in
/-- The inner products of elements with themselves are not all zero at a frame. -/
theorem exists_innerRight_self_ne_zero [CompactSpace X] [T2Space X] (q : P₂) :
    ∃ x, E.innerRight x x q ≠ 0 := by
  by_contra! h
  have h1 (x y : E.Carrier) : E.innerRight x y q = 0 := by
    have h2 := h (x + y)
    have h3 := h (x + Complex.I • y)
    simp only [innerRight_add_left, innerRight_add_right, innerRight_smul_left,
      innerRight_smul_right, Sections.add_apply, Sections.smul_apply, h, smul_zero, zero_add,
      add_zero] at h2 h3
    rw [Complex.star_def, Complex.conj_I] at h3
    have h4 : (2 * Complex.I) • E.innerRight x y q = 0 := by
      rw [eq_neg_of_add_eq_zero_left h2] at h3
      rw [← h3]
      module
    exact (smul_eq_zero.1 h4).resolve_left (by simp)
  obtain ⟨v, hv⟩ := exists_ne (0 : H₂)
  obtain ⟨a, ha⟩ := exists_section_apply_eq (σ := τ) q (isCompactOperator_rankOne_apply v v)
  have h2 : 0 < ‖a q‖ := by
    rw [ha, InnerProductSpace.norm_rankOne]
    positivity
  obtain ⟨d, hd, had⟩ := Metric.mem_closure_iff.1 (E.dense_right a) _ h2
  have h3 : d q = 0 := by
    clear had
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨r, rfl⟩ := hd
      exact h1 r.1 r.2
    | zero => rfl
    | add d e _ _ hd he => rw [Sections.add_apply, hd, he, add_zero]
    | smul c d _ hd => rw [Sections.smul_apply, hd, smul_zero]
  refine lt_irrefl _ (lt_of_le_of_lt ?_ had)
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) ((a - d).norm_apply_le q)
  rw [Sections.sub_apply, h3, sub_zero]

/-- A frame is not zero. -/
theorem IsFrame.exists_ne_zero [CompactSpace X] [T2Space X] (h : E.IsFrame p q t) :
    ∃ x, t x ≠ 0 := by
  obtain ⟨x, hx⟩ := E.exists_innerRight_self_ne_zero q
  exact ⟨x, fun h0 => hx (by rw [← h.adjoint_comp, h0, comp_zero])⟩

/-- **Two frames** over the same frames of the two bundles differ by a scalar of absolute value
one. -/
theorem IsFrame.exists_eq_smul [CompactSpace X] [T2Space X] (h : E.IsFrame p q t)
    (h' : E.IsFrame p q t') : ∃ c : ℂ, ‖c‖ = 1 ∧ t' = c • t := by
  obtain ⟨e, he⟩ := h.exists_ne_zero
  obtain ⟨k, hk⟩ : ∃ k, t e k ≠ 0 := by
    by_contra! h0
    exact he (ContinuousLinearMap.ext h0)
  have hn (x : E.Carrier) (w : H₂) : ‖t' x w‖ = ‖t x w‖ := by
    have h1 := (h'.adjoint_comp x x).trans (h.adjoint_comp x x).symm
    have h2 := congrArg (fun T : H₂ →L[ℂ] H₂ => RCLike.re ⟪w, T w⟫_ℂ) h1
    simp only [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hk₀ : ⟪k, k⟫_ℂ ≠ 0 := fun h0 => hk (by rw [inner_self_eq_zero.1 h0, map_zero])
  have hv₀ : ⟪t e k, t e k⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hk
  have key (x : E.Carrier) (w : H₂) : t' x w = (⟪t e k, t' e k⟫_ℂ / ⟪t e k, t e k⟫_ℂ) • t x w := by
    obtain ⟨b, hb⟩ := exists_section_apply_eq (σ := τ) q (isCompactOperator_rankOne_apply w k)
    obtain ⟨a, ha⟩ := exists_section_apply_eq (σ := σ) p
      (isCompactOperator_rankOne_apply (t x w) (t e k))
    have h1 : t (op b • x - (⟪k, k⟫_ℂ / ⟪t e k, t e k⟫_ℂ) • a • e) k = 0 := by
      rw [map_sub, h.map_op_smul, LinearMap.map_smul, h.map_smul, hb, ha]
      simp only [sub_apply, comp_apply, smul_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.map_smul, smul_smul, div_mul_cancel₀ _ hv₀, sub_self]
    have h2 : t' (op b • x - (⟪k, k⟫_ℂ / ⟪t e k, t e k⟫_ℂ) • a • e) k = 0 :=
      norm_eq_zero.1 ((hn _ _).trans (norm_eq_zero.2 h1))
    rw [map_sub, h'.map_op_smul, LinearMap.map_smul, h'.map_smul, hb, ha] at h2
    simp only [sub_apply, comp_apply, smul_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.map_smul, smul_smul] at h2
    rw [← smul_right_injective H₁ hk₀ |>.eq_iff]
    refine (sub_eq_zero.1 h2).trans ?_
    rw [smul_smul]
    congr 1
    ring
  refine ⟨_, ?_, LinearMap.ext fun x => ContinuousLinearMap.ext fun w => key x w⟩
  have h1 := hn e k
  rw [key, norm_smul] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hk) (h1.trans (one_mul _).symm)

/-- An element that is not zero at a point is not killed there by the projections to all lines. -/
theorem innerLeft_op_smul_apply_ne_zero [CompactSpace X] [T2Space X] (h : σ.proj p = τ.proj q)
    {e : E.Carrier} {k : H₂} (hk : ⟪k, E.innerRight e e q k⟫_ℂ ≠ 0) {b : τ.Sections}
    (hb : b q = rankOne ℂ k k) : E.innerLeft (op b • e) e p ≠ 0 := by
  intro h₀
  have hb' : star b q = rankOne ℂ k k := by
    refine (congrArg star hb).trans ?_
    rw [star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have h1 : E.innerLeft (op b • e) (op b • e) p = 0 := by
    have h2 : E.innerLeft (op b • e) (op b • e) = E.innerLeft (op (b * star b) • e) e := by
      rw [← smul_smul_right, innerLeft_op_smul (op b • e), star_star]
    rw [h2, innerLeft_op_smul_apply_eq_smul h (c := ⟪k, k⟫_ℂ) (b' := b) ?_, h₀, smul_zero]
    rw [Sections.mul_apply, hb, hb']
    ext v
    simp [smul_smul, mul_comm]
  have hk₀ : k ≠ 0 := fun h0 => hk (by rw [h0, inner_zero_left])
  have h2 := congrArg (fun T : H₂ →L[ℂ] H₂ => T k) (innerRight_op_smul_apply_eq_zero h h1)
  simp only [innerRight_smul, innerRight_smul', Sections.mul_apply, hb, hb', mul_apply_eq_comp,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.map_smul, zero_apply, smul_eq_zero,
    inner_self_eq_zero, hk, hk₀, or_self] at h2

end MoritaBimodule

end KTheory.CompactOperatorBundle
