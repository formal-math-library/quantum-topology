/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.BimoduleFrames
import Canon.Lemmas.KTheory.Morita.GramMap

/-!
# Local frames of a Morita bimodule

Near each point of the space a Morita bimodule has frames that depend strongly continuously on the
point.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.exists_isFrame_near`.
-/

noncomputable section

open MulOpposite ContinuousLinearMap
open InnerProductSpace (rankOne)
open scoped ComplexOrder InnerProductSpace

namespace KTheory.CompactOperatorBundle.MoritaBimodule

variable {G X H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {E : MoritaBimodule σ τ}

/-- The inner products of the values, at one vector, of the operators `_A⟪e b, e₀⟫`. -/
theorem inner_innerLeft_op_smul [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    (h : σ.proj p = τ.proj q) {v k k' : H₂} {b b' b₀ : τ.Sections} (hb : b q = rankOne ℂ k v)
    (hb' : b' q = rankOne ℂ k' v) (hb₀ : b₀ q = rankOne ℂ v v) (e e' e₀ : E.Carrier) (u : H₁) :
    ⟪E.innerLeft (op b • e) e₀ p u, E.innerLeft (op b' • e') e₀ p u⟫_ℂ =
      ⟪k, E.innerRight e e' q k'⟫_ℂ * ⟪u, E.innerLeft (op b₀ • e₀) e₀ p u⟫_ℂ := by
  have h1 : (E.innerLeft e₀ (op b • e) * E.innerLeft (op b' • e') e₀) p =
      ⟪k, E.innerRight e e' q k'⟫_ℂ • E.innerLeft (op b₀ • e₀) e₀ p := by
    rw [← innerLeft_smul, innerLeft_smul_eq]
    refine innerLeft_op_smul_apply_eq_smul h ?_ _ _
    have h2 : star b q = rankOne ℂ v k := by
      refine (congrArg star hb).trans ?_
      rw [star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
    rw [innerRight_smul, innerRight_smul', Sections.mul_apply, Sections.mul_apply, h2, hb', hb₀]
    ext w
    simp [smul_smul, mul_comm]
  have h2 : E.innerLeft e₀ (op b • e) p = adjoint (E.innerLeft (op b • e) e₀ p) := by
    rw [← star_innerLeft]
    rfl
  rw [← inner_smul_right, ← smul_apply, ← h1, Sections.mul_apply, mul_apply_eq_comp, h2,
    adjoint_inner_right]

/-- A linear map over the sections of `σ` that takes the inner product with values in the sections
of `τ` to that of operators is a frame. -/
theorem IsFrame.of_adjoint_comp [CompactSpace X] [T2Space X] {p : P₁} {q : P₂}
    {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : σ.proj p = τ.proj q)
    (h₁ : ∀ x y, adjoint (t x) ∘L t y = E.innerRight x y q)
    (h₂ : ∀ (a : σ.Sections) x, t (a • x) = a p ∘L t x) : E.IsFrame p q t where
  proj_eq := h
  adjoint_comp := h₁
  comp_adjoint x y := by
    obtain ⟨e, he⟩ := E.exists_innerRight_self_ne_zero q
    obtain ⟨k, hk⟩ : ∃ k, t e k ≠ 0 := by
      by_contra! h0
      exact he (by rw [← h₁, show t e = 0 from ContinuousLinearMap.ext h0, comp_zero])
    have h3 (z : E.Carrier) : (t x ∘L adjoint (t y)) (t z k) = E.innerLeft x y p (t z k) := by
      rw [← comp_apply, ← comp_apply, comp_assoc, h₁, ← map_op_smul_of_adjoint_comp h₁, ← h₂,
        innerLeft_smul_eq]
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, ha⟩ := exists_section_apply_eq (σ := σ) p
      (isCompactOperator_rankOne_apply w (t e k))
    have h4 := h3 (a • e)
    have h5 : t (a • e) k = ⟪t e k, t e k⟫_ℂ • w := by
      rw [h₂, ha, comp_apply, InnerProductSpace.rankOne_apply]
    rw [h5, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul] at h4
    exact smul_right_injective H₁ (inner_self_ne_zero.2 hk) h4

/-- An operator with nonzero values of its quadratic form. -/
theorem exists_inner_map_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T ≠ 0) : ∃ v, ⟪v, T v⟫_ℂ ≠ 0 := by
  by_contra! h
  refine hT (coe_injective ((inner_map_self_eq_zero _).1 fun v => ?_))
  exact inner_eq_zero_symm.1 (h v)

/-- **Local frames** of a Morita bimodule. -/
theorem exists_isFrame_near [CompactSpace X] [T2Space X] (E : MoritaBimodule σ τ) (x₀ : X) :
    ∃ (U : Set X) (p : X → P₁) (q : X → P₂) (t : X → E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁), IsOpen U ∧
      x₀ ∈ U ∧ ContinuousOn p U ∧ ContinuousOn q U ∧
      (∀ e v, ContinuousOn (fun x => t x e v) U) ∧
      ∀ x ∈ U, σ.proj (p x) = x ∧ E.IsFrame (p x) (q x) (t x) := by
  obtain ⟨U₁, p, hU₁, hx₁, hp, hσ, -⟩ := σ.exists_frames_sections x₀
  obtain ⟨U₂, q, hU₂, hx₂, hq, hτ, hb⟩ := τ.exists_frames_sections x₀
  obtain ⟨e₀, he₀⟩ := E.exists_innerRight_self_ne_zero (q x₀)
  obtain ⟨v, hv⟩ := exists_inner_map_ne_zero he₀
  choose b hb using fun k => hb (rankOne ℂ k v) (isCompactOperator_rankOne_apply k v)
  have hx₀ : σ.proj (p x₀) = τ.proj (q x₀) := (hσ _ hx₁).trans (hτ _ hx₂).symm
  obtain ⟨u, hu⟩ := exists_inner_map_ne_zero
    (innerLeft_op_smul_apply_ne_zero hx₀ hv (hb v x₀ hx₂))
  -- the factor by which the values at `u` are too long
  set N : X → ℂ := fun x => ⟪u, E.innerLeft (op (b v) • e₀) e₀ (p x) u⟫_ℂ with hN
  have hG {x : X} (hx : x ∈ U₁ ∩ U₂) (e e' : E.Carrier) (k k' : H₂) :
      ⟪E.innerLeft (op (b k) • e) e₀ (p x) u, E.innerLeft (op (b k') • e') e₀ (p x) u⟫_ℂ =
        ⟪k, E.innerRight e e' (q x) k'⟫_ℂ * N x :=
    inner_innerLeft_op_smul ((hσ _ hx.1).trans (hτ _ hx.2).symm) (hb k x hx.2) (hb k' x hx.2)
      (hb v x hx.2) e e' e₀ u
  have hL (e f : E.Carrier) : ContinuousOn (fun x => E.innerLeft e f (p x)) (U₁ ∩ U₂) :=
    (E.innerLeft e f).isSection.1.comp_continuousOn (hp.mono Set.inter_subset_left)
  have hR (e f : E.Carrier) : ContinuousOn (fun x => E.innerRight e f (q x)) (U₁ ∩ U₂) :=
    (E.innerRight e f).isSection.1.comp_continuousOn (hq.mono Set.inter_subset_right)
  have hNc : ContinuousOn N (U₁ ∩ U₂) :=
    continuousOn_const.inner ((hL _ _).clm_apply continuousOn_const)
  have hMc : ContinuousOn (fun x => ⟪v, E.innerRight e₀ e₀ (q x) v⟫_ℂ) (U₁ ∩ U₂) :=
    continuousOn_const.inner ((hR _ _).clm_apply continuousOn_const)
  set U := {x ∈ U₁ ∩ U₂ | ⟪v, E.innerRight e₀ e₀ (q x) v⟫_ℂ * N x ≠ 0} with hU
  have hUo : IsOpen U := (hMc.mul hNc).isOpen_inter_preimage (hU₁.inter hU₂) isOpen_ne
  have hUs : U ⊆ U₁ ∩ U₂ := fun x hx => hx.1
  have hN₀ {x : X} (hx : x ∈ U) : 0 < N x := by
    have h1 : 0 ≤ ⟪v, E.innerRight e₀ e₀ (q x) v⟫_ℂ :=
      (isPositive_innerRight e₀ (q x)).inner_nonneg_right v
    have h2 : 0 ≤ ⟪v, E.innerRight e₀ e₀ (q x) v⟫_ℂ * N x := by
      rw [← hG hx.1, inner_self_eq_norm_sq_to_K]
      positivity
    have h3 := (mul_ne_zero_iff.1 hx.2).1
    rw [← inv_mul_cancel_left₀ h3 (N x)]
    exact mul_pos (RCLike.inv_pos_of_pos (lt_of_le_of_ne h1 h3.symm)) (lt_of_le_of_ne h2 hx.2.symm)
  have hn {x : X} (hx : x ∈ U) : 0 < √(N x).re := Real.sqrt_pos.2 (Complex.pos_iff.1 (hN₀ hx)).1
  have hn' {x : X} (hx : x ∈ U) : ((√(N x).re : ℝ) : ℂ) * √(N x).re = N x := by
    obtain ⟨h1, h2⟩ := Complex.pos_iff.1 (hN₀ hx)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1.le]
    exact Complex.ext rfl h2
  have hG' {x : X} (hx : x ∈ U) (e e' : E.Carrier) (k k' : H₂) :
      ⟪((√(N x).re)⁻¹ : ℂ) • E.innerLeft (op (b k) • e) e₀ (p x) u,
        ((√(N x).re)⁻¹ : ℂ) • E.innerLeft (op (b k') • e') e₀ (p x) u⟫_ℂ =
      ⟪k, E.innerRight e e' (q x) k'⟫_ℂ := by
    have h1 : ((√(N x).re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn hx).ne'
    have h2 := hn' hx
    rw [inner_smul_left, inner_smul_right, hG hx.1, map_inv₀, Complex.conj_ofReal]
    generalize √(N x).re = r at h1 h2 ⊢
    rw [← h2]
    field_simp
  have hw (x : X) : ∃ w : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁, x ∈ U →
      ∀ e k, w e k = ((√(N x).re)⁻¹ : ℂ) • E.innerLeft (op (b k) • e) e₀ (p x) u := by
    by_cases hx : x ∈ U
    · refine (exists_linearMap_of_inner (E := E.Carrier) (S := fun e e' => E.innerRight e e' (q x))
        (hG' hx) (fun e e' g => ?_) (fun c e g => ?_) (fun e g g' => ?_)
        fun c e g => ?_).imp fun w hw _ => hw
      · rw [innerRight_add_left, Sections.add_apply]
      · rw [innerRight_smul_left, Sections.smul_apply]
      · rw [innerRight_add_right, Sections.add_apply]
      · rw [innerRight_smul_right, Sections.smul_apply]
    · exact ⟨0, fun h => absurd h hx⟩
  choose t ht using hw
  refine ⟨U, p, q, t, hUo, ⟨⟨hx₁, hx₂⟩, mul_ne_zero hv hu⟩,
    hp.mono (hUs.trans Set.inter_subset_left), hq.mono (hUs.trans Set.inter_subset_right),
    fun e k => ?_, fun x hx => ⟨hσ _ hx.1.1, .of_adjoint_comp
      ((hσ _ hx.1.1).trans (hτ _ hx.1.2).symm) (fun e f => ?_) fun a e => ?_⟩⟩
  · refine ContinuousOn.congr (f := fun x =>
      ((√(N x).re)⁻¹ : ℂ) • E.innerLeft (op (b k) • e) e₀ (p x) u) ?_ fun x hx => ht x hx e k
    refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun x hx => Complex.ofReal_ne_zero.2 (hn hx).ne')
      (((hL _ _).mono hUs).clm_apply continuousOn_const)
    exact Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (hNc.mono hUs)))
  · refine ContinuousLinearMap.ext fun k' => ext_inner_left ℂ fun k => ?_
    rw [comp_apply, adjoint_inner_right, ht x hx, ht x hx, hG' hx]
  · refine ContinuousLinearMap.ext fun k => ?_
    rw [comp_apply, ht x hx, ht x hx, op_smul_smul, innerLeft_smul, ContinuousLinearMap.map_smul]
    rfl

end KTheory.CompactOperatorBundle.MoritaBimodule
