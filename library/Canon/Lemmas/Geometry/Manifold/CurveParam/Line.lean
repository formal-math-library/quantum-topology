import Canon.Lemmas.Geometry.Manifold.CurveParam.Basic
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Line
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Local parametrisations of subsets of the real line

On the real line the velocity of a curve is its derivative. A local parametrisation has a
derivative of constant sign, two of them run in the same direction where they meet exactly when
these signs agree, and an open subset has affine local parametrisations of either sign centred at
each of its points. In a family of local parametrisations of a preconnected subset which is
centred at every point and runs in one direction wherever two members meet, all derivatives have
the same sign.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

namespace RealLine

/-- On the real line the velocity of a curve is its derivative. -/
theorem velocity_eq_deriv (γ : ℝ → ℝ) (s : ℝ) : velocity 𝓘(ℝ, ℝ) γ s = deriv γ s := by
  rw [velocity, mfderiv_eq_fderiv]
  rfl

/-- On the real line two curves run in the same direction when the derivative of the first is a
positive multiple of the derivative of the second. -/
theorem isCodirectedAt_iff {γ γ' : ℝ → ℝ} {s t : ℝ} :
    IsCodirectedAt 𝓘(ℝ, ℝ) γ γ' s t ↔ ∃ c : ℝ, 0 < c ∧ deriv γ s = c * deriv γ' t := by
  simp only [IsCodirectedAt, velocity_eq_deriv, smul_eq_mul]

/-- Two curves whose derivatives have the sign of the same nonzero number `σ` run in the same
direction. -/
theorem isCodirectedAt_of_sign {σ : ℝ} {γ γ' : ℝ → ℝ} {s t : ℝ} (h : 0 < σ * deriv γ s)
    (h' : 0 < σ * deriv γ' t) : IsCodirectedAt 𝓘(ℝ, ℝ) γ γ' s t := by
  have hσ : σ ≠ 0 := fun h0 => by simp [h0] at h
  have hd : deriv γ' t ≠ 0 := fun h0 => by simp [h0] at h'
  refine isCodirectedAt_iff.2 ⟨σ * deriv γ s / (σ * deriv γ' t), div_pos h h', ?_⟩
  field_simp

/-- If two curves run in the same direction and the derivative of the second has the sign of `σ`,
so has the derivative of the first. -/
theorem sign_of_isCodirectedAt {σ : ℝ} {γ γ' : ℝ → ℝ} {s t : ℝ}
    (h : IsCodirectedAt 𝓘(ℝ, ℝ) γ γ' s t) (h' : 0 < σ * deriv γ' t) : 0 < σ * deriv γ s := by
  obtain ⟨c, hc, e⟩ := isCodirectedAt_iff.1 h
  rw [e, mul_left_comm]
  exact mul_pos hc h'

/-- A local parametrisation on the real line has a nonzero derivative at each parameter of the
open interval from `-1` to `1`. -/
theorem deriv_ne_zero_of_isLocalParam {C : Set ℝ} {γ : ℝ → ℝ} (h : IsLocalParam 𝓘(ℝ, ℝ) C γ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : deriv γ s ≠ 0 := by
  rw [← velocity_eq_deriv]
  exact h.velocity_ne_zero hs

/-- The derivative of a local parametrisation on the real line has a constant sign on the open
interval from `-1` to `1`. -/
theorem deriv_pos_or_neg_of_isLocalParam {C : Set ℝ} {γ : ℝ → ℝ} (h : IsLocalParam 𝓘(ℝ, ℝ) C γ) :
    (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < deriv γ s) ∨ ∀ s ∈ Ioo (-1 : ℝ) 1, deriv γ s < 0 := by
  have hcont : ContinuousOn (deriv γ) (Ioo (-1 : ℝ) 1) :=
    (contMDiffOn_iff_contDiffOn.1 h.1.1).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨s₁, hs₁, hd₁⟩ := h1
  obtain ⟨s₂, hs₂, hd₂⟩ := h2
  obtain ⟨s, hs, hz⟩ := isPreconnected_Ioo.intermediate_value hs₁ hs₂ hcont
    (show (0 : ℝ) ∈ Icc (deriv γ s₁) (deriv γ s₂) from ⟨hd₁, hd₂⟩)
  exact deriv_ne_zero_of_isLocalParam h hs hz

/-- The derivative of a local parametrisation on the real line has the sign of `1` throughout,
or the sign of `-1` throughout. -/
theorem sign_or_sign_of_isLocalParam {C : Set ℝ} {γ : ℝ → ℝ} (h : IsLocalParam 𝓘(ℝ, ℝ) C γ) :
    (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < 1 * deriv γ s) ∨ ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < -1 * deriv γ s := by
  rcases deriv_pos_or_neg_of_isLocalParam h with h1 | h1
  · exact Or.inl fun s hs => by simpa using h1 s hs
  · exact Or.inr fun s hs => by simpa using h1 s hs

/-- The image of the open interval from `-1` to `1` under a nonconstant affine map. -/
theorem image_affine_Ioo_abs {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    (fun t : ℝ => c * t + x) '' Ioo (-1) 1 = Ioo (x - |c|) (x + |c|) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : |c * t| < |c| := by
      rw [abs_mul]
      have := abs_lt.2 ht
      nlinarith [abs_pos.2 hc, abs_nonneg t]
    rw [abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(y - x) / c, ?_, ?_⟩
    · have h3 : |(y - x) / c| < 1 := by
        rw [abs_div, div_lt_one (abs_pos.2 hc), abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact abs_lt.1 h3
    · change c * ((y - x) / c) + x = y
      rw [mul_div_cancel₀ _ hc]
      ring

/-- A nonconstant affine map whose values on the open interval from `-1` to `1` lie in `C` is a
local parametrisation of `C`. -/
theorem isLocalParam_affine {C : Set ℝ} {x c : ℝ} (hc : c ≠ 0)
    (h : Ioo (x - |c|) (x + |c|) ⊆ C) : IsLocalParam 𝓘(ℝ, ℝ) C fun t => c * t + x :=
  ⟨isSmoothArcOn_affine hc (uniqueDiffOn_Ioo _ _), Ioo (x - |c|) (x + |c|), isOpen_Ioo, by
    rw [image_affine_Ioo_abs hc, inter_eq_right.2 h]⟩

/-- The derivative of an affine map is its slope. -/
theorem deriv_affine (c x s : ℝ) : deriv (fun t : ℝ => c * t + x) s = c := by
  have h : HasDerivAt (fun t : ℝ => c * t + x) (c * 1) s :=
    ((hasDerivAt_id s).const_mul c).add_const x
  rw [h.deriv, mul_one]

/-- An open subset of the real line has, centred at each of its points, an affine local
parametrisation whose slope has the sign of any given nonzero number `σ`. -/
theorem exists_isLocalParam_affine {C : Set ℝ} (hC : IsOpen C) {x : ℝ} (hx : x ∈ C) {σ : ℝ}
    (hσ : σ ≠ 0) : ∃ c : ℝ, 0 < σ * c ∧ IsLocalParam 𝓘(ℝ, ℝ) C fun t => c * t + x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC x hx
  rw [Real.ball_eq_Ioo] at hball
  have hpos : 0 < ε / |σ| := div_pos hε (abs_pos.2 hσ)
  refine ⟨ε / |σ| * σ, ?_, isLocalParam_affine (mul_ne_zero hpos.ne' hσ) ?_⟩
  · have : σ * (ε / |σ| * σ) = ε / |σ| * (σ * σ) := by ring
    rw [this]
    exact mul_pos hpos (mul_self_pos.2 hσ)
  · have : |ε / |σ| * σ| = ε := by
      rw [abs_mul, abs_of_pos hpos, div_mul_cancel₀ _ (abs_pos.2 hσ).ne']
    rw [this]
    exact hball

/-- A local parametrisation of an open subset of the real line which runs in the direction of
every local parametrisation with derivative of the sign of `σ`, wherever it meets it, has itself
a derivative of the sign of `σ`. -/
theorem sign_of_forall_isCodirectedAt {C : Set ℝ} (hC : IsOpen C) {σ : ℝ} (hσ : σ ≠ 0)
    {γ : ℝ → ℝ} (h : IsLocalParam 𝓘(ℝ, ℝ) C γ)
    (hco : ∀ γ' : ℝ → ℝ, IsLocalParam 𝓘(ℝ, ℝ) C γ' →
      (∀ u ∈ Ioo (-1 : ℝ) 1, 0 < σ * deriv γ' u) → ∀ s ∈ Ioo (-1 : ℝ) 1,
        ∀ t ∈ Ioo (-1 : ℝ) 1, γ s = γ' t → IsCodirectedAt 𝓘(ℝ, ℝ) γ γ' s t) :
    ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * deriv γ s := by
  intro s hs
  obtain ⟨c, hc, hloc⟩ := exists_isLocalParam_affine hC (h.mem hs) hσ
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hco' := hco _ hloc (fun u _ => by rw [deriv_affine]; exact hc) s hs 0 h0 (by simp)
  refine sign_of_isCodirectedAt hco' ?_
  rw [deriv_affine]
  exact hc

/-- In a family of local parametrisations of a preconnected subset of the real line which is
centred at every point of the subset and runs in one direction wherever two of its members meet,
the derivatives are all positive or all negative. -/
theorem deriv_pos_or_neg_of_family {C : Set ℝ} (hC : IsPreconnected C) {F : Set (ℝ → ℝ)}
    (hF : ∀ γ ∈ F, IsLocalParam 𝓘(ℝ, ℝ) C γ) (hcov : ∀ x ∈ C, ∃ γ ∈ F, γ 0 = x)
    (hco : ∀ γ ∈ F, ∀ γ' ∈ F, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, γ s = γ' t →
      IsCodirectedAt 𝓘(ℝ, ℝ) γ γ' s t) :
    (∀ γ ∈ F, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < 1 * deriv γ s) ∨
      ∀ γ ∈ F, ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < -1 * deriv γ s := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  -- the points covered by members whose derivative has the sign of `σ`
  let W : ℝ → Set ℝ := fun σ => ⋃ γ ∈ F, ⋃ U : Set ℝ,
    ⋃ (_ : IsOpen U ∧ C ∩ U = γ '' Ioo (-1) 1 ∧ ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * deriv γ s), U
  have hW : ∀ σ, IsOpen (W σ) := fun σ =>
    isOpen_iUnion fun γ => isOpen_iUnion fun _ => isOpen_iUnion fun U =>
      isOpen_iUnion fun h => h.1
  have hmemW : ∀ σ x, x ∈ C → x ∈ W σ →
      ∃ γ ∈ F, (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < σ * deriv γ s) ∧ ∃ s ∈ Ioo (-1 : ℝ) 1, γ s = x := by
    intro σ x hxC hx
    simp only [W, mem_iUnion] at hx
    obtain ⟨γ, hγ, U, ⟨-, hCU, hsign⟩, hxU⟩ := hx
    have : x ∈ γ '' Ioo (-1) 1 := hCU ▸ ⟨hxC, hxU⟩
    obtain ⟨s, hs, rfl⟩ := this
    exact ⟨γ, hγ, hsign, s, hs, rfl⟩
  have hcover : C ⊆ W 1 ∪ W (-1) := by
    intro x hx
    obtain ⟨γ, hγ, hγ0⟩ := hcov x hx
    obtain ⟨-, U, hU, hCU⟩ := hF γ hγ
    have hxU : x ∈ U := by
      have : x ∈ C ∩ U := by
        rw [hCU]
        exact ⟨0, h0, hγ0⟩
      exact this.2
    rcases sign_or_sign_of_isLocalParam (hF γ hγ) with hs | hs
    · exact Or.inl (mem_iUnion₂.2 ⟨γ, hγ, mem_iUnion₂.2 ⟨U, ⟨hU, hCU, hs⟩, hxU⟩⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨γ, hγ, mem_iUnion₂.2 ⟨U, ⟨hU, hCU, hs⟩, hxU⟩⟩)
  have hdisj : C ∩ (W 1 ∩ W (-1)) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hxC hx1 hx2
    obtain ⟨γ, hγ, hsign, s, hs, rfl⟩ := hmemW 1 x hxC hx1
    obtain ⟨γ', hγ', hsign', t, ht, hst⟩ := hmemW (-1) _ hxC hx2
    have := sign_of_isCodirectedAt (hco γ hγ γ' hγ' s hs t ht hst.symm) (hsign' t ht)
    have := hsign s hs
    linarith
  have key : ∀ σ : ℝ, C ⊆ W σ → ∀ γ ∈ F, (∀ s ∈ Ioo (-1 : ℝ) 1, 0 < -σ * deriv γ s) → False := by
    intro σ hsub γ hγ hneg
    obtain ⟨γ', hγ', hsign', t, ht, hst⟩ := hmemW σ _ ((hF γ hγ).mem h0) (hsub ((hF γ hγ).mem h0))
    have := sign_of_isCodirectedAt (hco γ hγ γ' hγ' 0 h0 t ht hst.symm) (hsign' t ht)
    have := hneg 0 h0
    linarith
  rcases (isPreconnected_iff_subset_of_disjoint.1 hC) _ _ (hW 1) (hW (-1)) hcover hdisj with
    hsub | hsub
  · refine Or.inl fun γ hγ => ?_
    rcases sign_or_sign_of_isLocalParam (hF γ hγ) with hs | hs
    · exact hs
    · exact (key 1 hsub γ hγ hs).elim
  · refine Or.inr fun γ hγ => ?_
    rcases sign_or_sign_of_isLocalParam (hF γ hγ) with hs | hs
    · exact (key (-1) hsub γ hγ (by simpa using hs)).elim
    · exact hs

end RealLine

end Manifold
