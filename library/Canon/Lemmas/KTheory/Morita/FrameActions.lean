/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.BimoduleFrames

/-!
# Moving the frames of a Morita bimodule

The unitary groups of both Hilbert spaces and the group act on the frames of a Morita bimodule.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.IsFrame.turn`: the unitary groups.
* `KTheory.CompactOperatorBundle.MoritaBimodule.IsFrame.translate`: the group.
* `KTheory.CompactOperatorBundle.MoritaBimodule.continuousOn_frame_apply`: continuous families.
-/

noncomputable section

open MulOpposite ContinuousLinearMap Filter
open scoped Topology

namespace KTheory.CompactOperatorBundle.MoritaBimodule

variable {G X H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {E : MoritaBimodule σ τ}

/-- Inner products with a translate. -/
theorem innerLeft_translate (g : G) (x y : E.Carrier) :
    E.innerLeft (g • x) y = σ.sectionsTranslate g (E.innerLeft x (g⁻¹ • y)) := by
  rw [innerLeft, innerLeft, ← E.inner_translate_left, smul_inv_smul]

variable (E) in
/-- The group acts linearly on the bimodule. -/
def smulLinear (g : G) : E.Carrier →ₗ[ℂ] E.Carrier where
  toFun x := g • x
  map_add' x y := ext_innerLeft fun z => by
    rw [innerLeft_add_left, innerLeft_translate, innerLeft_translate, innerLeft_translate,
      innerLeft_add_left, map_add]
  map_smul' c x := ext_innerLeft fun z => by
    rw [RingHom.id_apply, innerLeft_smul_left, innerLeft_translate, innerLeft_translate,
      innerLeft_smul_left, map_smul]

/-- The map `t` followed by unitary operators on both sides. -/
def turned (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂))
    (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁ where
  toFun x := (star u : H₁ →L[ℂ] H₁) ∘L t x ∘L (v : H₂ →L[ℂ] H₂)
  map_add' x y := by rw [map_add, add_comp, comp_add]
  map_smul' c x := by rw [LinearMap.map_smul, smul_comp, comp_smul, RingHom.id_apply]

omit [Nontrivial H₁] [Nontrivial H₂] in
/-- The adjoint of an operator between unitary ones. -/
theorem adjoint_turned (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) (T : H₂ →L[ℂ] H₁) :
    adjoint ((star u : H₁ →L[ℂ] H₁) ∘L T ∘L (v : H₂ →L[ℂ] H₂)) =
      (star v : H₂ →L[ℂ] H₂) ∘L adjoint T ∘L (u : H₁ →L[ℂ] H₁) := by
  rw [adjoint_comp, adjoint_comp, ← star_eq_adjoint (v : H₂ →L[ℂ] H₂), ← star_eq_adjoint, star_star]
  rfl

/-- The unitary groups move frames. -/
theorem IsFrame.turn {p : P₁} {q : P₂} {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : E.IsFrame p q t)
    (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) :
    E.IsFrame (σ.act p u) (τ.act q v) (turned u v t) where
  proj_eq := by rw [σ.proj_act, τ.proj_act, h.proj_eq]
  comp_adjoint x y := by
    refine Eq.trans ?_ ((E.innerLeft x y).isSection.2.2.1 p u).symm
    rw [← h.comp_adjoint]
    refine ContinuousLinearMap.ext fun w => ?_
    have hv : ∀ z, (v : H₂ →L[ℂ] H₂) ((star v : H₂ →L[ℂ] H₂) z) = z := fun z =>
      congrArg (fun A : H₂ →L[ℂ] H₂ => A z) (Unitary.mul_star_self_of_mem v.2)
    change (star u : H₁ →L[ℂ] H₁) (t x ((v : H₂ →L[ℂ] H₂) (adjoint ((star u : H₁ →L[ℂ] H₁) ∘L t y ∘L
      (v : H₂ →L[ℂ] H₂)) w))) = (star u : H₁ →L[ℂ] H₁) (t x (adjoint (t y) ((u : H₁ →L[ℂ] H₁) w)))
    rw [adjoint_turned]
    exact congrArg (fun z => (star u : H₁ →L[ℂ] H₁) (t x z)) (hv _)
  adjoint_comp x y := by
    refine Eq.trans ?_ ((E.innerRight x y).isSection.2.2.1 q v).symm
    rw [← h.adjoint_comp]
    refine ContinuousLinearMap.ext fun w => ?_
    have hu : ∀ z, (u : H₁ →L[ℂ] H₁) ((star u : H₁ →L[ℂ] H₁) z) = z := fun z =>
      congrArg (fun A : H₁ →L[ℂ] H₁ => A z) (Unitary.mul_star_self_of_mem u.2)
    change adjoint ((star u : H₁ →L[ℂ] H₁) ∘L t x ∘L (v : H₂ →L[ℂ] H₂)) ((star u : H₁ →L[ℂ] H₁)
      (t y ((v : H₂ →L[ℂ] H₂) w))) =
        (star v : H₂ →L[ℂ] H₂) (adjoint (t x) (t y ((v : H₂ →L[ℂ] H₂) w)))
    rw [adjoint_turned]
    exact congrArg (fun z => (star v : H₂ →L[ℂ] H₂) (adjoint (t x) z)) (hu _)

/-- The group moves frames. -/
theorem IsFrame.translate {p : P₁} {q : P₂} {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁}
    (h : E.IsFrame p q t) (g : G) : E.IsFrame (g • p) (g • q) (t ∘ₗ E.smulLinear g⁻¹) where
  proj_eq := by rw [σ.proj_smul, τ.proj_smul, h.proj_eq]
  comp_adjoint x y := by
    refine (h.comp_adjoint _ _).trans ?_
    change (inner σ.Sections (g⁻¹ • y) (g⁻¹ • x) : σ.Sections) p = _
    rw [E.inner_translate_left, sectionsTranslate_apply, inv_inv]
    rfl
  adjoint_comp x y := by
    refine (h.adjoint_comp _ _).trans ?_
    change unop (inner τ.Sectionsᵐᵒᵖ (g⁻¹ • x) (g⁻¹ • y)) q = _
    rw [E.inner_translate_right, sectionsTranslate_apply, inv_inv]
    rfl

/-- A frame does not increase norms. -/
theorem IsFrame.norm_apply_le {p : P₁} {q : P₂} {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁}
    (h : E.IsFrame p q t) (e : E.Carrier) : ‖t e‖ ≤ ‖e‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq, ← norm_adjoint_comp_self, h.adjoint_comp, ← norm_innerRight_self]
  exact (E.innerRight e e).norm_apply_le q

/-- A strongly continuous family of frames is continuous in all its arguments. -/
theorem continuousOn_frame_apply {Y : Type*} [TopologicalSpace Y] {s : Set Y} {p : Y → P₁}
    {q : Y → P₂} {t : Y → E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (hf : ∀ y ∈ s, E.IsFrame (p y) (q y) (t y))
    (ht : ∀ e v, ContinuousOn (fun y => t y e v) s) {e : Y → E.Carrier} (he : ContinuousOn e s)
    {v : Y → H₂} (hv : ContinuousOn v s) : ContinuousOn (fun y => t y (e y) (v y)) s := by
  intro y₀ hy₀
  have h1 : Tendsto (fun y => ‖e y - e y₀‖ * ‖v y‖ + ‖e y₀‖ * ‖v y - v y₀‖) (𝓝[s] y₀) (𝓝 0) := by
    have h := (((he y₀ hy₀).sub_const (e y₀)).norm.mul (hv y₀ hy₀).norm).add
      (((hv y₀ hy₀).sub_const (v y₀)).norm.const_mul ‖e y₀‖)
    simpa using h
  have h2 : Tendsto (fun y => t y (e y) (v y) - t y (e y₀) (v y₀)) (𝓝[s] y₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h3 : t y (e y) (v y) - t y (e y₀) (v y₀) =
        t y (e y - e y₀) (v y) + t y (e y₀) (v y - v y₀) := by
      rw [map_sub, sub_apply, map_sub]
      abel
    rw [h3]
    have h4 : ∀ x w, ‖t y x w‖ ≤ ‖x‖ * ‖w‖ := fun x w =>
      le_of_opNorm_le _ ((hf y hy).norm_apply_le x) w
    exact (norm_add_le _ _).trans (add_le_add (h4 _ _) (h4 _ _))
  have h := h2.add (ht (e y₀) (v y₀) y₀ hy₀)
  simpa [ContinuousWithinAt] using h

end KTheory.CompactOperatorBundle.MoritaBimodule
