/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.Comparison
import Canon.Lemmas.KTheory.Morita.FieldTensor
import Canon.Lemmas.KTheory.Morita.FrameField
import Canon.Lemmas.KTheory.Morita.SlicedTensor

/-!
# A Morita bimodule gives a stable isomorphism

The frames of a Morita bimodule give unitary operators of a Hilbert space on which the group acts by
translations, and these compare the two bundles of algebras after the tensor product with the
compact operators of a representation of the group.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.nonempty_moritaEquivalence`: the stable isomorphism.
-/

noncomputable section

open Set FurtherNotions.CrossedProduct

namespace KTheory.CompactOperatorBundle.MoritaBimodule

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {E : MoritaBimodule σ τ}

theorem IsFrame.comp_smul {p : P₁} {q : P₂} {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁}
    (h : E.IsFrame p q t) (g : G) : E.IsFrame (g⁻¹ • p) (g⁻¹ • q) (t ∘ₗ E.smulLinear g) := by
  simpa using h.translate g⁻¹

namespace Atlas

variable (A : E.Atlas) {K₀ K : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
  [CompleteSpace K₀] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (L₁ : unitary (H₁ →L[ℂ] H₁) →* unitary (K₀ →L[ℂ] K₀))
  (L₂ : unitary (H₂ →L[ℂ] H₂) →* unitary (K₀ →L[ℂ] K₀)) (S : Slicing K₀ K)

/-- **The operators of the translates of a frame.** -/
def orbit (p : P₁) (q : P₂) (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) (g : G) : unitary (K →L[ℂ] K) :=
  A.field L₁ L₂ S (g⁻¹ • p) (g⁻¹ • q) (t ∘ₗ E.smulLinear g)

/-- The translates of a translate. -/
theorem orbit_translate (p : P₁) (q : P₂) (t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁) (h g : G) :
    A.orbit L₁ L₂ S (h • p) (h • q) (t ∘ₗ E.smulLinear h⁻¹) g =
      A.orbit L₁ L₂ S p q t (h⁻¹ * g) := by
  have ht : (t ∘ₗ E.smulLinear h⁻¹) ∘ₗ E.smulLinear g = t ∘ₗ E.smulLinear (h⁻¹ * g) :=
    LinearMap.ext fun x => congrArg t (mul_smul h⁻¹ g x).symm
  rw [orbit, orbit, ht, mul_inv_rev, inv_inv, mul_smul, mul_smul]

variable {L₁ L₂} (h₁ : ∀ a u, L₁ (phase a * u) = phase a * L₁ u)
  (h₂ : ∀ a u, L₂ (phase a * u) = phase a * L₂ u) [CompactSpace X] [T2Space X]

include h₁ h₂ in
theorem orbit_turned {p : P₁} {q : P₂} {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : E.IsFrame p q t)
    (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) (g : G) :
    A.orbit L₁ L₂ S (σ.act p u) (τ.act q v) (turned u v t) g =
      star (S.leftUnitary (L₁ u)) * A.orbit L₁ L₂ S p q t g * S.leftUnitary (L₂ v) := by
  rw [orbit, σ.smul_act, τ.smul_act]
  exact A.field_turned S h₁ h₂ (h.comp_smul g) u v

include h₁ h₂ in
theorem orbit_smul {p : P₁} {q : P₂} {t : E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (h : E.IsFrame p q t)
    (a : UnitAddCircle) (g : G) :
    A.orbit L₁ L₂ S p q ((AddCircle.toCircle a : ℂ) • t) g = phase a * A.orbit L₁ L₂ S p q t g := by
  have ht := turned_phase 0 a 1 1 t
  have h1 : turned 1 1 t = t := LinearMap.ext fun x => by
    change (star (1 : H₁ →L[ℂ] H₁)) ∘L t x ∘L (1 : H₂ →L[ℂ] H₂) = t x
    rw [star_one]
    rfl
  have hl : S.leftUnitary (phase a * 1) = phase a * 1 := Subtype.ext (by
    change S.left (phase a * 1 : unitary (K₀ →L[ℂ] K₀)) = _
    ext w
    rw [coe_phase_mul, coe_phase_mul]
    simp)
  have hl' : S.leftUnitary 1 = 1 := Subtype.ext (map_one S.left)
  rw [phase_zero, one_mul, sub_zero, h1] at ht
  have h' := A.orbit_turned S h₁ h₂ h 1 (phase a * 1) g
  rw [σ.act_one, τ.act_phase_mul, τ.act_one, ht, map_one, h₂, map_one, hl, hl', star_one, one_mul,
    mul_phase_mul, mul_one] at h'
  exact h'

include h₁ h₂ in
theorem isStrongOn_orbit [IsTopologicalGroup G]
    (hs₁ : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H₁ →L[ℂ] H₁)) (s : Set Y),
      IsStrongOn u s → IsStrongOn (fun y => L₁ (u y)) s)
    (hs₂ : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H₂ →L[ℂ] H₂)) (s : Set Y),
      IsStrongOn u s → IsStrongOn (fun y => L₂ (u y)) s)
    {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsOpen s) {p : Y → P₁} {q : Y → P₂}
    {t : Y → E.Carrier →ₗ[ℂ] H₂ →L[ℂ] H₁} (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (ht : ∀ e v, ContinuousOn (fun y => t y e v) s) (hf : ∀ y ∈ s, E.IsFrame (p y) (q y) (t y)) :
    IsStrongOn (fun y : Y × G => A.orbit L₁ L₂ S (p y.1) (q y.1) (t y.1) y.2) (s ×ˢ univ) := by
  have h₀ : MapsTo Prod.fst (s ×ˢ univ : Set (Y × G)) s := fun y hy => hy.1
  refine A.isStrongOn_field S h₁ h₂ hs₁ hs₂ (hs.prod isOpen_univ) ?_ ?_ (fun e v => ?_)
    fun y hy => (hf _ hy.1).comp_smul y.2
  · exact σ.continuous_smul.comp_continuousOn (f := fun y : Y × G => (y.2⁻¹, p y.1))
      (continuous_snd.inv.continuousOn.prodMk (hp.comp _root_.continuousOn_fst h₀))
  · exact τ.continuous_smul.comp_continuousOn (f := fun y : Y × G => (y.2⁻¹, q y.1))
      (continuous_snd.inv.continuousOn.prodMk (hq.comp _root_.continuousOn_fst h₀))
  · exact continuousOn_frame_apply (fun y hy => hf _ hy.1)
      (fun e v => (ht e v).comp _root_.continuousOn_fst h₀)
      (continuous_snd.smul continuous_const).continuousOn continuousOn_const

end Atlas

/-- **A Morita bimodule gives a stable isomorphism.** -/
theorem nonempty_moritaEquivalence [IsTopologicalGroup G] [CompactSpace G] [CompactSpace X]
    [T2Space X] (E : MoritaBimodule σ τ) : Nonempty (MoritaEquivalence σ τ) := by
  classical
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨A⟩ := E.nonempty_atlas
  obtain ⟨K₀, _, _, _, _, -, ⟨T₁, hT₁, hd₁⟩, hI, -, -⟩ :=
    exists_absorbing H₁ (I := Unit) (fun _ => H₂) fun _ => H₂
  obtain ⟨T₂, hT₂, hd₂⟩ := hI ()
  obtain ⟨K, _, _, _, _, ⟨S⟩⟩ := exists_slicing K₀
  obtain ⟨L₁, B₁, hp₁, hs₁, hB₁, hD₁, hL₁⟩ := S.exists_tensor hT₁ hd₁
  obtain ⟨L₂, B₂, hp₂, hs₂, hB₂, hD₂, hL₂⟩ := S.exists_tensor hT₂ hd₂
  have h1 : IsStrongOn (fun _ : G => (1 : unitary (K →L[ℂ] K))) univ := isStrongOn_const 1 _
  have hone : fieldOp h1 = 1 := by
    have h := fieldOp_eq_mul h1 h1 h1 fun _ => (one_mul 1).symm
    exact mul_eq_left.1 h.symm
  have : Nontrivial (L2 G K) := by
    obtain ⟨k, hk⟩ := exists_ne (0 : K)
    let ξ : PreL2 G K := (ContinuousMap.const G k : C(G, K))
    have hξ : ‖ξ‖ ^ 2 = ‖k‖ ^ 2 := (preL2_norm_sq ξ).trans (by
      change ∫ _, ‖k‖ ^ 2 ∂AlgAction.probHaar G = _
      simp)
    refine ⟨(ξ : L2 G K), 0, fun h => hk (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))⟩
    rw [← hξ, ← UniformSpace.Completion.norm_coe, h, norm_zero, sq, zero_mul]
  -- operators are determined by their values on tensors
  have hext : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {T : H →ₗ[ℂ] L2 G K →ₗ[ℂ] L2 G K} {u v : unitary (L2 G K →L[ℂ] L2 G K)},
      (Submodule.span ℂ (range fun q : H × L2 G K => T q.1 q.2)).topologicalClosure = ⊤ →
      (∀ x k, (u : L2 G K →L[ℂ] L2 G K) (T x k) = (v : L2 G K →L[ℂ] L2 G K) (T x k)) → u = v :=
    fun hd h => Subtype.ext (ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hd) (forall_mem_range.2 fun q => h q.1 q.2))
  have hleft : ∀ (u : unitary (H₁ →L[ℂ] H₁)) (u' : unitary (L2 G K →L[ℂ] L2 G K)),
      (∀ x k, (u' : L2 G K →L[ℂ] L2 G K) (fieldTensor G hB₁ x k) =
        fieldTensor G hB₁ ((u : H₁ →L[ℂ] H₁) x) k) →
      u' = fieldOp (isStrongOn_const (X := G) (S.leftUnitary (L₁ u)) univ) := fun u u' hu =>
    hext (dense_fieldTensor hB₁ hD₁) fun x k => by
      rw [hu, fieldOp_fieldTensor hB₁ _ h1 (fun _ => hL₁ u x) k, hone]
      rfl
  have hright : ∀ (u : unitary (H₂ →L[ℂ] H₂)) (u' : unitary (L2 G K →L[ℂ] L2 G K)),
      (∀ x k, (u' : L2 G K →L[ℂ] L2 G K) (fieldTensor G hB₂ x k) =
        fieldTensor G hB₂ ((u : H₂ →L[ℂ] H₂) x) k) →
      u' = fieldOp (isStrongOn_const (X := G) (S.leftUnitary (L₂ u)) univ) := fun u u' hu =>
    hext (dense_fieldTensor hB₂ hD₂) fun x k => by
      rw [hu, fieldOp_fieldTensor hB₂ _ h1 (fun _ => hL₂ u x) k, hone]
      rfl
  refine nonempty_moritaEquivalence_of_comparison (κ := leftTranslation G K)
    (fun v => continuousOn_univ.1 (isStrongOn_leftTranslation v))
    (inner_fieldTensor hB₁) (dense_fieldTensor hB₁ hD₁)
    (inner_fieldTensor hB₂) (dense_fieldTensor hB₂ hD₂)
    (fun p q U => ∃ t, E.IsFrame p q t ∧ ∃ (W : G → unitary (K →L[ℂ] K)) (hW : IsStrongOn W univ),
      (∀ g, W g = A.orbit L₁ L₂ S p q t g) ∧ U = fieldOp hW) ?_ ?_ ?_ ?_
  · rintro p q _ _ ⟨t, ht, W, hW, hWt, rfl⟩ ⟨t', ht', W', hW', hWt', rfl⟩
    obtain ⟨c, hc, rfl⟩ := ht.exists_eq_smul ht'
    obtain ⟨a, rfl⟩ := exists_toCircle_eq hc
    exact ⟨a, fieldOp_eq_phase_mul hW hW' fun g => by
      rw [hWt', A.orbit_smul S hp₁ hp₂ ht, hWt]⟩
  · rintro p q _ u v u' v' ⟨t, ht, W, hW, hWt, rfl⟩ hu hv
    obtain rfl := hleft u u' hu
    obtain rfl := hright v v' hv
    have h₁ : IsStrongOn (fun _ : G => S.leftUnitary (L₁ u)) univ := isStrongOn_const _ _
    have h₂ : IsStrongOn (fun _ : G => S.leftUnitary (L₂ v)) univ := isStrongOn_const _ _
    refine ⟨_, ht.turn u v, _, (h₁.star.mul hW).mul h₂, fun g => ?_, ?_⟩
    · rw [A.orbit_turned S hp₁ hp₂ ht, hWt]
    · rw [fieldOp_mul (h₁.star.mul hW) h₂, fieldOp_mul h₁.star hW, fieldOp_star h₁]
  · rintro p q _ h k₁ k₂ ⟨t, ht, W, hW, hWt, rfl⟩ hk₁ hk₂
    obtain rfl : k₁ = leftTranslation G K h := hext (dense_fieldTensor hB₁ hD₁) fun x k => by
      rw [hk₁, leftTranslation_fieldTensor]
    obtain rfl : k₂ = leftTranslation G K h := hext (dense_fieldTensor hB₂ hD₂) fun x k => by
      rw [hk₂, leftTranslation_fieldTensor]
    have hW' : IsStrongOn (fun g => W (h⁻¹ * g)) univ := fun v =>
      (hW v).comp (by fun_prop) (mapsTo_univ _ _)
    refine ⟨_, ht.translate h, _, hW', fun g => ?_, ?_⟩
    · rw [A.orbit_translate, hWt]
    · rw [leftTranslation_mul_fieldOp hW hW' fun g => rfl, mul_assoc, Unitary.mul_star_self,
        mul_one]
  · intro x₀
    obtain ⟨U, p, q, t, hU, hx, hp, hq, ht, hf⟩ := E.exists_isFrame_near x₀
    have h := A.isStrongOn_orbit S hp₁ hp₂ hs₁ hs₂ hU hp hq ht fun x hx => (hf x hx).2
    let W : X → G → unitary (K →L[ℂ] K) := fun x g =>
      if x ∈ U then A.orbit L₁ L₂ S (p x) (q x) (t x) g else 1
    have hW : IsStrongOn (fun y : X × G => W y.1 y.2) (U ×ˢ univ) := fun v =>
      (h v).congr fun y hy => by simp only [W, if_pos hy.1]
    have hWx : ∀ x, IsStrongOn (W x) univ := fun x => by
      by_cases hx : x ∈ U
      · exact fun v => (hW v).comp (f := fun g => (x, g)) (by fun_prop) fun g _ => ⟨hx, mem_univ g⟩
      · exact fun v => (h1 v).congr fun g _ => by simp only [W, if_neg hx]
    exact ⟨U, p, q, fun x => fieldOp (hWx x), hU, hx, hp, hq, isStrongOn_fieldOp hWx hW,
      fun x hx => ⟨(hf x hx).1, (hf x hx).2.proj_eq.symm.trans (hf x hx).1, t x, (hf x hx).2, W x,
        hWx x, fun g => if_pos hx, rfl⟩⟩

end KTheory.CompactOperatorBundle.MoritaBimodule
