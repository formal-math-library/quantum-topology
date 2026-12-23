/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductSections
import Canon.Lemmas.KTheory.FHT.Trivialisation.Intertwiners
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.KTheory.TwistingLifts

/-!
# The universal property of products of twistings

A product of two twistings over a homeomorphism maps to every twisting that is paired with them in
the same tensor product of Hilbert spaces, and every tensor product of the Hilbert spaces occurs.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_isBundleMap`: the map of twistings.
* `KTheory.CompactOperatorBundle.Pairing.exists_tensor_eq`: the change of the tensor product.
-/

open Set Topology

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X X' H₁ H₂ H P₁ P₂ P P' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : EquivariantMap G (X₁ × X₂) X} {f' : EquivariantMap G (X₁ × X₂) X'}

/-- Pairings with the same tensor product have the same operators `T ⊗ 1`. -/
theorem left_eq_of_tensor_eq {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁ τ₂ τ' f'}
    (h : μ'.tensor = μ.tensor) : μ'.left = μ.left :=
  AlgHom.ext fun T => μ.ext_of_tensor fun v w => by
    rw [μ.left_tensor, ← h, μ'.left_tensor]

/-- Pairings with the same tensor product have the same operators `1 ⊗ T`. -/
theorem right_eq_of_tensor_eq {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁ τ₂ τ' f'}
    (h : μ'.tensor = μ.tensor) : μ'.right = μ.right :=
  AlgHom.ext fun T => μ.ext_of_tensor fun v w => by
    rw [μ.right_tensor, ← h, μ'.right_tensor]

/-- **The universal property of the product of two twistings.** -/
theorem exists_isBundleMap (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing τ₁ τ₂ τ' f')
    (hf : IsHomeomorph f.1) (hT : μ'.tensor = μ.tensor) {h : X → X'}
    (hh : ∀ q, f'.1 q = h (f.1 q)) :
    ∃ F : P → P', IsBundleMap τ τ' h F ∧ ∀ p q, F (μ.frame p q) = μ'.frame p q := by
  have hl := left_eq_of_tensor_eq hT
  have hr := right_eq_of_tensor_eq hT
  have hwell : ∀ p q u p' q' u', τ.act (μ.frame p q) u = τ.act (μ.frame p' q') u' →
      τ'.act (μ'.frame p q) u = τ'.act (μ'.frame p' q') u' := by
    intro p q u p' q' u' he
    have hx := congrArg τ.proj he
    rw [τ.proj_act, τ.proj_act, μ.proj_frame, μ.proj_frame] at hx
    have hx' := hf.injective hx
    obtain ⟨a, rfl⟩ := τ₁.exists_act_eq p p' (congrArg Prod.fst hx')
    obtain ⟨b, rfl⟩ := τ₂.exists_act_eq q q' (congrArg Prod.snd hx')
    obtain ⟨w, hw, hwf⟩ := μ.exists_frame_act p q a b
    obtain ⟨w', hw', hwf'⟩ := μ'.exists_frame_act p q a b
    obtain rfl : w' = w := Subtype.ext (by rw [hw', hw, hl, hr])
    rw [hwf, τ.act_mul] at he
    obtain ⟨e, rfl⟩ := τ.exists_phase_of_act_eq he
    rw [τ'.act_phase_mul, hwf', τ'.act_mul]
  choose p q u hu using μ.exists_act_frame_eq hf.surjective
  let F : P → P' := fun r => τ'.act (μ'.frame (p r) (q r)) (u r)
  have hF : ∀ p q u, F (τ.act (μ.frame p q) u) = τ'.act (μ'.frame p q) u :=
    fun p q u => hwell _ _ _ _ _ _ (hu _)
  have hF₁ : ∀ p q, F (μ.frame p q) = μ'.frame p q := fun p q => by
    have h₁ := hF p q 1
    rwa [τ.act_one, τ'.act_one] at h₁
  refine ⟨F, ⟨continuous_iff_continuousAt.2 fun r₀ => ?_, fun r => ?_, fun r v => ?_,
    fun g r => ?_⟩, hF₁⟩
  · let e := hf.homeomorph
    let c : P → X₁ × X₂ := fun r => e.symm (τ.proj r)
    have hc : Continuous c := e.symm.continuous.comp τ.continuous_proj
    obtain ⟨U, hU, hrU, σ, hσ, hσp⟩ := τ₁.exists_section (c r₀).1
    obtain ⟨V, hV, hrV, ρ, hρ, hρp⟩ := τ₂.exists_section (c r₀).2
    have hσρ : ContinuousOn (fun r => (σ (c r).1, ρ (c r).2)) (c ⁻¹' (U ×ˢ V)) :=
      (hσ.comp hc.fst.continuousOn fun r hr => hr.1).prodMk
        (hρ.comp hc.snd.continuousOn fun r hr => hr.2)
    obtain ⟨O, hO, hrO, hOW, u, hu, hu'⟩ := τ.exists_act_lift_near (f := id)
      (g := fun r => μ.frame (σ (c r).1) (ρ (c r).2)) ((hU.prod hV).preimage hc)
      continuous_id.continuousOn (μ.continuous_frame.comp_continuousOn hσρ) (fun r hr => by
        rw [μ.proj_frame, hσp _ hr.1, hρp _ hr.2, Prod.mk.eta]
        exact (e.apply_symm_apply _).symm) (y₀ := r₀) ⟨hrU, hrV⟩
    refine (ContinuousOn.congr (τ'.continuousOn_act_of_strong hu
      (μ'.continuous_frame.comp_continuousOn (hσρ.mono hOW))) fun r hr => ?_).continuousAt
        (hO.mem_nhds hrO)
    exact (congrArg F (hu' r hr)).symm.trans (hF _ _ _)
  · rw [← hu r, hF, τ'.proj_act, μ'.proj_frame, τ.proj_act, μ.proj_frame, hh]
  · rw [← hu r, τ.act_mul, hF, hF, τ'.act_mul]
  · rw [← hu r, τ.smul_act, ← μ.frame_smul, hF, hF, μ'.frame_smul, τ'.smul_act]

/-- **Every tensor product of the Hilbert spaces occurs in a pairing.** -/
theorem exists_tensor_eq (μ : Pairing τ₁ τ₂ τ f) {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ μ' : Pairing τ₁ τ₂ τ f, μ'.tensor = T := by
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq (fun q : H₁ × H₂ => μ.tensor q.1 q.2)
    (fun q => T q.1 q.2) μ.dense_tensor fun q r => by rw [μ.inner_tensor, hT]
  let W : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.ofSurjective J (LinearIsometry.surjective_of_dense J _ hd fun q =>
      ⟨_, hJ q⟩))
  have hW : ∀ v w, (W : H →L[ℂ] H) (μ.tensor v w) = T v w := fun v w => hJ (v, w)
  have hW' : ∀ v w, (star W : unitary (H →L[ℂ] H)).1 (T v w) = μ.tensor v w := fun v w => by
    rw [← hW, ← mul_apply_eq_comp, ← Submonoid.coe_mul, Unitary.star_mul_self]
    rfl
  have hext : ∀ {A B : H →L[ℂ] H}, (∀ v w, A (T v w) = B (T v w)) → A = B := fun h =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
      (forall_mem_range.2 fun q => h q.1 q.2)
  refine ⟨{
    tensor := T
    inner_tensor := hT
    dense_tensor := hd
    left := L
    left_tensor := hL
    right := R
    right_tensor := hR
    frame := fun p q => τ.act (μ.frame p q) (star W)
    continuous_frame := τ.continuous_act.comp (μ.continuous_frame.prodMk continuous_const)
    proj_frame := fun p q => (τ.proj_act _ _).trans (μ.proj_frame p q)
    frame_smul := fun g p q => by rw [μ.frame_smul, τ.smul_act]
    frame_act_left := fun p q u => ?_
    frame_act_right := fun p q v => ?_ }, rfl⟩
  · obtain ⟨w, hw, h⟩ := μ.frame_act_left p q u
    refine ⟨W * w * star W, hext fun x y => ?_, ?_⟩
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp, hW', hw,
        μ.left_tensor, hW, hL]
    · rw [h, τ.act_mul, τ.act_mul, mul_assoc, ← mul_assoc (star W), Unitary.star_mul_self, one_mul]
  · obtain ⟨w, hw, h⟩ := μ.frame_act_right p q v
    refine ⟨W * w * star W, hext fun x y => ?_, ?_⟩
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp, hW', hw,
        μ.right_tensor, hW, hR]
    · rw [h, τ.act_mul, τ.act_mul, mul_assoc, ← mul_assoc (star W), Unitary.star_mul_self, one_mul]

end KTheory.CompactOperatorBundle.Pairing
