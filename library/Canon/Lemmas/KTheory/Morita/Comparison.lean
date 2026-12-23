/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.MoritaRelation

/-!
# Morita equivalences from operators that compare frames

Let frames of two bundles of algebras of compact operators over one point be compared by unitary
operators between the tensor products of their Hilbert spaces with a representation of the group,
unique up to phases, that move with the frames and depend on them continuously.  Then the bundles
become isomorphic after the tensor product with the compact operators of the representation.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_moritaEquivalence_of_comparison`: this Morita equivalence.
-/

noncomputable section

open Set Topology

namespace KTheory.CompactOperatorBundle

variable {G X H₁ H₂ K M P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M] [Nontrivial M]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- **Morita equivalence from operators that compare frames.**  For frames `p` of `σ` and `q` of `τ`
over one point `R p q` holds for unitary operators of a space `M` that is the tensor product of the
Hilbert space of each bundle with a representation `K` of the group. -/
theorem nonempty_moritaEquivalence_of_comparison {κ : G →* unitary (K →L[ℂ] K)}
    (hκ : ∀ v : K, Continuous fun g => (κ g : K →L[ℂ] K) v)
    {T₁ : H₁ →ₗ[ℂ] K →ₗ[ℂ] M}
    (hT₁ : ∀ v v' w w', inner ℂ (T₁ v w) (T₁ v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₁ : (Submodule.span ℂ (range fun q : H₁ × K => T₁ q.1 q.2)).topologicalClosure = ⊤)
    {T₂ : H₂ →ₗ[ℂ] K →ₗ[ℂ] M}
    (hT₂ : ∀ v v' w w', inner ℂ (T₂ v w) (T₂ v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₂ : (Submodule.span ℂ (range fun q : H₂ × K => T₂ q.1 q.2)).topologicalClosure = ⊤)
    (R : P₁ → P₂ → unitary (M →L[ℂ] M) → Prop)
    (phase_eq : ∀ {p q U U'}, R p q U → R p q U' → ∃ a, U' = phase a * U)
    (act : ∀ {p q U} (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂))
      (u' v' : unitary (M →L[ℂ] M)), R p q U →
      (∀ x k, (u' : M →L[ℂ] M) (T₁ x k) = T₁ ((u : H₁ →L[ℂ] H₁) x) k) →
      (∀ y k, (v' : M →L[ℂ] M) (T₂ y k) = T₂ ((v : H₂ →L[ℂ] H₂) y) k) →
      R (σ.act p u) (τ.act q v) (star u' * U * v'))
    (smul : ∀ {p q U} (g : G) (k₁ k₂ : unitary (M →L[ℂ] M)), R p q U →
      (∀ x k, (k₁ : M →L[ℂ] M) (T₁ x k) = T₁ x ((κ g : K →L[ℂ] K) k)) →
      (∀ y k, (k₂ : M →L[ℂ] M) (T₂ y k) = T₂ y ((κ g : K →L[ℂ] K) k)) →
      R (g • p) (g • q) (k₁ * U * star k₂))
    (near : ∀ x₀, ∃ (A : Set X) (s : X → P₁) (t : X → P₂) (Ω : X → unitary (M →L[ℂ] M)),
      IsOpen A ∧ x₀ ∈ A ∧ ContinuousOn s A ∧ ContinuousOn t A ∧ IsStrongOn Ω A ∧
      ∀ x ∈ A, σ.proj (s x) = x ∧ τ.proj (t x) = x ∧ R (s x) (t x) (Ω x)) :
    Nonempty (MoritaEquivalence σ τ) := by
  let A := ofRep (WithTrivialAction G PUnit.{1}) hκ
  have hA : A.IsFramedBy κ _ := isFramedBy_ofRep hκ
  obtain ⟨c, hc⟩ := hA.exists_isSplitRepresentationClass hκ
  obtain ⟨P, _, _, ρ, ⟨μ₀⟩⟩ := exists_pairing_of_tensor σ A hT₁ hd₁ EquivariantMap.fst
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨μ, hμ⟩ := μ₀.exists_tensor_eq hT₁ hd₁
  refine (exists_stabilization_of_pairing hc μ).2 ?_
  obtain ⟨θ₁, hθ₁, hp₁, hs₁⟩ := exists_tensorUnitary hT₁ hd₁
  obtain ⟨θ₂, hθ₂, hp₂, hs₂⟩ := exists_tensorUnitary hT₂ hd₂
  obtain ⟨L₂, R₂, hL₂, hR₂⟩ := exists_tensorOperators hT₂ hd₂
  have hext : ∀ {B B' : M →L[ℂ] M}, (∀ x k, B (T₂ x k) = B' (T₂ x k)) → B = B' := fun h =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd₂)
      (forall_mem_range.2 fun q => h q.1 q.2)
  let r₀ : (ProjectiveRep.ofRep κ).Frames (WithTrivialAction G PUnit.{1}) := (default, Frame.one)
  have hr₀ : ∀ g : G, g • r₀ = A.act r₀ (κ g) := fun g =>
    (hA.smul_frame g default).trans (by rw [Subsingleton.elim (g • default) default])
  have hμl : ∀ p u, μ.frame (σ.act p u) r₀ = ρ.act (μ.frame p r₀) (θ₁ (u, 1)) := fun p u => by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p r₀ u
    rw [h, show w = θ₁ (u, 1) from Subtype.ext (μ.ext_of_tensor fun x k => by
      rw [hw, μ.left_tensor, hμ, hθ₁, OneMemClass.coe_one, one_apply_eq_self])]
  have hμr : ∀ p w, μ.frame p (A.act r₀ w) = ρ.act (μ.frame p r₀) (θ₁ (1, w)) := fun p w => by
    obtain ⟨w', hw, h⟩ := μ.frame_act_right p r₀ w
    rw [h, show w' = θ₁ (1, w) from Subtype.ext (μ.ext_of_tensor fun x k => by
      rw [hw, μ.right_tensor, hμ, hθ₁, OneMemClass.coe_one, one_apply_eq_self])]
  have hact : ∀ {p q U}, R p q U → ∀ u v,
      R (σ.act p u) (τ.act q v) (star (θ₁ (u, 1)) * U * θ₂ (v, 1)) := fun h u v =>
    act u v _ _ h (fun x k => by rw [hθ₁, OneMemClass.coe_one, one_apply_eq_self])
      fun y k => by rw [hθ₂, OneMemClass.coe_one, one_apply_eq_self]
  have hsmul : ∀ {p q U}, R p q U → ∀ g : G,
      R (g • p) (g • q) (θ₁ (1, κ g) * U * star (θ₂ (1, κ g))) := fun h g =>
    smul g _ _ h (fun x k => by rw [hθ₁, OneMemClass.coe_one, one_apply_eq_self])
      fun y k => by rw [hθ₂, OneMemClass.coe_one, one_apply_eq_self]
  -- the frame given by a frame `p` of `σ`, an operator and coordinates of a frame of the point
  have key : ∀ {q p p' U U' w w'}, σ.proj p = σ.proj p' → R p q U → R p' q U' →
      A.act r₀ w = A.act r₀ w' → ρ.act (μ.frame p r₀) (U * θ₂ (1, w)) =
        ρ.act (μ.frame p' r₀) (U' * θ₂ (1, w')) := by
    intro q p p' U U' w w' hp h h' hw
    obtain ⟨u, rfl⟩ := σ.exists_act_eq p p' hp
    obtain ⟨a, rfl⟩ := A.exists_phase_of_act_eq hw
    have h₁ := hact h u 1
    rw [τ.act_one] at h₁
    obtain ⟨b, rfl⟩ := phase_eq h₁ h'
    have hb : θ₂ (1, phase a * w') = phase a * θ₂ (1, w') := by
      have := hp₂ 0 a 1 w'
      rwa [phase_zero, one_mul, zero_add] at this
    rw [hb, mul_phase_mul, ρ.act_phase_mul, hμl, ρ.act_mul, Prod.mk_one_one, map_one, mul_one,
      mul_assoc (phase b), mul_phase_mul, ρ.act_phase_mul, mul_assoc, ← mul_assoc,
      Unitary.mul_star_self, one_mul]
  have hex : ∀ q r, ∃ p U w, σ.proj p = τ.proj q ∧ R p q U ∧ A.act r₀ w = r := fun q r => by
    obtain ⟨B, s, t, Ω, -, hx, -, -, -, h⟩ := near (τ.proj q)
    obtain ⟨hs, ht, hR⟩ := h _ hx
    obtain ⟨v, hv⟩ := τ.exists_act_eq _ q ht
    obtain ⟨w, hw⟩ := A.exists_act_eq r₀ r (Subsingleton.elim _ _)
    have h := hact hR 1 v
    rw [hv, σ.act_one] at h
    exact ⟨_, _, w, hs, h, hw⟩
  choose p U w hp hU hw using hex
  let F : P₂ → (ProjectiveRep.ofRep κ).Frames (WithTrivialAction G PUnit.{1}) → P := fun q r =>
    ρ.act (μ.frame (p q r) r₀) (U q r * θ₂ (1, w q r))
  have hF : ∀ {q r p' U' w'}, σ.proj p' = τ.proj q → R p' q U' → A.act r₀ w' = r →
      F q r = ρ.act (μ.frame p' r₀) (U' * θ₂ (1, w')) := fun {q r p' U' w'} hp' hU' hw' =>
    key ((hp q r).trans hp'.symm) (hU q r) hU' ((hw q r).trans hw'.symm)
  refine ⟨{
    tensor := T₂
    inner_tensor := hT₂
    dense_tensor := hd₂
    left := L₂
    left_tensor := hL₂
    right := R₂
    right_tensor := hR₂
    frame := F
    continuous_frame := ?_
    proj_frame := fun q r => ?_
    frame_smul := fun g q r => ?_
    frame_act_left := fun q r v => ⟨θ₂ (v, 1), hext fun y k => ?_, ?_⟩
    frame_act_right := fun q r v => ⟨θ₂ (1, v), hext fun y k => ?_, ?_⟩ }⟩
  · refine continuous_iff_continuousAt.2 fun ⟨q₀, r₁⟩ => ?_
    obtain ⟨B, s, t, Ω, hB, hx, hs, ht, hΩ, h⟩ := near (τ.proj q₀)
    let B' : Set (P₂ × (ProjectiveRep.ofRep κ).Frames (WithTrivialAction G PUnit.{1})) :=
      (fun z => τ.proj z.1) ⁻¹' B
    have hc : Continuous fun z : P₂ × (ProjectiveRep.ofRep κ).Frames
        (WithTrivialAction G PUnit.{1}) => τ.proj z.1 := τ.continuous_proj.comp continuous_fst
    obtain ⟨O, hO, hqO, hOB, v, hv, hv'⟩ := τ.exists_act_lift_near (f := Prod.fst)
      (g := fun z => t (τ.proj z.1)) (hB.preimage hc) continuous_fst.continuousOn
      (ht.comp hc.continuousOn fun z hz => hz) (fun z hz => ((h _ hz).2.1).symm) (y₀ := (q₀, r₁)) hx
    obtain ⟨O', hO', hqO', -, w', hw', hw''⟩ := A.exists_act_lift_near (f := Prod.snd)
      (g := fun _ : P₂ × (ProjectiveRep.ofRep κ).Frames (WithTrivialAction G PUnit.{1}) => r₀)
      isOpen_univ continuous_snd.continuousOn continuousOn_const
      (fun z _ => Subsingleton.elim _ _) (y₀ := (q₀, r₁)) trivial
    refine ContinuousOn.continuousAt (s := O ∩ O') ?_ ((hO.inter hO').mem_nhds ⟨hqO, hqO'⟩)
    refine ContinuousOn.congr (f := fun z => ρ.act (μ.frame (s (τ.proj z.1)) r₀)
      (Ω (τ.proj z.1) * θ₂ (v z, 1) * θ₂ (1, w' z))) (ρ.continuousOn_act_of_strong ?_ ?_)
      fun z hz => ?_
    · exact ((hΩ.comp hc.continuousOn fun z hz => hOB hz.1).mul
        (hs₂ v (fun _ => 1) _ (hv.mono inter_subset_left) (isStrongOn_const 1 _))).mul
          (hs₂ (fun _ => 1) w' _ (isStrongOn_const 1 _) (hw'.mono inter_subset_right))
    · exact μ.continuous_frame.comp_continuousOn
        ((hs.comp hc.continuousOn fun z hz => hOB hz.1).prodMk continuousOn_const)
    · obtain ⟨h₁, -, h₂⟩ := h _ (hOB hz.1)
      have h₃ := hact h₂ 1 (v z)
      rw [σ.act_one, hv' z hz.1, Prod.mk_one_one, map_one, star_one, one_mul] at h₃
      exact hF h₁ h₃ (hw'' z hz.2)
  · exact (ρ.proj_act _ _).trans ((μ.proj_frame _ _).trans (hp q r))
  · have h₁ : σ.proj (g • p q r) = τ.proj (g • q) := by rw [σ.proj_smul, τ.proj_smul, hp]
    rw [hF h₁ (hsmul (hU q r) g) (w' := κ g * w q r)
      (by rw [← A.act_mul, ← hr₀, ← A.smul_act, hw])]
    change _ = g • ρ.act _ _
    rw [ρ.smul_act, ← μ.frame_smul, hr₀, hμr, ρ.act_mul]
    have h₂ : θ₂ (1, κ g * w q r) = θ₂ (1, κ g) * θ₂ (1, w q r) := by
      rw [← map_mul, Prod.mk_mul_mk, one_mul]
    rw [h₂, ← mul_assoc, mul_assoc _ (star (θ₂ (1, κ g))), Unitary.star_mul_self, mul_one,
      mul_assoc]
  · rw [hθ₂, hL₂, OneMemClass.coe_one, one_apply_eq_self]
  · have h := hact (hU q r) 1 v
    rw [σ.act_one] at h
    rw [hF ((hp q r).trans (τ.proj_act _ _).symm) h (hw q r), ρ.act_mul, Prod.mk_one_one, map_one,
      star_one, one_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul, Prod.mk_mul_mk,
      Prod.mk_mul_mk, one_mul, one_mul, mul_one, mul_one]
  · rw [hθ₂, hR₂, OneMemClass.coe_one, one_apply_eq_self]
  · rw [hF (hp q r) (hU q r) (w' := w q r * v) (by rw [← A.act_mul, hw]), ρ.act_mul, mul_assoc,
      ← map_mul, Prod.mk_mul_mk, one_mul]

end KTheory.CompactOperatorBundle
