/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.Comparison
import Canon.Lemmas.KTheory.Morita.FieldTensor
import Canon.Lemmas.KTheory.PushForward.Absorbing

/-!
# Morita equivalences from maps of frames that are equivariant up to a cocycle

Let two bundles of algebras of compact operators over one space have frames for the same Hilbert
space.  A map of the frames over the identity that commutes with the unitary operators need not
commute with the group.  If it does so up to unitary operators that form a cocycle of the group,
then the bundles are Morita equivalent.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_moritaEquivalence_of_cocycle`: this Morita equivalence.
-/

noncomputable section

open Set FurtherNotions.CrossedProduct

namespace KTheory.CompactOperatorBundle

variable {G X H P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H P₁} {τ : CompactOperatorBundle G X H P₂}

/-- **A map of frames that is equivariant up to a cocycle** gives a Morita equivalence: the operator
`W (g, p)` compares the frame `Φ p` with the translate by `g` of that of the frame `g⁻¹ p`. -/
theorem nonempty_moritaEquivalence_of_cocycle {Φ : P₁ → P₂} (hΦ : Continuous Φ)
    (hproj : ∀ p, τ.proj (Φ p) = σ.proj p) (hΦa : ∀ p u, Φ (σ.act p u) = τ.act (Φ p) u)
    {W : G × P₁ → unitary (H →L[ℂ] H)} (hW : IsStrongOn W univ)
    (hWΦ : ∀ g p, τ.act (Φ p) (W (g, p)) = g • Φ (g⁻¹ • p))
    (hmul : ∀ g h p, W (g * h, p) = W (g, p) * W (h, g⁻¹ • p))
    (hact : ∀ g p u, W (g, σ.act p u) = star u * W (g, p) * u) :
    Nonempty (MoritaEquivalence σ τ) := by
  classical
  let _ := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨K, _, _, _, _, -, ⟨T, hT, hd⟩, -, -, -⟩ :=
    exists_absorbing H (I := Empty) (fun _ => H) fun _ => H
  obtain ⟨θ, hθ, hp, hs⟩ := exists_tensorUnitary hT hd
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
  have hext : ∀ {u v : unitary (L2 G K →L[ℂ] L2 G K)},
      (∀ x k, (u : L2 G K →L[ℂ] L2 G K) (fieldTensor G hT x k) =
        (v : L2 G K →L[ℂ] L2 G K) (fieldTensor G hT x k)) → u = v :=
    fun h => Subtype.ext (ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 (dense_fieldTensor hT hd))
      (forall_mem_range.2 fun q => h q.1 q.2))
  have hconst : ∀ (u : unitary (H →L[ℂ] H)) (u' : unitary (L2 G K →L[ℂ] L2 G K)),
      (∀ x k, (u' : L2 G K →L[ℂ] L2 G K) (fieldTensor G hT x k) =
        fieldTensor G hT ((u : H →L[ℂ] H) x) k) →
      u' = fieldOp (isStrongOn_const (X := G) (θ (u, 1)) univ) := fun u u' hu =>
    hext fun x k => by
      rw [hu, fieldOp_fieldTensor hT _ h1 (fun _ w => ?_) k, hone]
      · rfl
      · rw [hθ]
  have htrans : ∀ (h : G) (k : unitary (L2 G K →L[ℂ] L2 G K)),
      (∀ x w, (k : L2 G K →L[ℂ] L2 G K) (fieldTensor G hT x w) =
        fieldTensor G hT x ((leftTranslation G K h : L2 G K →L[ℂ] L2 G K) w)) →
      k = leftTranslation G K h := fun h k hk => hext fun x w => by
    rw [hk, leftTranslation_fieldTensor]
  have hmap : ∀ u v, θ (u * v, 1) = θ (u, 1) * θ (v, 1) := fun u v => by
    rw [← map_mul, Prod.mk_mul_mk, one_mul]
  have hstar : ∀ u, θ (star u, 1) = star (θ (u, 1)) := fun u => by
    rw [Unitary.star_eq_inv, Unitary.star_eq_inv, ← map_inv, Prod.inv_mk, inv_one]
  -- the operators of the translates of a frame
  let O : P₁ → unitary (H →L[ℂ] H) → G → unitary (K →L[ℂ] K) := fun p u g =>
    θ (W (g⁻¹, g⁻¹ • p) * u, 1)
  refine nonempty_moritaEquivalence_of_comparison (κ := leftTranslation G K)
    (fun v => continuousOn_univ.1 (isStrongOn_leftTranslation v))
    (inner_fieldTensor hT) (dense_fieldTensor hT hd) (inner_fieldTensor hT)
    (dense_fieldTensor hT hd)
    (fun p q U => ∃ u, τ.act (Φ p) u = q ∧ ∃ hO : IsStrongOn (O p u) univ, U = fieldOp hO)
    ?_ ?_ ?_ ?_
  · rintro p _ _ _ ⟨u, rfl, hO, rfl⟩ ⟨u', hu, hO', rfl⟩
    obtain ⟨a, rfl⟩ := τ.exists_phase_of_act_eq hu
    refine ⟨a, fieldOp_eq_phase_mul hO hO' fun g => ?_⟩
    have h := hp a 0 (W (g⁻¹, g⁻¹ • p) * u) 1
    rw [phase_zero, one_mul, add_zero] at h
    rw [← h, ← mul_phase_mul]
  · rintro p _ _ u v u' v' ⟨w, rfl, hO, rfl⟩ hu hv
    obtain rfl := hconst u u' hu
    obtain rfl := hconst v v' hv
    have h₁ : IsStrongOn (fun _ : G => θ (u, 1)) univ := isStrongOn_const _ _
    have h₂ : IsStrongOn (fun _ : G => θ (v, 1)) univ := isStrongOn_const _ _
    have he : ∀ g, O (σ.act p u) (star u * w * v) g = star (θ (u, 1)) * O p w g * θ (v, 1) :=
      fun g => by
        simp only [O, σ.smul_act, hact, ← hstar, ← hmap]
        congr 2
        simp only [mul_assoc]
        rw [← mul_assoc u, Unitary.mul_star_self, one_mul]
    refine ⟨star u * w * v, ?_, ((h₁.star.mul hO).mul h₂).congr fun g _ => he g, ?_⟩
    · rw [hΦa, τ.act_mul, τ.act_mul]
      congr 1
      rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self, one_mul]
    · rw [fieldOp_eq_mul _ (h₁.star.mul hO) h₂ he, fieldOp_mul h₁.star hO, fieldOp_star h₁]
  · rintro p _ _ h k₁ k₂ ⟨u, rfl, hO, rfl⟩ hk₁ hk₂
    obtain rfl := htrans h k₁ hk₁
    obtain rfl := htrans h k₂ hk₂
    have he : ∀ g, O (h • p) (W (h, h • p) * u) g = O p u (h⁻¹ * g) := fun g => by
      simp only [O, mul_inv_rev, inv_inv, mul_smul]
      rw [hmul, inv_inv, smul_inv_smul, mul_assoc]
    have hO' : IsStrongOn (O (h • p) (W (h, h • p) * u)) univ := fun v =>
      ((hO v).comp (by fun_prop) (mapsTo_univ (fun g => h⁻¹ * g) _)).congr fun g _ => by
        rw [he]
        rfl
    refine ⟨W (h, h • p) * u, ?_, hO', ?_⟩
    · rw [← τ.act_mul, hWΦ, inv_smul_smul, τ.smul_act]
    · rw [leftTranslation_mul_fieldOp hO hO' he, mul_assoc, Unitary.mul_star_self, mul_one]
  · intro x₀
    obtain ⟨A, hA, hx, s, hs', hsx⟩ := σ.exists_section x₀
    have h : IsStrongOn (fun y : X × G => O (s y.1) 1 y.2) (A ×ˢ univ) := by
      refine hs _ _ _ ?_ (isStrongOn_const 1 _)
      refine IsStrongOn.mul (hW.comp ?_ (mapsTo_univ _ _)) (isStrongOn_const 1 _)
      have hi : ContinuousOn (fun y : X × G => y.2⁻¹) (A ×ˢ univ) := continuous_snd.inv.continuousOn
      exact hi.prodMk (σ.continuous_smul.comp_continuousOn
        (hi.prodMk (hs'.comp continuousOn_fst fun y hy => hy.1)))
    have hO : ∀ x, IsStrongOn (O (s x) 1) univ := fun x => by
      refine hs _ _ _ ?_ (isStrongOn_const 1 _)
      refine IsStrongOn.mul (hW.comp ?_ (mapsTo_univ _ _)) (isStrongOn_const 1 _)
      have hi : ContinuousOn (fun g : G => g⁻¹) univ := continuous_inv.continuousOn
      exact hi.prodMk (σ.continuous_smul.comp_continuousOn (hi.prodMk continuousOn_const))
    exact ⟨A, s, fun x => Φ (s x), fun x => fieldOp (hO x), hA, hx, hs', hΦ.comp_continuousOn hs',
      isStrongOn_fieldOp hO h, fun x hx => ⟨hsx x hx, (hproj _).trans (hsx x hx), 1, τ.act_one _,
        hO x, rfl⟩⟩

end KTheory.CompactOperatorBundle
