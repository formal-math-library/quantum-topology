/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.FurtherProofs.PushPull.ExteriorTwisting
import Canon.Lemmas.FurtherProofs.PushPull.PowerFrames
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert

/-!
# Frames of products of twistings

The product of two frames is moved by the products of unitary operators.  The products of one
twisting with two twistings of a point have the same frames, up to a unitary operator.  Frames of a
twisting over points of its group have products in the powers of the twisting.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_unitaryProduct`: the products of operators.
* `KTheory.CompactOperatorBundle.Pairing.exists_frameMap`: the map of frames.
* `KTheory.ConjugationTwisting.PowerSystem.exists_baseFrame`: products of frames.
-/

noncomputable section

open Set Topology

namespace KTheory

/-- A phase of the first operator is one of the product. -/
theorem UnitaryProduct.hom_phase_mul {H₁ H₂ H : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : UnitaryProduct H₁ H₂ H) (e : UnitAddCircle) (u : unitary (H₁ →L[ℂ] H₁))
    (v : unitary (H₂ →L[ℂ] H₂)) : D.hom (phase e * u, v) = phase e * D.hom (u, v) := by
  have h := D.map_phase e 0 u v
  rwa [phase_zero, one_mul, add_zero] at h

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- **Products of operators move products of frames.** -/
theorem exists_unitaryProduct (μ : Pairing τ₁ τ₂ τ f) : ∃ D : UnitaryProduct H₁ H₂ H,
    (∀ u v x y, (D.hom (u, v)).1 (μ.tensor x y) = μ.tensor (u.1 x) (v.1 y)) ∧
    (∀ p q u v, μ.frame (τ₁.act p u) (τ₂.act q v) = τ.act (μ.frame p q) (D.hom (u, v))) ∧
    ∀ p q u, μ.frame (τ₁.act p u) q = τ.act (μ.frame p q) (D.hom (u, 1)) := by
  obtain ⟨η, hη, hphase, hstrong⟩ := exists_tensorUnitary μ.inner_tensor μ.dense_tensor
  refine ⟨⟨η, hphase, hstrong⟩, hη, and_iff_left_of_imp (fun h p q u => ?_) |>.2
    fun p q u v => ?_⟩
  · rw [← h, τ₂.act_one]
  obtain ⟨w, hw, h⟩ := μ.frame_act_left p (τ₂.act q v) u
  obtain ⟨w', hw', h'⟩ := μ.frame_act_right p q v
  rw [h, h', τ.act_mul]
  refine congrArg _ (Subtype.ext (μ.ext_of_tensor fun x y => ?_))
  rw [hη, Submonoid.coe_mul, hw, hw', mul_apply_eq_comp, μ.left_tensor, μ.right_tensor]

variable {S S' Q Q' : Type} [TopologicalSpace S] [MulAction G S] [TopologicalSpace S']
  [MulAction G S'] [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction G Q']
  {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ S}
  {σ' : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ S'}
  {ρ : CompactOperatorBundle G X₁ H Q} {ρ' : CompactOperatorBundle G X₁ H Q'}

/-- **Two products of one twisting with twistings of a point have the same frames**, up to the
unitary operator between the two tensor products. -/
theorem exists_frameMap (ν : Pairing τ₁ σ ρ EquivariantMap.fst)
    (ν' : Pairing τ₁ σ' ρ' EquivariantMap.fst) :
    ∃ (w : unitary (H →L[ℂ] H)) (Φ : Q → Q'), Continuous Φ ∧ (∀ q, ρ'.proj (Φ q) = ρ.proj q) ∧
      ∀ q u, Φ (ρ.act q u) = ρ'.act (Φ q) (w * u * star w) := by
  obtain ⟨D, hD, -, hν⟩ := ν.exists_unitaryProduct
  obtain ⟨D', hD', -, hν'⟩ := ν'.exists_unitaryProduct
  obtain ⟨e, he⟩ := VonNeumannAlgebra.HilbertTensor.exists_isometryEquiv ν.tensor ν.inner_tensor
    (Submodule.dense_iff_topologicalClosure_eq_top.2 ν.dense_tensor)
  obtain ⟨e', he'⟩ := VonNeumannAlgebra.HilbertTensor.exists_isometryEquiv ν'.tensor
    ν'.inner_tensor (Submodule.dense_iff_topologicalClosure_eq_top.2 ν'.dense_tensor)
  let w : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm (e.symm.trans e')
  have hw : ∀ x y, w.1 (ν.tensor x y) = ν'.tensor x y := fun x y => by
    change e' (e.symm (ν.tensor x y)) = _
    rw [← he, e.symm_apply_apply, he']
  have hwD : ∀ u, w * D.hom (u, 1) = D'.hom (u, 1) * w := fun u =>
    Subtype.ext (ν.ext_of_tensor fun x y => by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp, hD, hw, hw,
        hD'])
  obtain ⟨s, -⟩ := σ.surjective_proj (WithTrivialAction.mk PUnit.unit)
  obtain ⟨s', -⟩ := σ'.surjective_proj (WithTrivialAction.mk PUnit.unit)
  have key : ∀ p p' u u', ρ.act (ν.frame p s) u = ρ.act (ν.frame p' s) u' →
      ρ'.act (ν'.frame p s') (w * u * star w) = ρ'.act (ν'.frame p' s') (w * u' * star w) := by
    intro p p' u u' h
    have hp := congrArg ρ.proj h
    rw [ρ.proj_act, ρ.proj_act, ν.proj_frame, ν.proj_frame] at hp
    obtain ⟨v, rfl⟩ := τ₁.exists_act_eq p p' hp
    rw [hν, ρ.act_mul] at h
    obtain ⟨θ, rfl⟩ := ρ.exists_phase_of_act_eq h
    rw [hν', ρ'.act_mul, mul_phase_mul, mul_assoc (phase θ), ρ'.act_phase_mul, ← mul_assoc w, hwD]
    simp only [mul_assoc]
  have hex : ∀ q, ∃ p u, ρ.act (ν.frame p s) u = q := fun q => by
    obtain ⟨p, hp⟩ := τ₁.surjective_proj (ρ.proj q)
    exact ⟨p, ρ.exists_act_eq _ _ ((ν.proj_frame p s).trans hp)⟩
  choose p u hpu using hex
  refine ⟨w, fun q => ρ'.act (ν'.frame (p q) s') (w * u q * star w),
    continuous_iff_continuousAt.2 fun q₀ => ?_, fun q => ?_, fun q v => ?_⟩
  · obtain ⟨U, hU, hqU, t, ht, htp⟩ := τ₁.exists_section (ρ.proj q₀)
    have hts : ContinuousOn (fun q => (t (ρ.proj q), s)) (ρ.proj ⁻¹' U) :=
      (ht.comp ρ.continuous_proj.continuousOn fun q hq => hq).prodMk continuousOn_const
    have hts' : ContinuousOn (fun q => (t (ρ.proj q), s')) (ρ.proj ⁻¹' U) :=
      (ht.comp ρ.continuous_proj.continuousOn fun q hq => hq).prodMk continuousOn_const
    obtain ⟨O, hO, hqO, hOU, v, hv, hvq⟩ := ρ.exists_act_lift_near (f := id)
      (hU.preimage ρ.continuous_proj) continuousOn_id (ν.continuous_frame.comp_continuousOn hts)
      (fun q hq => ((ν.proj_frame _ _).trans (htp _ hq)).symm) hqU
    refine ((ρ'.continuousOn_act_of_strong (((isStrongOn_const w O).mul hv).mul
      (isStrongOn_const (star w) O)) ((ν'.continuous_frame.comp_continuousOn hts').mono hOU)).congr
        fun q hq => ?_).continuousAt (hO.mem_nhds hqO)
    exact key _ _ _ _ ((hpu q).trans (hvq q hq).symm)
  · conv_rhs => rw [← hpu q]
    rw [ρ'.proj_act, ρ.proj_act, ν'.proj_frame, ν.proj_frame]
    rfl
  · refine (key _ (p q) _ (u q * v) ((hpu _).trans ?_)).trans ?_
    · rw [← ρ.act_mul, hpu]
    · rw [ρ'.act_mul]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc (star w) w, Unitary.star_mul_self, one_mul]

end CompactOperatorBundle.Pairing

namespace ConjugationTwisting.PowerSystem

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

/-- **Products of frames of a twisting** as frames of its power, with suspension coordinates
zero. -/
theorem exists_baseFrame (T : PowerSystem τ d) (k : ℕ) :
    ∃ (θ : (Fin k → unitary (K →L[ℂ] K)) →* unitary (K →L[ℂ] K)) (R : (Fin k → P) → T.Frames k),
      Continuous R ∧
      (∀ p, (T.twisting k).proj (R p) = fun i => (τ.proj (p i), WithTrivialAction.mk 0)) ∧
      (∀ (g : Fin k → G) p, R (fun i => g i • p i) = g • R p) ∧
      (∀ p u, R (fun i => τ.act (p i) (u i)) = (T.twisting k).act (R p) (θ u)) ∧
      (∀ (e : Fin k → UnitAddCircle) u, θ (fun i => phase (e i) * u i) = phase (∑ i, e i) * θ u) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (u : Fin k → Y → unitary (K →L[ℂ] K)) (s : Set Y),
        (∀ i, IsStrongOn (u i) s) → IsStrongOn (fun y => θ fun i => u i y) s := by
  obtain ⟨θ, F, hF, hFp, hFg, hFa, hθ⟩ := T.exists_productFrame k
  let e : P → τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) := fun p =>
    ⟨((τ.proj p, WithTrivialAction.mk 0), p), rfl⟩
  have he : Continuous e := ((τ.continuous_proj.prodMk continuous_const).prodMk
    continuous_id).subtype_mk _
  refine ⟨θ, fun p => F fun i => e (p i), hF.comp (continuous_pi fun i =>
    he.comp (continuous_apply i)), fun p => funext (hFp _), fun g p => ?_, fun p u => ?_, hθ⟩
  · rw [← hFg]
    exact congrArg F (funext fun i =>
      Subtype.ext (Prod.ext (Prod.ext (τ.proj_smul (g i) (p i)) rfl) rfl))
  · rw [← hFa]
    exact congrArg F (funext fun i =>
      Subtype.ext (Prod.ext (Prod.ext (τ.proj_act (p i) (u i)) rfl) rfl))

end ConjugationTwisting.PowerSystem

end KTheory
