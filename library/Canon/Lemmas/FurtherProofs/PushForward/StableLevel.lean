/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.MonodromySplitting
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# The level of a twisting times one of a point

The product of a twisting of a simply connected compact group with one of a point has the level of
the twisting.

## Main results

* `KTheory.CompactOperatorBundle.HasLoopMonodromy.of_pairing`: the monodromy does not change.
* `FurtherProofs.PushForward.hasLevel_of_pairing`: **the level does not change.**
-/

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace KTheory.CompactOperatorBundle

variable {G X Y H₁ H₂ H P Q P' ι : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  [TopologicalSpace P'] [MulAction G P'] [Fintype ι] {τ : CompactOperatorBundle G X H₁ P}
  {σ : CompactOperatorBundle G Y H₂ Q} {τ' : CompactOperatorBundle G X H P'}

/-- **The monodromy does not change** when a twisting is multiplied by one that splits over a
frame. -/
theorem HasLoopMonodromy.of_pairing (ν : Pairing τ σ τ' EquivariantMap.fst) {q : Q}
    {π : G →* unitary (H₂ →L[ℂ] H₂)} (hπ : ∀ v, Continuous fun g => (π g : H₂ →L[ℂ] H₂) v)
    (hq : ∀ g, g • q = σ.act q (π g)) {a : (ι → ℝ) → G} (ha : Continuous a)
    (hadd : ∀ y y', a (y + y') = a y * a y') (hint : ∀ m : ι → ℤ, a (fun x => (m x : ℝ)) = 1)
    {γ : ℝ → X} {ℓ : ι → ℝ} (h : τ.HasLoopMonodromy a γ ℓ) : τ'.HasLoopMonodromy a γ ℓ := by
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨θ, hθ, hθp, hθs⟩ := exists_tensorUnitary ν.inner_tensor ν.dense_tensor
  have hact : ∀ p u v, ν.frame (τ.act p u) (σ.act q v) = τ'.act (ν.frame p q) (θ (u, v)) :=
    fun p u v => by
      obtain ⟨w₁, hw₁, h₁⟩ := ν.frame_act_left p (σ.act q v) u
      obtain ⟨w₂, hw₂, h₂⟩ := ν.frame_act_right p q v
      rw [h₁, h₂, τ'.act_mul]
      refine congrArg _ (Subtype.ext (ν.ext_of_tensor fun x y => ?_))
      rw [hθ, Submonoid.coe_mul, hw₁, hw₂, mul_apply_eq_comp, ν.left_tensor, ν.right_tensor]
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  have hπa : IsStrongOn (fun q : ℝ × (ι → ℝ) => π (a q.2)) (Icc 0 1 ×ˢ univ) := fun v =>
    ((hπ v).comp (ha.comp continuous_snd)).continuousOn
  let S₀ : LoopSplitting τ' a γ :=
    { frame := fun s => ν.frame (S.frame s) q
      continuous_frame := ν.continuous_frame.comp_continuousOn
        (S.continuous_frame.prodMk continuousOn_const)
      proj_frame := fun s hs => (ν.proj_frame _ _).trans (S.proj_frame s hs)
      rep := fun s y => θ (S.rep s y, π (a y))
      continuous_rep := hθs _ _ _ S.continuous_rep hπa
      rep_add := fun s hs y y' => by
        rw [S.rep_add s hs, hadd, map_mul, ← Prod.mk_mul_mk, map_mul]
      rep_int := fun s hs m => by rw [S.rep_int s hs, hint, map_one, Prod.mk_one_one, map_one]
      smul_frame := fun s hs y => by rw [← ν.frame_smul, S.smul_frame s hs, hq, hact] }
  refine hasLoopMonodromy_of_splitting _ hγ S₀ (θ (w, 1)) ?_ fun y => ?_
  · change ν.frame (S.frame 1) q = _
    rw [← hw, ← hact, σ.act_one]
  · let e : UnitAddCircle := ((∑ x, ℓ x * y x : ℝ) : UnitAddCircle)
    have hu : w * S.rep 1 y = phase e * (S.rep 0 y * w) := by
      refine Subtype.ext ?_
      rw [coe_phase_mul, Submonoid.coe_mul, Submonoid.coe_mul, AddCircle.toCircle_apply_mk,
        div_one]
      exact hS S w hw.symm _
    have h₀ := hθp e 0 (S.rep 0 y * w) (π (a y))
    rw [phase_zero, one_mul, add_zero, ← hu] at h₀
    change θ _ * θ _ = phase e * (θ _ * θ _)
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, h₀]

end KTheory.CompactOperatorBundle

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieAlgebra.IsKilling
  QuantumGroup

/-- **The level does not change** when a twisting is multiplied by one of a point. -/
theorem hasLevel_of_pairing {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
    {I : J → Type} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
    {e : (Σ j, I j) ≃ ↥b.support} {K K₀ K' P Q₀ Q : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀] [Nontrivial K₀]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] [Nontrivial K']
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₀] [MulAction G Q₀]
    [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G (Conjugation G) K P}
    {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K₀ Q₀}
    {τ' : CompactOperatorBundle G (Conjugation G) K' Q}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {κ : J → ℤ}
    (hτ : HasLevel φ H C e τ κ)
    (ν : CompactOperatorBundle.Pairing τ σ₀ τ' EquivariantMap.fst) : HasLevel φ H C e τ' κ := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  obtain ⟨q, -⟩ := σ₀.surjective_proj (WithTrivialAction.mk PUnit.unit)
  obtain ⟨π, hπ, hq⟩ := σ₀.exists_splitting q fun _ => Subsingleton.elim _ _
  obtain ⟨a, ha, hadd, hint, hm⟩ := hτ.exists_monodromy
  have hcont : Continuous a := by
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
    have h : Continuous fun y => toMatrix G (a y) :=
      (NormedSpace.exp_continuous.comp (by fun_prop)).congr fun y => (ha y).symm
    exact (h.subtype_mk _).subtype_mk _
  exact hasLevel_of_monodromies hG hτ.isFactorDecomposition ha fun j i => (hm j i).imp fun ℓ h =>
    ⟨h.1, h.2.1, h.2.2.of_pairing ν hπ hq hcont hadd hint⟩

end FurtherProofs.PushForward
