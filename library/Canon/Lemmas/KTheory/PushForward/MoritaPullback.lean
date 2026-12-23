/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence

/-!
# Pull-back of Morita equivalences

Maps of twistings over one equivariant map `f` pull Morita equivalences of their targets back to
Morita equivalences of their sources.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.pullbackLeft`: the pull-back of a tensor product.
* `KTheory.CompactOperatorBundle.MoritaEquivalence.pullbackAlong`: the pull-back.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {Y : Type} {G X Z H H₁ H₂ H₃ P P₁ P₂ P₃ Q Q₂ : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace P₃] [MulAction G P₃]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q₂] [MulAction G Q₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {κ : CompactOperatorBundle G Z H₃ P₃}
  {ρ : CompactOperatorBundle G X H P} {σ' : CompactOperatorBundle G Y H₁ Q} {F : Q → P₁}

/-- The tensor product of a twisting of `X` with one of a point, pulled back along an equivariant
map `f : Y → X` and a map of twistings over it. -/
def Pairing.pullbackLeft (μ : Pairing σ κ ρ EquivariantMap.fst) {f : EquivariantMap G Y X}
    (hF : IsBundleMap σ' σ f.1 F) : Pairing σ' κ (ρ.pullback f) EquivariantMap.fst where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨(σ'.proj p, μ.frame (F p) q),
    (hF.proj_map p).symm.trans (μ.proj_frame (F p) q).symm⟩
  continuous_frame := Continuous.subtype_mk ((σ'.continuous_proj.comp continuous_fst).prodMk
    (μ.continuous_frame.comp ((hF.continuous_map.comp continuous_fst).prodMk continuous_snd))) _
  proj_frame _ _ := rfl
  frame_smul g p q := Subtype.ext (Prod.ext (σ'.proj_smul g p)
    ((congrArg (fun r => μ.frame r (g • q)) (hF.map_smul g p)).trans (μ.frame_smul g (F p) q)))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left (F p) q u
    exact ⟨w, hw, Subtype.ext (Prod.ext (σ'.proj_act p u) ((congrArg (fun r => μ.frame r q)
      (hF.map_act p u)).trans h))⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right (F p) q v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Pull-back of Morita equivalences** along maps of twistings over one equivariant map. -/
def MoritaEquivalence.pullbackAlong {τ : CompactOperatorBundle G X H₂ P₂}
    (e : MoritaEquivalence σ τ) {f : EquivariantMap G Y X} {τ' : CompactOperatorBundle G Y H₂ Q₂}
    {F₂ : Q₂ → P₂} (hF : IsBundleMap σ' σ f.1 F) (hF₂ : IsBundleMap τ' τ f.1 F₂) :
    MoritaEquivalence σ' τ' where
  Fibre := e.Fibre
  Frames := e.stable.PullbackFrames f
  stable := e.stable.pullback f
  left := { e.left with pairing := e.left.pairing.pullbackLeft hF }
  pairing := e.pairing.pullbackLeft hF₂

end KTheory.CompactOperatorBundle
