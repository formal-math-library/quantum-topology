/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# Base change for push-forwards in multiples of a twisting

The push-forward of a class of functions in a multiple of a twisting is pulled back along a proper
map of the spaces and a homomorphism of the groups to the push-forward of the pulled back class.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.pullAlong`: products are pulled back.
* `KTheory.CompactOperatorBundle.IsStablePush.pull`: base change.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section along

variable {G K X₁ X₂ X Y₁ Y₂ Y H₁ H₂ H P₁ P₂ P Q₁ Q₂ : Type} [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction K Y₁] [ContinuousSMul K Y₁]
  [TopologicalSpace Y₂] [MulAction K Y₂] [ContinuousSMul K Y₂]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₁] [MulAction K Q₁]
  [TopologicalSpace Q₂] [MulAction K Q₂] {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {σ₁ : CompactOperatorBundle K Y₁ H₁ Q₁} {σ₂ : CompactOperatorBundle K Y₂ H₂ Q₂}
  {f : EquivariantMap G (X₁ × X₂) X} {φ : K →ₜ* G}

/-- The pull-back of a product of twistings for another group. -/
def Pairing.pullAlong (μ : Pairing τ₁ τ₂ τ f) {g₁ : Y₁ → X₁} {F₁ : Q₁ → P₁}
    (h₁ : IsBundleMapAlong φ.toMonoidHom σ₁ τ₁ g₁ F₁) {g₂ : Y₂ → X₂} {F₂ : Q₂ → P₂}
    (h₂ : IsBundleMapAlong φ.toMonoidHom σ₂ τ₂ g₂ F₂) {f' : EquivariantMap K (Y₁ × Y₂) Y}
    {e : EquivariantMap K Y (Along φ X)} (h : ∀ q, (e.1 (f'.1 q)).out = f.1 (g₁ q.1, g₂ q.2)) :
    Pairing σ₁ σ₂ ((τ.along φ).pullback e) f' where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨(f'.1 (σ₁.proj p, σ₂.proj q), Along.mk φ (μ.frame (F₁ p) (F₂ q))),
    (h _).trans ((congrArg f.1 (Prod.ext (h₁.proj_map p).symm (h₂.proj_map q).symm)).trans
      (μ.proj_frame (F₁ p) (F₂ q)).symm)⟩
  continuous_frame := ((f'.1.continuous.comp ((σ₁.continuous_proj.comp continuous_fst).prodMk
    (σ₂.continuous_proj.comp continuous_snd))).prodMk
      (μ.continuous_frame.comp ((h₁.continuous_map.comp continuous_fst).prodMk
        (h₂.continuous_map.comp continuous_snd)))).subtype_mk _
  proj_frame _ _ := rfl
  frame_smul k p q := Subtype.ext (Prod.ext
    ((congrArg f'.1 (Prod.ext (σ₁.proj_smul k p) (σ₂.proj_smul k q))).trans (f'.2 k _))
    ((congrArg₂ μ.frame (h₁.map_smul k p) (h₂.map_smul k q)).trans
      (μ.frame_smul (φ k) (F₁ p) (F₂ q))))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left (F₁ p) (F₂ q) u
    exact ⟨w, hw, Subtype.ext (Prod.ext
      (congrArg (fun x => f'.1 (x, σ₂.proj q)) (σ₁.proj_act p u))
      ((congrArg (μ.frame · (F₂ q)) (h₁.map_act p u)).trans h))⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right (F₁ p) (F₂ q) v
    exact ⟨w, hw, Subtype.ext (Prod.ext
      (congrArg (fun x => f'.1 (σ₁.proj p, x)) (σ₂.proj_act q v))
      ((congrArg (μ.frame (F₁ p)) (h₂.map_act q v)).trans h))⟩

end along

section pull

variable {G K V W X X' H P P' : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'}

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space X] [T2Space X']

/-- **Base change of push-forwards** in multiples, for another group. -/
theorem IsStablePush.pull {ψ : K →* G} (hψ : Continuous ψ) {f : X' → X} {F : P' → P}
    (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f) {J : EquivariantMap G V X}
    {hJ : IsOpenEmbedding J.1} {v : W → V} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w) {J' : EquivariantMap K W X'} (hJ' : IsOpenEmbedding J'.1)
    (hJJ' : ∀ w, f (J'.1 w) = J.1 (v w)) (hrange : ∀ x, f x ∈ Set.range J.1 → x ∈ Set.range J'.1)
    {u z} (h : τ.IsStablePush hJ u z) :
    τ'.IsStablePush hJ' (scalarPull hψ hv hvg u) (hb.pullClass hf hψ z) := by
  obtain ⟨Q₀, _, _, σ₀, c₀, Q, _, _, τ₁, ν, D, z₁, hc₀, hz₁, hD⟩ := h
  let φ : K →ₜ* G := ⟨ψ, hψ⟩
  let e₀ : EquivariantMap K (WithTrivialAction K PUnit.{1})
      (Along φ (WithTrivialAction G PUnit.{1})) :=
    ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
  have hfg : ∀ (k : K) (x : X'), f (k • x) = ψ k • f x := fun k x => by
    obtain ⟨p, rfl⟩ := τ'.surjective_proj x
    rw [← τ'.proj_smul, ← hb.proj_map, hb.map_smul, τ.proj_smul, hb.proj_map]
  let e : EquivariantMap K X' (Along φ X) := ⟨⟨f, hf.continuous⟩, hfg⟩
  have hσ := σ₀.isBundleMapAlong_pullback φ e₀
  have hτ := τ₁.isBundleMapAlong_pullback φ e
  have hpt := isProperMap_of_unique fun x => (e₀.1 x).out
  obtain ⟨D', hD'⟩ := D.exists_pull (φ := φ) (f := e) hJ hf hJ' hv hvg hJJ' hrange
  refine ⟨_, _, _, (σ₀.along φ).pullback e₀, hσ.pullClass hpt hψ c₀, _, _, _,
    (τ₁.along φ).pullback e, ν.pullAlong hb hσ fun _ => rfl, D', hτ.pullClass hf hψ z₁,
    hc₀.pullClass hσ hpt hψ, ?_, ?_⟩
  · exact Pairing.IsProduct.restrict hψ (Pairing.isPairingMap_of_comp rfl rfl (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl) (Homeomorph.prodUnique _ _).isHomeomorph
      (hb.pullSections_translate hf) (hσ.pullSections_translate hpt)
      (hτ.pullSections_translate hf) hz₁
  · exact (τ₁.pullClass_eq_pullbackK0 φ e hf z₁) ▸ hD' hD

end pull

end KTheory.CompactOperatorBundle
