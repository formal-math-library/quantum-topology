/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.MoritaTube
import Canon.Lemmas.KTheory.PushForward.PulledMultiples
import Canon.Lemmas.KTheory.PushForward.PointTwistings
import Canon.Lemmas.KTheory.PushForward.TubeOrientation

/-!
# Identifications of twistings along tubes

The twistings of the source and the target of a tube can be identified as soon as this is so after
multiplication with twistings of points.

## Main results

* `KTheory.KOrientation.nonempty_identification_of_tube`: this identification.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G L X Y Z X₀ Y₀ Z₀ V W H₁ H₂ K P₁ P₂ T₀ T₁ Q₂ Q₃ Q₀ T₀' T₁' : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MulAction L Z] [ContinuousSMul L Z]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace Y₀] [T2Space Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [TopologicalSpace Z₀] [MulAction L Z₀] [ContinuousSMul L Z₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₁] [MulAction L P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace T₀] [MulAction L T₀] [TopologicalSpace T₁] [MulAction G T₁]
  [TopologicalSpace Q₂] [MulAction L Q₂] [TopologicalSpace Q₃] [MulAction G Q₃]
  [TopologicalSpace Q₀] [MulAction G Q₀] [TopologicalSpace T₀'] [MulAction G T₀']
  [TopologicalSpace T₁'] [MulAction G T₁']
  {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  {f : EquivariantMap G X Y} {a b : ℕ} {φ : G →ₜ* L} (h : EquivariantMap G X (Along φ Z))
  {σ : CompactOperatorBundle L Z H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {σ₁ : CompactOperatorBundle L Z₀ K T₀} {τ₁ : CompactOperatorBundle G X₀ K T₁}
  {A : CompactOperatorBundle L (WithTrivialAction L PUnit.{1}) K Q₂}
  {B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃}
  {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀}
  {σ' : CompactOperatorBundle G Y₀ K T₀'} {τ' : CompactOperatorBundle G X₀ K T₁'}

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **The twistings of the source and the target of a tube can be identified** if this is so after
multiplication with twistings of points. -/
theorem KOrientation.nonempty_identification_of_tube {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) {O : KOrientation f a b}
    (hO : O = ofTube S T hX hY hj h₀) {cZ : EquivariantMap L (Suspended L Z a) Z₀}
    (ρ : Pairing (σ.suspension a) A σ₁ (cZ.compMap EquivariantMap.fst))
    (ρ' : Pairing (τ.suspension b) B τ₁ (cX.compMap EquivariantMap.fst))
    {p : Q₂} (hp : ∀ g : L, g • p = p) {p' : Q₃} (hp' : ∀ g : G, g • p' = p')
    {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    {e : EquivariantMap G Y₀ (Along φ Z₀)} (he : IsProperMap e.1)
    (hc : ∀ y, (e.1 (cY.1 y)).out = cZ.1 ((h.1 y.1).out, WithTrivialAction.mk y.2.out))
    {u u'} (hu : A.IsSplitRepresentationClass (1 : L →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u')
    (ν : Pairing τ₁ σ₀ τ' EquivariantMap.fst)
    (μ : Pairing ((σ₁.along φ).pullback e) σ₀ σ' EquivariantMap.fst)
    {c₀ : EquivariantMap G (Y₀ × V) X₀} (hc₀ : ∀ y, c₀.1 y = (j.1 y).1)
    (κ : Pairing σ' (trivialTwisting G V ℂ) (τ'.pullback c₀) ⟨ContinuousMap.id _, fun _ _ => rfl⟩) :
    Nonempty (MoritaEquivalence (((σ.along φ).pullback h).pullback (O.normal.toBase a))
      (τ.pullback O.tubeToBase)) := by
  subst hO
  have hcY : ∀ y, cY.1 ((cY.symm hY).1 y) = y := (hY.homeomorph cY.1).apply_symm_apply
  have hcX : ∀ y, cX.1 ((cX.symm hX).1 y) = y := (hX.homeomorph cX.1).apply_symm_apply
  have hY' : IsProperMap (cY.symm hY).1 := (hY.homeomorph cY.1).symm.isProperMap
  obtain ⟨S', iS, aS, B', s, v, μ₁, hs, hv, -⟩ := ρ.exists_pulledMultiple hp hu φ h hY' e he
    fun y => (congrArg (fun y => (e.1 y).out) (hcY y)).symm.trans (hc _)
  have hpt : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (WithTrivialAction G PUnit.{1} ×
      WithTrivialAction G PUnit.{1}) (WithTrivialAction G PUnit.{1})).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨R, iR, aR, W', ⟨κ₀⟩⟩ := exists_pairing_of_tensor B σ₀ hM hd EquivariantMap.fst hpt
  obtain ⟨w₀, hw₀, -⟩ := σ₀.existsUnique_isSplitRepresentationClass
    (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨w, -, hw⟩ := κ₀.exists_isProduct_one hpt hu' hw₀
  obtain ⟨ν', -⟩ := Pairing.exists_isAssociated (g' := cX.compMap EquivariantMap.fst) ρ' ν κ₀ hpt
    fun _ _ _ => rfl
  obtain ⟨F, hF, -⟩ := exists_isBundleMap_of_smul_eq B' B hs hp' id
  obtain ⟨μ', -⟩ := Pairing.exists_isAssociated (g' := EquivariantMap.fst) μ₁ μ
    (κ₀.mapSource (f' := EquivariantMap.fst) hF σ₀.isBundleMap_id fun _ => rfl) hpt fun _ _ _ => rfl
  have hl := (((σ.along φ).pullback h).suspension a).isBundleMap_id.lift (cY.symm hY) cY
    (hY.homeomorph cY.1).symm_apply_apply
  exact (ofTube S T hX hY hj h₀).nonempty_moritaEquivalence (KOrientedBundle.productCoordinate S)
    (eX := cX) hY (c₀ := c₀) (fun v => (hc₀ _).trans (hcX _).symm) hw ν'
    (μ'.mapSource (f' := cY.compMap EquivariantMap.fst) hl W'.isBundleMap_id fun _ => rfl) κ

end KTheory
