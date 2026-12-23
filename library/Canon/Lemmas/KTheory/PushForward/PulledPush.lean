/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.PushPull
import Canon.Lemmas.KTheory.PushForward.MappedSource
import Canon.Lemmas.KTheory.PushForward.PulledMultiples
import Canon.Lemmas.KTheory.PushForward.TubeOrientation

/-!
# Pull-back followed by push-forward along tubes

The values of pull-back followed by push-forward, for the `K`-orientation of a tube, are found along
this tube once the twistings have been multiplied by twistings of points.

## Main results

* `KTheory.KOrientation.exists_pulledTubePush`: pull-back followed by push-forward along a tube.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G L X Y Z X₀ Y₀ Z₀ V W H₁ H₂ K P₁ P₂ T₀ T₁ Q₂ Q₃ : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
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
  {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  {f : EquivariantMap G X Y} {a b : ℕ} {φ : G →ₜ* L} (h : EquivariantMap G X (Along φ Z))
  {σ : CompactOperatorBundle L Z H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {σ₁ : CompactOperatorBundle L Z₀ K T₀} {τ₁ : CompactOperatorBundle G X₀ K T₁}
  {A : CompactOperatorBundle L (WithTrivialAction L PUnit.{1}) K Q₂}
  {B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃}

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **Pull-back followed by push-forward along a tube**, with the twistings multiplied. -/
theorem KOrientation.exists_pulledTubePush {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) {O : KOrientation f a b}
    (hO : O = ofTube S T hX hY hj h₀)
    (θ : MoritaEquivalence (((σ.along φ).pullback h).pullback (O.normal.toBase a))
      (τ.pullback O.tubeToBase))
    {cZ : EquivariantMap L (Suspended L Z a) Z₀}
    (ρ : Pairing (σ.suspension a) A σ₁ (cZ.compMap EquivariantMap.fst))
    (ρ' : Pairing (τ.suspension b) B τ₁ (cX.compMap EquivariantMap.fst))
    {p : Q₂} (hp : ∀ g : L, g • p = p) {p' : Q₃} (hp' : ∀ g : G, g • p' = p')
    {M : θ.left.Space →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ
      (Set.range fun q : θ.left.Space × K => M q.1 q.2)).topologicalClosure = ⊤)
    {M' : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM' : ∀ v v' w w', inner ℂ (M' v w) (M' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (Set.range fun q : K × K => M' q.1 q.2)).topologicalClosure = ⊤)
    {M₂ : θ.Fibre →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM₂ : ∀ v v' w w', inner ℂ (M₂ v w) (M₂ v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₂ : (Submodule.span ℂ (Set.range fun q : θ.Fibre × K => M₂ q.1 q.2)).topologicalClosure = ⊤)
    {i : EquivariantMap G X₀ X₀} (hi : ∀ y, i.1 y = y) (hi' : IsProperMap i.1)
    {e : EquivariantMap G Y₀ (Along φ Z₀)} (he : IsProperMap e.1)
    (hc : ∀ y, (e.1 (cY.1 y)).out = cZ.1 ((h.1 y.1).out, WithTrivialAction.mk y.2.out))
    {u u'} (hu : A.IsSplitRepresentationClass (1 : L →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u')
    (x : σ.TwistedKDegree a) {z y₁} (hz : ρ.IsProduct x.1 u z)
    (hy : ρ'.IsProduct (O.pushPull h θ x).1 u' y₁) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (c₀ : equivariantK0 σ₀.action) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ' : CompactOperatorBundle G X₀ K P) (ν : Pairing τ₁ σ₀ τ' EquivariantMap.fst)
      (y : equivariantK0 τ'.action) (A' : Type) (_ : TopologicalSpace A') (_ : MulAction G A')
      (α' : CompactOperatorBundle G Y₀ K A')
      (μ : Pairing ((σ₁.along φ).pullback e) σ₀ α' EquivariantMap.fst)
      (x : equivariantK0 α'.action) (w : equivariantK0 (τ'.pullback (compFst (V := W) i)).action),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      ν.IsProduct y₁ c₀ y ∧
      μ.IsProduct ((σ₁.along φ).pullbackK0 e he (σ₁.alongK0 φ z)) c₀ x ∧
      (∃ κ, τ'.IsTubularPushforward (compFst (V := W) i) j hj κ S x w) ∧
      τ'.IsThomImage i T (τ'.pullbackK0 i hi' y) w := by
  subst hO
  have hcY : ∀ y, cY.1 ((cY.symm hY).1 y) = y := (hY.homeomorph cY.1).apply_symm_apply
  have hcX : ∀ y, cX.1 ((cX.symm hX).1 y) = y := (hX.homeomorph cX.1).apply_symm_apply
  have hX' : IsProperMap (cX.symm hX).1 := (hX.homeomorph cX.1).symm.isProperMap
  have hY' : IsProperMap (cY.symm hY).1 := (hY.homeomorph cY.1).symm.isProperMap
  obtain ⟨S', _, _, B', s, v, μ, hs, hv, hμ⟩ := ρ.exists_pulledMultiple hp hu φ h hY' e he fun y =>
    (congrArg (fun y => (e.1 y).out) (hcY y)).symm.trans (hc _)
  have hy₁ := hy.mapSource ((τ.suspension b).isBundleMap_pullback (cX.symm hX)) hX'
    (f' := EquivariantMap.fst) (Homeomorph.prodUnique _ _).isHomeomorph fun q => (hcX q.1).symm
  exact exists_tubePush S T hX hY hj h₀ θ _ μ hp' hs hM hd hM' hd' hM₂ hd₂ hi hi' hX' hY' hu' hv
    (σ.pullbackClass φ h a x) (hμ x _ hz) hy₁

end KTheory
