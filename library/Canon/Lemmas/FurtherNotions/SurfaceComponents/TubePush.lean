/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PulledPush
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubeImage

/-!
# Pull-back followed by push-forward as image along a tube

For the `K`-orientation of a tube, pull-back followed by push-forward gives the image along this
tube.

## Main results

* `FurtherNotions.SurfaceComponents.isStableTubeImage_pushPull`: **the push-forward is the image along
  the tube.**
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle Topology

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section thom

variable {G X W H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {i : EquivariantMap G X X} {r : W → ℝ} {T : SpinorModule G W r}

/-- Extension after pull-back along the identity. -/
theorem push_pullbackK0 (hi : ∀ x, i.1 x = x) (hi' : IsProperMap i.1) (ho : IsOpenEmbedding i.1)
    (y : equivariantK0 τ.action) :
    (τ.isBundleMap_pullback i).push ho (τ.pullbackK0 i hi' y) = y := by
  refine (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl) (fun r => ?_) y).trans
    (k0_map_id (fun _ _ => rfl) y)
  have h : ∀ s, (τ.isBundleMap_pullback i).extendSection ho (τ.pullbackSection i hi' s) = s :=
    fun s => Subtype.ext (funext fun p =>
      ((τ.isBundleMap_pullback i).injective ho.injective).extend_apply (fun q => s.1 q.1.2) 0
        ⟨(τ.proj p, p), hi _⟩)
  refine Unitization.ext ?_ ?_
  · simp [sectionUnitMap, pullbackUnit, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, pullbackUnit, Unitization.algebraMap_eq_inl, h]

/-- An image under the Thom homomorphism for a pull-back along the identity is a product with the
Thom class. -/
theorem isProduct_of_isThomImage (hi : ∀ x, i.1 x = x) (hi' : IsProperMap i.1)
    {y : equivariantK0 τ.action} {w} (h : τ.IsThomImage i T (τ.pullbackK0 i hi' y) w) :
    ∃ (E : τ.PullbackFrames (compFst (V := W) i) → P × W)
      (hE : IsBundleMap (τ.pullback (compFst (V := W) i)) (τ.prodSpace W) id E),
      (τ.prodPairing W).IsProduct y T.thomClass (hE.push IsOpenEmbedding.id w) := by
  have hE : IsBundleMap (τ.pullback (compFst (V := W) i)) (τ.prodSpace W) id
      fun q => (q.1.2, q.1.1.2) :=
    { continuous_map := (continuous_snd.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
      proj_map := fun q => Prod.ext (q.2.symm.trans (hi _)) rfl
      map_act := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  obtain rfl : i = ⟨ContinuousMap.id _, fun _ _ => rfl⟩ := Subtype.ext (ContinuousMap.ext hi)
  have hp := Pairing.IsProduct.push (μ' := τ.prodPairing W) (τ.isBundleMap_pullback _)
    (trivialTwisting G W ℂ).isBundleMap_id hE IsOpenEmbedding.id IsOpenEmbedding.id
    IsOpenEmbedding.id rfl rfl (fun _ _ => rfl) IsHomeomorph.id (fun _ => rfl) h
  rw [push_id] at hp
  exact ⟨_, hE, (congrArg (fun y => (τ.prodPairing W).IsProduct y T.thomClass _)
    (push_pullbackK0 hi hi' IsOpenEmbedding.id y)).mp hp⟩

variable {Y V A : Type} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [TopologicalSpace A] [MulAction G A] {α : CompactOperatorBundle G Y H A}
  {q : V → ℝ} {S : SpinorModule G V q} {j : EquivariantMap G (Y × V) (X × W)}
  {hj : IsOpenEmbedding j.1}

/-- **Push-forwards along tubes** are images along them. -/
theorem isTubeImage_of_isTubularPushforward (hi : ∀ x, i.1 x = x) (hi' : IsProperMap i.1)
    {x : equivariantK0 α.action} {y : equivariantK0 τ.action} {w}
    (h : ∃ κ, τ.IsTubularPushforward (compFst (V := W) i) j hj κ S x w)
    (h' : τ.IsThomImage i T (τ.pullbackK0 i hi' y) w) :
    IsTubeImage α τ hj S.thomClass T.thomClass x y := by
  obtain ⟨E, hE, hw⟩ := isProduct_of_isThomImage hi hi' h'
  obtain ⟨u, hu⟩ : ∃ u, (α.prodPairing V).IsProduct x S.thomClass u := by
    obtain ⟨μ, z, hz, -⟩ := h
    exact ((α.prodPairing V).existsUnique_isProduct IsHomeomorph.id hz.augmentation_left
      hz.augmentation_right).exists
  obtain ⟨F, hF, rfl⟩ := exists_isBundleMap_of_isTubularPushforward τ α S h hu
  rw [hE.push_push IsOpenEmbedding.id hF hj] at hw
  exact ⟨_, hE.comp hF, u, hu, hw⟩

end thom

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
/-- **Pull-back followed by push-forward** for the orientation of a tube, after multiplication of
the twistings, is the image along the tube. -/
theorem isStableTubeImage_pushPull {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) {O : KOrientation f a b}
    (hO : O = .ofTube S T hX hY hj h₀)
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
    {e : EquivariantMap G Y₀ (Along φ Z₀)} (he : IsProperMap e.1)
    (hc : ∀ y, (e.1 (cY.1 y)).out = cZ.1 ((h.1 y.1).out, WithTrivialAction.mk y.2.out))
    {u u'} (hu : A.IsSplitRepresentationClass (1 : L →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u')
    (x : σ.TwistedKDegree a) {z y₁} (hz : ρ.IsProduct x.1 u z)
    (hy : ρ'.IsProduct (O.pushPull h θ x).1 u' y₁) :
    IsStableTubeImage ((σ₁.along φ).pullback e) τ₁ hj S.thomClass T.thomClass
      ((σ₁.along φ).pullbackK0 e he (σ₁.alongK0 φ z)) y₁ := by
  obtain ⟨Q₀, _, _, σ₀, c₀, P, _, _, τ', ν, y, A', _, _, α', μ, x', w, hc₀, hν, hμ, hw, hw'⟩ :=
    KOrientation.exists_pulledTubePush S T h hX hY hj h₀ hO θ ρ ρ' hp hp' hM hd hM' hd' hM₂ hd₂
      (i := ⟨ContinuousMap.id _, fun _ _ => rfl⟩) (fun _ => rfl) isProperMap_id he hc hu hu' x hz hy
  exact ⟨Q₀, _, _, σ₀, c₀, A', _, _, α', μ, x', P, _, _, τ', ν, y, hc₀, hμ, hν,
    isTubeImage_of_isTubularPushforward (fun _ => rfl) isProperMap_id hw hw'⟩

end FurtherNotions.SurfaceComponents
