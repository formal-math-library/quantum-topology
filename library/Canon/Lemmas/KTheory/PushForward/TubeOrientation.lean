/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Correspondence
import Canon.Lemmas.KTheory.PushForward.Embedding
import Canon.Lemmas.KTheory.PushForward.Formula

/-!
# `K`-orientations from tubes in other coordinates

An open embedding of the product of `X × ℝᵃ` with a representation in the product of `Y × ℝᵇ` with
another one may be given in other coordinates of `X × ℝᵃ` and `Y × ℝᵇ`.  The push-forward of the
`K`-orientation is then the push-forward along that embedding, after multiplication of the twistings
with those of points.

## Main definitions

* `KTheory.KOrientation.ofTube`: the orientation.

## Main results

* `KTheory.KOrientation.exists_tubePush`: its push-forward.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The inverse of an equivariant homeomorphism. -/
def EquivariantMap.symm {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G X Y) (hf : IsHomeomorph f.1) :
    EquivariantMap G Y X :=
  ⟨⟨(hf.homeomorph f.1).symm, (hf.homeomorph f.1).symm.continuous⟩, fun g y =>
    (hf.homeomorph f.1).symm_apply_eq.2 <| (congrArg (g • ·)
      ((hf.homeomorph f.1).apply_symm_apply y).symm).trans (f.2 g _).symm⟩

section tube

variable {G X Y X₀ Y₀ V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace X₀] [MulAction G X₀] [TopologicalSpace Y₀] [MulAction G Y₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  {f : EquivariantMap G X Y} {a b : ℕ}

variable (X a) in
/-- The point of the product bundle times `ℝᵃ` with given coordinates. -/
def KOrientation.joinTotal : EquivariantMap G (Suspended G X a × V)
    (Suspended G (KOrientedBundle.ofSpinors X S).Total a) :=
  have h : Continuous fun w : Suspended G X a × V =>
      (⟨w.1.1, w.2⟩ : (KOrientedBundle.ofSpinors X S).Total) :=
    continuous_induced_rng.2 (continuous_fst.fst.prodMk continuous_snd)
  ⟨⟨fun w => (⟨w.1.1, w.2⟩, w.1.2), h.prodMk continuous_fst.snd⟩, fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem KOrientation.isHomeomorph_joinTotal : IsHomeomorph (joinTotal X S a).1 :=
  Homeomorph.isHomeomorph
    { toFun := (joinTotal X S a).1
      invFun := (splitTotal X S a).1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (joinTotal X S a).1.continuous
      continuous_invFun := (splitTotal X S a).1.continuous }

/-- **The `K`-orientation of a tube** given in other coordinates. -/
def KOrientation.ofTube {cX : EquivariantMap G (Suspended G Y b) X₀} (hX : IsHomeomorph cX.1)
    {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) : KOrientation f a b :=
  KOrientation.ofEmbedding S T
    ⟨⟨fun v => ((cX.symm hX).1 (j.1 (cY.1 v.1, v.2)).1, (j.1 (cY.1 v.1, v.2)).2), by fun_prop⟩,
      fun g v => by
        have h : j.1 (cY.1 (g • v.1), g • v.2) = g • j.1 (cY.1 v.1, v.2) := by
          rw [cY.2]
          exact j.2 g (cY.1 v.1, v.2)
        change ((cX.symm hX).1 (j.1 (cY.1 (g • v.1), g • v.2)).1,
          (j.1 (cY.1 (g • v.1), g • v.2)).2) = _
        rw [h]
        exact Prod.ext ((cX.symm hX).2 g _) rfl⟩
    (((hX.homeomorph cX.1).symm.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp
      (hj.comp (hY.isOpenEmbedding.prodMap IsOpenEmbedding.id))) h₀

/-- The tube of this orientation. -/
theorem KOrientation.tube_ofTube {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) (v : Suspended G X a × V) :
    (ofTube S T hX hY hj h₀).tube.1 ((joinTotal X S a).1 v) =
      ((cX.symm hX).1 (j.1 (cY.1 v.1, v.2)).1, (j.1 (cY.1 v.1, v.2)).2) :=
  rfl

end tube

section push

variable {G X Y X₀ Y₀ V W H₁ H₂ K P₁ P₂ A₁ T₁ Q₂ Q₃ : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace Y₀] [T2Space Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace A₁] [MulAction G A₁] [TopologicalSpace T₁] [MulAction G T₁]
  [TopologicalSpace Q₂] [MulAction G Q₂] [TopologicalSpace Q₃] [MulAction G Q₃]
  {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  {f : EquivariantMap G X Y} {a b : ℕ}
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {α₁ : CompactOperatorBundle G Y₀ K A₁} {τ₁ : CompactOperatorBundle G X₀ K T₁}
  {A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₂}
  {B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃}

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **The push-forward of the orientation of a tube** is that along the tube, with the twistings
multiplied. -/
theorem KOrientation.exists_tubePush {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x)
    (θ : MoritaEquivalence (σ.pullback ((ofTube S T hX hY hj h₀).normal.toBase a))
      (τ.pullback (ofTube S T hX hY hj h₀).tubeToBase))
    (ν₁ : Pairing ((τ.suspension b).pullback (cX.symm hX)) A τ₁ EquivariantMap.fst)
    (μ₁ : Pairing ((σ.suspension a).pullback (cY.symm hY)) B α₁ EquivariantMap.fst)
    {p : Q₂} (hp : ∀ g : G, g • p = p) {p' : Q₃} (hp' : ∀ g : G, g • p' = p')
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
    (hX' : IsProperMap (cX.symm hX).1) (hY' : IsProperMap (cY.symm hY).1)
    {u u' x₁ y₁} (hu : A.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u')
    (x : σ.TwistedKDegree a)
    (hx₁ : μ₁.IsProduct (((σ.suspension a).isBundleMap_pullback
      (cY.symm hY)).isBundleMapAlong_id.pullClass hY' continuous_id x.1) u' x₁)
    (hy₁ : ν₁.IsProduct (((τ.suspension b).isBundleMap_pullback
      (cX.symm hX)).isBundleMapAlong_id.pullClass hX' continuous_id
        ((ofTube S T hX hY hj h₀).pushforward σ τ θ x).1) u y₁) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (c₀ : equivariantK0 σ₀.action) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ' : CompactOperatorBundle G X₀ K P) (ν : Pairing τ₁ σ₀ τ' EquivariantMap.fst)
      (y : equivariantK0 τ'.action) (A' : Type) (_ : TopologicalSpace A') (_ : MulAction G A')
      (α' : CompactOperatorBundle G Y₀ K A') (μ : Pairing α₁ σ₀ α' EquivariantMap.fst)
      (x : equivariantK0 α'.action)
      (z : equivariantK0 (τ'.pullback (compFst i : EquivariantMap G (X₀ × W) X₀)).action),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      ν.IsProduct y₁ c₀ y ∧ μ.IsProduct x₁ c₀ x ∧
      (∃ κ, τ'.IsTubularPushforward (compFst i : EquivariantMap G (X₀ × W) X₀) j hj κ S x z) ∧
      τ'.IsThomImage i T (τ'.pullbackK0 i hi' y) z := by
  have hhY : IsHomeomorph (cY.symm hY).1 := (hY.homeomorph cY.1).symm.isHomeomorph
  have hhX : IsHomeomorph (cX.symm hX).1 := (hX.homeomorph cX.1).symm.isHomeomorph
  let t : EquivariantMap G (Y₀ × V) (Suspended G (KOrientedBundle.ofSpinors X S).Total a) :=
    (joinTotal X S a).compMap ⟨⟨fun y => ((cY.symm hY).1 y.1, y.2), by fun_prop⟩,
      fun g y => Prod.ext ((cY.symm hY).2 g y.1) rfl⟩
  have ht : IsHomeomorph t.1 := (isHomeomorph_joinTotal S).comp (hhY.prodMap IsHomeomorph.id)
  have hcY : ∀ y, cY.1 ((cY.symm hY).1 y) = y := (hY.homeomorph cY.1).apply_symm_apply
  have htj : ∀ y, (ofTube S T hX hY hj h₀).tube.1 (t.1 y) =
      ((cX.symm hX).1 (j.1 y).1, (j.1 y).2) := fun y => by
    refine (tube_ofTube S T hX hY hj h₀ ((cY.symm hY).1 y.1, y.2)).trans ?_
    rw [hcY]
  obtain ⟨s, hs, hw⟩ := θ.exists_isProduct ((ofTube S T hX hY hj h₀).normal.thomHom a σ x)
  have hy := ((ofTube S T hX hY hj h₀).pushforward_eq_iff σ τ θ x _).1 rfl
  exact (ofTube S T hX hY hj h₀).exists_correspondence S (KOrientedBundle.productCoordinate S)
    (KOrientedBundle.isProperMap_productCoordinate S) rfl hhX hX' hhY hY' ht (fun _ => rfl) hj
    htj ((σ.suspension a).isBundleMap_pullback (cY.symm hY))
    ((τ.suspension b).isBundleMap_pullback (cX.symm hX)) θ.left.pairing θ.pairing
    θ.left.isRepresentationClass_unit.isSplitRepresentationClass_one hs hw hy hi hi' ν₁ μ₁ hp hp' hM
      hd hM' hd' hM₂ hd₂ hu hu' hx₁
    hy₁

end push

end KTheory
