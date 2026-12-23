/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples

/-!
# Push-forwards of classes that are zero at an element of a commutative group

Products with a twisted class that is zero at an element `t` of a commutative group are zero at `t`,
and so are its push-forwards along open embeddings: both are formed over the points that `t` fixes.
So the push-forward along a tube, the product with a Thom class extended by zero, is zero at `t`.

## Main results

* `KTheory.CompactOperatorBundle.IsZeroAlong.push`: push-forwards along open embeddings.
* `KTheory.CompactOperatorBundle.IsZeroAlong.of_isProduct`: exterior products.
* `KTheory.CompactOperatorBundle.IsZeroAlong.of_isTubularPushforward`: push-forwards along tubes.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section push

variable {K G X X₀ H P P₀ : Type*} [Group K] [TopologicalSpace K] [IsMulCommutative K] [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₀] [MulAction G P₀]
  {τ : CompactOperatorBundle G X H P} {τ₀ : CompactOperatorBundle G X₀ H P₀}
  {φ : K →ₜ* G} {t : K} {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {z : equivariantK0 τ₀.action}
  [IsTopologicalGroup K] [CompactSpace K] [IsTopologicalGroup G] [CompactSpace G]

/-- **Push-forwards along open embeddings** of a class that is zero at `t` are zero at `t`. -/
theorem IsZeroAlong.push (h : τ₀.IsZeroAlong φ t f z) {j : EquivariantMap G X₀ X} {E : P₀ → P}
    (hE : IsBundleMap τ₀ τ j.1 E) (hj : IsOpenEmbedding j.1) :
    τ.IsZeroAlong φ t f (hE.push hj z) := by
  have hi₀ := isProperMap_fixedInclusion (X := Along φ X₀) t
  have hi := isProperMap_fixedInclusion (X := Along φ X) t
  have hb₀ := τ₀.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X₀) t)
  let j' : fixedPart (Along φ X₀) t → fixedPart (Along φ X) t := fun x =>
    ⟨Along.mk φ (j.1 x.1.out), (j.2 (φ t) x.1.out).symm.trans (congrArg j.1 x.2)⟩
  have hr : ∀ x : fixedPart (Along φ X) t, x.1.out ∈ Set.range j.1 → x ∈ Set.range j' := by
    rintro ⟨x, hx⟩ ⟨y, rfl⟩
    exact ⟨⟨Along.mk φ y, hj.injective ((j.2 (φ t) y).trans hx)⟩, rfl⟩
  have hj' : IsOpenEmbedding j' := by
    refine ⟨.of_comp ((hj.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (hj.isEmbedding.comp .subtypeVal), ?_⟩
    have : Set.range j' = (fixedInclusion (X := Along φ X) t).1 ⁻¹' Set.range j.1 :=
      Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ⟨x.1.out, rfl⟩) hr
    exact this ▸ hj.isOpen_range.preimage hi.continuous
  have hE' : IsBundleMap ((τ₀.along φ).pullback (fixedInclusion (X := Along φ X₀) t))
      ((τ.along φ).pullback (fixedInclusion (X := Along φ X) t)) j'
      (fun q : (τ₀.along φ).PullbackFrames (fixedInclusion (X := Along φ X₀) t) =>
        ⟨(j' q.1.1, Along.mk φ (E q.1.2.out)),
          (congrArg j.1 q.2).trans (hE.proj_map q.1.2.out).symm⟩) :=
    { continuous_map := ((hj'.continuous.comp ((τ₀.along φ).pullback
        (fixedInclusion (X := Along φ X₀) t)).continuous_proj).prodMk
          (hE.continuous_map.comp hb₀.continuous_map)).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun q u => Subtype.ext (Prod.ext rfl (hE.map_act q.1.2.out u))
      map_smul := fun k q => Subtype.ext (Prod.ext (Subtype.ext (j.2 (φ k) q.1.1.1.out))
        (hE.map_smul (φ k) q.1.2.out)) }
  obtain ⟨e, he, h⟩ := isZeroAlong_iff.1 h
  have hp := (τ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)).pullClass_push hi
    (map_continuous φ) hb₀ hi₀ hE hj hE' hj' (fun _ => rfl) hr z
  refine isZeroAlong_iff.2 ⟨e, he, ?_⟩
  refine (congrArg (fun y => repAct e (repAct f y)) hp).trans ?_
  refine (congrArg (repAct e) (map_repAct _ _ f _).symm).trans ((map_repAct _ _ e _).symm.trans ?_)
  exact (congrArg (hE'.push hj') h).trans (map_zero _)

end push

section product

variable {K G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group K] [TopologicalSpace K] [IsMulCommutative K]
  [Group G] [TopologicalSpace G] [TopologicalSpace X₁] [T2Space X₁] [MulAction G X₁]
  [ContinuousSMul G X₁] [TopologicalSpace X₂] [T2Space X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {σ : CompactOperatorBundle G X₁ H₁ P₁}
  {ρ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {g : EquivariantMap G (X₁ × X₂) X}

/-- **A pairing is pulled back** to the points that `t` fixes. -/
theorem Pairing.exists_isProduct_fixedPart (μ : Pairing σ ρ τ g) (φ : K →ₜ* G) (t : K) :
    ∃ (g' : EquivariantMap K (fixedPart (Along φ X₁) t × fixedPart (Along φ X₂) t)
        (fixedPart (Along φ X) t))
      (μ' : Pairing ((σ.along φ).pullback (fixedInclusion (X := Along φ X₁) t))
        ((ρ.along φ).pullback (fixedInclusion (X := Along φ X₂) t))
        ((τ.along φ).pullback (fixedInclusion (X := Along φ X) t)) g'),
      ∀ {x y z}, μ.IsProduct x y z → μ'.IsProduct
        ((σ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X₁) t)).pullClass
          (isProperMap_fixedInclusion (X := Along φ X₁) t) (map_continuous φ) x)
        ((ρ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X₂) t)).pullClass
          (isProperMap_fixedInclusion (X := Along φ X₂) t) (map_continuous φ) y)
        ((τ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)).pullClass
          (isProperMap_fixedInclusion (X := Along φ X) t) (map_continuous φ) z) := by
  have h₁ := σ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X₁) t)
  have h₂ := ρ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X₂) t)
  have h₀ := τ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)
  have hi₁ := isProperMap_fixedInclusion (X := Along φ X₁) t
  have hi₂ := isProperMap_fixedInclusion (X := Along φ X₂) t
  have hi₀ := isProperMap_fixedInclusion (X := Along φ X) t
  have hc₁ := ((σ.along φ).pullback (fixedInclusion (X := Along φ X₁) t)).continuous_proj
  have hc₂ := ((ρ.along φ).pullback (fixedInclusion (X := Along φ X₂) t)).continuous_proj
  let g' : EquivariantMap K (fixedPart (Along φ X₁) t × fixedPart (Along φ X₂) t)
      (fixedPart (Along φ X) t) :=
    ⟨⟨fun x => ⟨Along.mk φ (g.1 (x.1.1.out, x.2.1.out)),
      (g.2 (φ t) (x.1.1.out, x.2.1.out)).symm.trans (congrArg g.1 (Prod.ext x.1.2 x.2.2))⟩,
      (g.1.continuous.comp (hi₁.continuous.prodMap hi₂.continuous)).subtype_mk _⟩,
      fun k x => Subtype.ext (g.2 (φ k) (x.1.1.out, x.2.1.out))⟩
  let μ' : Pairing ((σ.along φ).pullback (fixedInclusion (X := Along φ X₁) t))
      ((ρ.along φ).pullback (fixedInclusion (X := Along φ X₂) t))
      ((τ.along φ).pullback (fixedInclusion (X := Along φ X) t)) g' :=
    { tensor := μ.tensor
      inner_tensor := μ.inner_tensor
      dense_tensor := μ.dense_tensor
      left := μ.left
      left_tensor := μ.left_tensor
      right := μ.right
      right_tensor := μ.right_tensor
      frame := fun p q => ⟨(g'.1 (p.1.1, q.1.1), Along.mk φ (μ.frame p.1.2.out q.1.2.out)),
        ((μ.proj_frame p.1.2.out q.1.2.out).trans
          (congrArg g.1 (Prod.ext (h₁.proj_map p) (h₂.proj_map q)))).symm⟩
      continuous_frame := ((g'.1.continuous.comp (hc₁.prodMap hc₂)).prodMk
        (μ.continuous_frame.comp (h₁.continuous_map.prodMap h₂.continuous_map))).subtype_mk _
      proj_frame := fun _ _ => rfl
      frame_smul := fun k p q => Subtype.ext (Prod.ext (g'.2 k (p.1.1, q.1.1))
        (μ.frame_smul (φ k) p.1.2.out q.1.2.out))
      frame_act_left := fun p q u => by
        obtain ⟨w, hw, h⟩ := μ.frame_act_left p.1.2.out q.1.2.out u
        exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
      frame_act_right := fun p q u => by
        obtain ⟨w, hw, h⟩ := μ.frame_act_right p.1.2.out q.1.2.out u
        exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩ }
  refine ⟨g', μ', fun h => Pairing.IsProduct.restrict (map_continuous φ)
    (Pairing.isPairingMap_of_comp rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl) ?_ (h₁.pullSections_translate hi₁) (h₂.pullSections_translate hi₂)
        (h₀.pullSections_translate hi₀) h⟩
  have hg := h.isHomeomorph
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨.of_comp g'.1.continuous hi₀.continuous
    (hg.isEmbedding.comp (.prodMap .subtypeVal .subtypeVal)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hg.surjective x.1.out
  have h : φ t • y = y := hg.injective ((g.2 (φ t) y).trans ((congrArg (φ t • ·) hy).trans
    (x.2.trans hy.symm)))
  exact ⟨(⟨Along.mk φ y.1, congrArg Prod.fst h⟩, ⟨Along.mk φ y.2, congrArg Prod.snd h⟩),
    Subtype.ext hy⟩

variable {μ : Pairing σ ρ τ g} {φ : K →ₜ* G} {t : K} {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))}
  {c : equivariantK0 σ.action} {u : equivariantK0 ρ.action} {z : equivariantK0 τ.action}

/-- **Products with a class that is zero at `t`** are zero at `t`. -/
theorem IsZeroAlong.of_isProduct (hc : σ.IsZeroAlong φ t f c) (h : μ.IsProduct c u z) :
    τ.IsZeroAlong φ t f z := by
  obtain ⟨g', μ', hμ'⟩ := μ.exists_isProduct_fixedPart φ t
  obtain ⟨e, he, h₀⟩ := isZeroAlong_iff.1 hc
  have hp := ((hμ' h).repAct f).repAct e
  exact isZeroAlong_iff.2 ⟨e, he, ((congrArg (fun x => μ'.IsProduct x _ _) h₀).mp hp).unique
    (μ'.isProduct_zero_left hp.isHomeomorph hp.augmentation_right)⟩

end product

variable {K G X Y Z V H H' P Q : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [IsMulCommutative K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H' Q} {φ : K →ₜ* G} {t : K}
  {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {q : V → ℝ} {S : SpinorModule G V q}
  {c : equivariantK0 σ.action}

/-- **Push-forwards along tubes** of a class that is zero at `t` are zero at `t`. -/
theorem IsZeroAlong.of_isTubularPushforward (hc : σ.IsZeroAlong φ t f c) {b : EquivariantMap G Z X}
    {j : EquivariantMap G (Y × V) Z} {hj : IsOpenEmbedding j.1}
    {x : equivariantK0 (τ.pullback b).action} (h : ∃ κ, τ.IsTubularPushforward b j hj κ S c x) :
    (τ.pullback b).IsZeroAlong φ t f x := by
  obtain ⟨μ, z, hz, rfl⟩ := h
  exact (hc.of_isProduct hz).push (τ.isBundleMap_frameMap _ b j fun _ => rfl) hj

end KTheory.CompactOperatorBundle
