/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.CornerCycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.CornerSignature
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceSplit
import Canon.Lemmas.TopManifold.SolidTorusGluingBoundary

/-!
# The 4-manifold bounded by a splice

Two compact 4-manifolds bounded by `M` and `N`, glued along solid tori, form a compact 4-manifold
bounded by the splice of `M` and `N`.

## Main definitions

* `FurtherTheory.RhoInvariant.SpliceFilling`: the glued 4-manifold with its pieces and its
  boundary.

## Main results

* `FurtherTheory.RhoInvariant.IsSplice.exists_filling`: it exists.
-/

open Set Metric Topology AlgebraicTopology FarTopology.Rho TopologicalFour.InfiniteRank
open TopManifold TopManifold.IsRhoInvariant TopManifold.SolidTorusGluing

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {M N L V W : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  [TopologicalSpace V] [TopologicalSpace W] {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)}

/-- A 4-manifold `X` bounded by a splice `L` of `M` and `N`: it is made of 4-manifolds `V` and `W`
bounded by `M` and `N`, glued along the solid tori. -/
structure SpliceFilling (iM : C(M, V)) (iN : C(N, W)) (f : C(Outside η, L)) (g : C(Outside ν, L))
    (X : Type) [TopologicalSpace X] extends CornerGluing iM iN (boundary 4 X) where
  /-- The boundary. -/
  iL : C(L, X)
  /-- The glued space is a manifold. -/
  isTopologicalManifold : IsTopologicalManifold 4 X
  /-- It is compact. -/
  compactSpace : CompactSpace X
  /-- The splice is embedded. -/
  isEmbedding : IsEmbedding iL
  /-- It is the boundary. -/
  range_eq : range iL = boundary 4 X
  /-- Its first piece lies in the boundary of `V`. -/
  comp_left : iL.comp f = (eV.comp iM).comp (outsideIncl η)
  /-- Its second piece lies in the boundary of `W`. -/
  comp_right : iL.comp g = (eW.comp iN).comp (outsideIncl ν)
  /-- The solid tori are identified. -/
  comp_solid : (eV.comp iM).comp (solid η) = (eW.comp iN).comp (solid ν)
  /-- Nothing else is. -/
  inter_subset : range eV ∩ range eW ⊆ range ((eV.comp iM).comp (solid η))
  /-- The collapse onto `V` keeps `W`. -/
  keep : ∀ x ∈ range eW, ∀ t, collapseV.H (t, x) ∈ range eW
  /-- Relative fundamental cycles of `V` and `W` add up to one of `X`. -/
  isRelativeFundamentalCycle : ∀ {zV : singularChain V 4} {zW : singularChain W 4},
    IsRelativeFundamentalCycle zV → IsRelativeFundamentalCycle zW →
      singularChainBoundary X 4 (toCornerGluing.chain zV zW) ∈ singularChainsIn X (boundary 4 X) 3 →
        IsRelativeFundamentalCycle (toCornerGluing.chain zV zW)

/-- **The 4-manifold bounded by a splice.** -/
theorem IsSplice.exists_filling [CompactSpace V] [CompactSpace W] {f : C(Outside η, L)}
    {g : C(Outside ν, L)} (h : IsSplice η ν f g) (hV : IsTopologicalManifold 4 V)
    (hW : IsTopologicalManifold 4 W) {iM : C(M, V)} {iN : C(N, W)} (hiM : IsEmbedding iM)
    (hiN : IsEmbedding iN) (hM : range iM = boundary 4 V) (hN : range iN = boundary 4 W) :
    ∃ (X : Type) (_ : TopologicalSpace X), Nonempty (SpliceFilling iM iN f g X) := by
  have hj₁ : IsEmbedding (iM ∘ η) := hiM.comp h.left.isEmbedding
  have hj₂ : IsEmbedding (iN ∘ ν) := hiN.comp h.right.isEmbedding
  have hs₁ : range (iM ∘ η) ⊆ boundary 4 V := (range_comp_subset_range _ _).trans hM.subset
  have hs₂ : range (iN ∘ ν) ⊆ boundary 4 W := (range_comp_subset_range _ _).trans hN.subset
  have := hV.t2Space
  have := hW.t2Space
  have := t2Space_glued hV hj₁ hW hj₂
  obtain ⟨iL, hiL, hL, hf, hg⟩ := exists_boundaryMap hV hW hiM hiN hM hN h.left h.right
    h.isClosedEmbedding_left h.isClosedEmbedding_right h.cover h.eq_iff
  obtain ⟨S, hSl, hSr, -⟩ := exists_solidTorusSeam hV hj₁ hs₁ hW hj₂ hs₂
  obtain ⟨cV, hcV⟩ : ∃ c : Collapse (range (inlMap (iM ∘ η) (iN ∘ ν)))
      (range (inrMap (iM ∘ η) (iN ∘ ν))), ∀ x ∈ range (inrMap (iM ∘ η) (iN ∘ ν)), ∀ t,
        c.H (t, x) ∈ range (inrMap (iM ∘ η) (iN ∘ ν)) := by
    rw [hSl, hSr]
    exact ⟨S.collapseB, fun x hx t => S.push_mem_A Seam.continuous_stepB
      (fun s hs => (le_abs.1 hs).elim (fun h => Seam.stepB_of_le h) fun h =>
        Seam.stepB_of_nonpos (by linarith)) (fun _ => Seam.stepB_nonneg) t hx⟩
  obtain ⟨cW⟩ : Nonempty (Collapse (range (inrMap (iM ∘ η) (iN ∘ ν)))
      (range (inlMap (iM ∘ η) (iN ∘ ν)))) := by
    rw [hSl, hSr]
    exact ⟨S.collapseA⟩
  have hmeet : range (inlMap (iM ∘ η) (iN ∘ ν)) ∩ range (inrMap (iM ∘ η) (iN ∘ ν)) ⊆
      range (((inlMap (iM ∘ η) (iN ∘ ν)).comp iM).comp (solid η)) := by
    rintro _ ⟨⟨v, rfl⟩, w, hw⟩
    obtain ⟨u, hu, rfl, -⟩ := (inlMap_eq_inrMap_iff hj₁.injective hj₂.injective).1 hw.symm
    exact ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl⟩
  have hsolid : ((inlMap (iM ∘ η) (iN ∘ ν)).comp iM).comp (solid η) =
      ((inrMap (iM ∘ η) (iN ∘ ν)).comp iN).comp (solid ν) := ContinuousMap.ext fun p =>
    (inlMap_eq_inrMap_iff hj₁.injective hj₂.injective).2
      ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.2.2, rfl, rfl⟩
  refine ⟨Glued (iM ∘ η) (iN ∘ ν), inferInstance, ⟨{
    eV := inlMap _ _
    eW := inrMap _ _
    isEmbedding_eV := (isClosedEmbedding_inlMap hV hj₁ hW hj₂).isEmbedding
    isEmbedding_eW := (isClosedEmbedding_inrMap hV hj₁ hW hj₂).isEmbedding
    collapseV := cV
    collapseW := cW
    inter_left := fun x hx => (hmeet hx).elim fun p hp => ⟨solid η p, hp⟩
    inter_right := fun x hx => (hmeet hx).elim fun p hp =>
      ⟨solid ν p, (DFunLike.congr_fun hsolid p).symm.trans hp⟩
    rest := ?_
    iL := iL
    isTopologicalManifold := isTopologicalManifold_glued hV hj₁ hs₁ hW hj₂ hs₂
    compactSpace := inferInstance
    isEmbedding := hiL
    range_eq := hL
    comp_left := ContinuousMap.ext hf
    comp_right := ContinuousMap.ext hg
    comp_solid := hsolid
    inter_subset := hmeet
    keep := hcV
    isRelativeFundamentalCycle := fun hzV hzW hb =>
      isRelativeFundamentalCycle_glued hV hj₁ hs₁ hW hj₂ hs₂ hzV hzW hb }⟩⟩
  rw [boundary_glued hV hj₁ hs₁ hW hj₂ hs₂, ← hM, ← hN, ContinuousMap.coe_comp,
    ContinuousMap.coe_comp, range_comp, range_comp]
  exact union_subset_union (image_mono sdiff_subset) (image_mono sdiff_subset)

end FurtherTheory.RhoInvariant

end
