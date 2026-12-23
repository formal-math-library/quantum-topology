/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.SeamCycle
import Canon.Lemmas.FurtherTheory.RhoInvariant.SpliceCycle
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SpherePointCocycle

/-!
# Fundamental cycles of a splice

If the pieces of a splice keep their orientations, the two cycles into which a fundamental cycle
of the splice can be cut are fundamental cycles.

## Main definitions

* `FurtherTheory.RhoInvariant.KeepsOrientation`: a piece keeps its orientation.

## Main results

* `FurtherTheory.RhoInvariant.IsSplice.isFundamentalCycle`: the fundamental cycle of a piece.
-/

open Set Metric Topology AlgebraicTopology FarTopology.Rho TopologicalFour.InfiniteRank Module
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {M N L : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)} {g : C(Outside ν, L)}

/-- The piece `f` keeps its orientation in the manifold `L`: off the closed solid torus it is
differentiable and its differential carries the orientation of `M` to that of `L`. -/
def KeepsOrientation (oM : Manifold.Orientation (𝓡 3) M) (oL : Manifold.Orientation (𝓡 3) L)
    (η : C(Circle × ℂ, M)) (f : C(Outside η, L)) : Prop :=
  ∃ F : M → L, (∀ x : Outside η, F x = f x) ∧ ∀ x ∉ η '' {u | ‖u.2‖ ≤ 1},
    MDifferentiableAt (𝓡 3) (𝓡 3) F x ∧ oM.PreservesAt oL F x

/-- **The fundamental cycle of a piece of a splice.**  If a fundamental cycle of the splice is, up
to a boundary, the sum of chains of the two pieces, and a chain of the solid torus completes the
first of them to a cycle, this is a fundamental cycle. -/
theorem IsSplice.isFundamentalCycle [T2Space M] [ConnectedSpace M] [T2Space L]
    (h : IsSplice η ν f g) {oM : Manifold.Orientation (𝓡 3) M} {oL : Manifold.Orientation (𝓡 3) L}
    (ho : KeepsOrientation oM oL η f) {z : singularChain L 3}
    (hz : Manifold.IsFundamentalCycle oL z)
    {a : singularChain (Outside η) 3} {b : singularChain (Outside ν) 3} {w : singularChain L 4}
    (hw : singularChainBoundary L 4 w = z - singularChainPush 3 f a - singularChainPush 3 g b)
    {s : singularChain (Circle × closedBall (0 : ℂ) 1) 3}
    (hs : singularChainBoundary M 3
      (singularChainPush 3 (outsideIncl η) a + singularChainPush 3 (solid η) s) = 0) :
    Manifold.IsFundamentalCycle oM
      (singularChainPush 3 (outsideIncl η) a + singularChainPush 3 (solid η) s) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  obtain ⟨F, hF, hFo⟩ := ho
  set B := η '' {u | ‖u.2‖ ≤ 1} with hB
  have hBc : IsClosed B := (torusSeam h.left).isClosed_B
  -- a point off the solid torus
  let U : Opens M := ⟨Bᶜ, hBc.isOpen_compl⟩
  have hBo : η '' {u | ‖u.2‖ < 1} ⊆ B := image_mono fun u (hu : ‖u.2‖ < 1) => hu.le
  let j : C(U, Outside η) := ⟨fun x => ⟨x, fun hx => x.2 (hBo hx)⟩, by fun_prop⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp j.continuous continuous_subtype_val
    IsEmbedding.subtypeVal
  have hjr : range j = {y : Outside η | (y : M) ∉ B} :=
    Subset.antisymm (by rintro _ ⟨y, rfl⟩; exact y.2) fun y hy => ⟨⟨y, hy⟩, rfl⟩
  let x : U := ⟨η (1, 2), fun hx => by
    rw [hB, h.left.injective.mem_set_image] at hx
    norm_num at hx⟩
  have hxB : ∀ y : Outside η, (y : M) ∈ B → y ≠ j x := fun y hy e => x.2 (by rwa [e] at hy)
  -- the chain of the piece near the point
  have hsB : singularChainPush 3 (solid η) s ∈ singularChainsIn M B 3 :=
    singularChainPush_mem_singularChainsIn_of_forall 3 (solid η) (fun p =>
      mem_image_of_mem η (show ‖((p.1, (p.2 : ℂ)) : Circle × ℂ).2‖ ≤ 1 from
        mem_closedBall_zero_iff.1 p.2.2)) s
  have hda' : singularChainPush 2 (outsideIncl η) (singularChainBoundary _ 3 a) ∈
      singularChainsIn M B 2 := by
    have h1 : singularChainBoundary M 3 (singularChainPush 3 (solid η) s) ∈
      singularChainsIn M B 2 := singularChainBoundary_mem_singularChainsIn (n := 3) hsB
    have h2 : singularChainPush 2 (outsideIncl η) (singularChainBoundary _ 3 a) =
        -singularChainBoundary M 3 (singularChainPush 3 (solid η) s) := by
      rw [map_add] at hs
      exact (singularChainBoundary_singularChainPush 3 (outsideIncl η) a).symm.trans
        (eq_neg_of_add_eq_zero_left hs)
    exact h2 ▸ neg_mem h1
  have hda : singularChainBoundary _ 3 a ∈ singularChainsIn (Outside η) {j x}ᶜ 2 := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := outsideIncl η)
      Subtype.val_injective (singularChainsIn_mono ?_ 2
        (mem_singularChainsIn_inter (singularChainPush_mem_singularChainsIn_of_forall 2 _
          (fun y => mem_range_self y) _) hda'))
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, hxB y hy, rfl⟩
  obtain ⟨e, -, cU, hcU, cV, hcV, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    (U := {y : Outside η | (y : M) ∉ B}) (V := {j x}ᶜ) (c := a)
    (hBc.isOpen_compl.preimage continuous_subtype_val) isOpen_compl_singleton
    ((mem_singularChainsIn_iff a).2 fun σ _ t => by
      by_cases ht : SingularSimplex.toMap σ t = j x
      · exact Or.inl (ht ▸ x.2)
      · exact Or.inr ht) (Submodule.mem_sup_right hda)
  obtain ⟨c, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hj (hjr ▸ hcU)
  have hdc : singularChainBoundary U 3 c ∈ singularChainsIn U {x}ᶜ 2 := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := j) hj.injective
      (singularChainsIn_mono (S := range j ∩ {j x}ᶜ) ?_ 2 (mem_singularChainsIn_inter
        (singularChainPush_mem_singularChainsIn_of_forall 2 j (fun y => mem_range_self y) _) ?_))
    · rintro _ ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, fun e => hy (congrArg j e), rfl⟩
    · have h1 := congrArg (singularChainBoundary _ 3) he
      rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, eq_comm, sub_right_comm,
        sub_eq_zero] at h1
      have h2 := singularChainBoundary_singularChainPush 3 j c
      exact (h1.trans h2) ▸ sub_mem hda (singularChainBoundary_mem_singularChainsIn (n := 3) hcV)
  have hxi : (𝓡 3).IsInteriorPoint (x : M) := BoundarylessManifold.isInteriorPoint
  have hxU : (𝓡 3).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hxL : (𝓡 3).IsInteriorPoint (f (j x)) := BoundarylessManifold.isInteriorPoint
  have hv : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hFj : ⇑(f.comp j) = F ∘ Subtype.val := funext fun y => (hF (j y)).symm
  obtain ⟨hFd, hFp⟩ := hFo x x.2
  have hzx : Manifold.IsLocalCycleAt oL z (f (j x)) := hz.2.2 _ hxL
  obtain ⟨ψ, hψ, hψx, hψz⟩ := hzx.exists_cocycle_isVanishingOn_compl_singleton hd hxL
  have hgx : ∀ y, g y ∈ ({f (j x)}ᶜ : Set L) := fun y hy => by
    obtain ⟨u, hu, hux, -⟩ := (h.eq_iff (j x) y).1 (Eq.symm hy)
    exact x.2 ⟨u, hu.le, hux⟩
  have hfx : ∀ y ∈ ({j x}ᶜ : Set (Outside η)), f y ∈ ({f (j x)}ᶜ : Set L) := fun y hy e =>
    hy (h.isClosedEmbedding_left.injective e)
  have hrel : HomologousRel {f (j x)}ᶜ (singularChainPush 3 (f.comp j) c) z := by
    refine ⟨w + singularChainPush 4 f e, singularChainPush 3 g b + singularChainPush 3 f cV,
      add_mem (singularChainPush_mem_singularChainsIn_of_forall 3 g hgx b)
        (singularChainPush_mem_singularChainsIn 3 f hfx hcV), ?_⟩
    have h1 := singularChainBoundary_singularChainPush 4 f e
    rw [map_add, hw, h1, he, map_sub, map_sub, singularChainPush_comp]
    abel
  have hloc : Manifold.IsLocalCycleAt (oM.restrictOpens U) c x := by
    refine Manifold.IsLocalCycleAt.of_linearCombination_eq_one hd hd (f.comp j) hxU hxL ?_ ?_
      (fun y hy => hj.injective (h.isClosedEmbedding_left.injective hy)) hdc hψ hψx hzx hψz
      ((hrel.linearCombination_eq hψx hψ).trans hψz)
    · rw [hFj]
      exact hFd.comp x hv
    · rw [hFj]
      exact hFp.comp (oM.restrictOpens_preserves U x) hFd hv
  have hvx : ∀ y ∈ ({j x}ᶜ : Set (Outside η)), outsideIncl η y ∈ ({(x : M)}ᶜ : Set M) :=
    fun y hy e => hy (Subtype.ext e)
  have hBx : B ⊆ {(x : M)}ᶜ := fun y hy e => x.2 (by rwa [show y = x from e] at hy)
  have hM : Manifold.IsLocalCycleAt oM
      (singularChainPush 3 (outsideIncl η) a + singularChainPush 3 (solid η) s) x := by
    let v : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
    refine (hloc.push hd v hxU hxi hv (oM.restrictOpens_preserves U x)
      (fun y hy => Subtype.ext hy)).of_homologousRel
      ⟨singularChainPush 4 (outsideIncl η) e, singularChainPush 3 (outsideIncl η) cV +
        singularChainPush 3 (solid η) s, add_mem
          (singularChainPush_mem_singularChainsIn 3 (outsideIncl η) hvx hcV)
          (singularChainsIn_mono hBx 3 hsB), ?_⟩
    have h1 := singularChainBoundary_singularChainPush 4 (outsideIncl η) e
    have h2 : singularChainPush 3 v c =
        singularChainPush 3 (outsideIncl η) (singularChainPush 3 j c) := by
      rw [← singularChainPush_comp]
      rfl
    rw [h1, he, map_sub, map_sub, h2]
    abel
  refine ⟨hd, hs ▸ zero_mem _, fun y hy => hM.of_isPreconnected hd isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (hs ▸ zero_mem _) (mem_univ _) (mem_univ _)⟩

end FurtherTheory.RhoInvariant

end
