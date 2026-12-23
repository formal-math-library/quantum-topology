/-
First lemmas: closures are connected.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Surface.TypeCompact
import Canon.Sutured.KnotClosure
import Mathlib.Order.CompletePartialOrder

/-!
# Closures are connected: first lemmas

## Main results

* `InstantonKnot.connectedSpace_of_isBalanced`: closures of balanced sutured manifolds.
-/

open scoped Manifold ContDiff
open Set Sutured

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- A closure is connected if each component of the sutured manifold meets an annulus. -/
theorem connectedSpace_of_nonempty_inter (C : γ.Closure oY)
    (h : ∀ x : M, (connectedComponent x ∩ γ.annuli).Nonempty) : ConnectedSpace Y := by
  have : ConnectedSpace C.T := C.isOfType.connectedSpace
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 ⟨⟨0, by norm_num⟩, isPreconnected_Icc⟩
  have hT : IsConnected (range C.inclT) := isConnected_range C.inclT.continuous
  obtain ⟨b, hb⟩ := hT.nonempty
  refine connectedSpace_iff_univ.2 ⟨⟨b, mem_univ b⟩, isPreconnected_of_forall b fun y _ => ?_⟩
  rcases C.cover.ge (mem_univ y) with ⟨x, rfl⟩ | hy
  · obtain ⟨_, hx, hA⟩ := h x
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hA
    refine ⟨C.inclM '' connectedComponent x ∪ range C.inclT, subset_univ _, .inr hb,
      .inl (mem_image_of_mem _ mem_connectedComponent), IsPreconnected.union
        (C.inclM (γ.collar i (z, t))) (mem_image_of_mem _ hx) ⟨(⟨t, ht⟩, C.edge i z), C.glue i z _⟩
        (isPreconnected_connectedComponent.image _ C.inclM.continuous.continuousOn)
        hT.isPreconnected⟩
  · exact ⟨range C.inclT, subset_univ _, hb, hy, hT.isPreconnected⟩

/-- **Closures of balanced sutured manifolds are connected.** -/
theorem connectedSpace_of_isBalanced (C : γ.Closure oY) (hγ : γ.IsBalanced) : ConnectedSpace Y := by
  refine connectedSpace_of_nonempty_inter C fun x => ?_
  obtain ⟨b, hb, hb'⟩ := hγ.1 x
  obtain ⟨a, ha, ha'⟩ := hγ.2.2 b hb'
  refine ⟨a, ?_, ha'⟩
  rw [connectedComponent_eq hb]
  exact isPreconnected_connectedComponentIn.subset_connectedComponent
    (mem_connectedComponentIn hb') ha

end FurtherProofs.InstantonKnot

end
