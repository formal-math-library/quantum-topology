/-
The homology of the cut standard surface.
-/
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Homology of the cut standard surface

The standard surface of genus `g` cut by the half-space `x ≤ level g` has genus `g` and one
boundary circle: its fundamental group is free of rank `2g`, so its first homology is free of
rank `2g`, and as its boundary is not empty its second homology vanishes.

## Main results

* `Surface.StandardCut.pathConnectedSpace_carrier`, `nonempty_homologyOne_carrier_linearEquiv`,
  `subsingleton_homologyTwo_carrier`.
-/

open Set CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface.StandardCut

/-- The cut surface is path connected. -/
theorem pathConnectedSpace_carrier (g : ℕ) : PathConnectedSpace ↥(carrier g) :=
  (isOfType_carrier g).pathConnectedSpace

/-- The section at the level of the cut consists of boundary points. -/
theorem circleMap_mem_boundary (g : ℕ) (z : Circle) :
    circleMap g z ∈ TopManifold.boundary 2 ↥(carrier g) := by
  rw [(isOfType_carrier g).topManifold_boundary_eq_setOf_not_isPlanarAt]
  exact (not_isPlanarAt_carrier_iff _).2 rfl

/-- **The first homology of the cut surface is free of rank `2g`.** -/
theorem nonempty_homologyOne_carrier_linearEquiv (g : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(carrier g)) ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) := by
  have hA := isOfType_carrier g
  have := hA.pathConnectedSpace
  obtain ⟨γ, hγi, hγr, -⟩ := hA.exists_boundaryCircle (circleMap_mem_boundary g 1)
  obtain ⟨e, -⟩ := hA.exists_mulEquiv_circleClass γ hγi fun z => by
    have hz : γ z ∈ range γ := mem_range_self z
    rw [hγr, hA.topManifold_boundary_eq_setOf_not_isPlanarAt] at hz
    exact hz
  let a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(carrier g)) ≃+ (Fin g ⊕ Fin g → ℤ) :=
    (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (γ 1)).symm.trans
      ((MulEquiv.toAdditive e.abelianizationCongr).trans
        ((FreeAbelianGroup.equivFinsupp (Fin g ⊕ Fin g)).trans Finsupp.addEquivFunOnFinite))
  exact ⟨a.toIntLinearEquiv.trans
    (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv.trans (finCongr (two_mul g).symm)).symm)⟩

/-- **The cut surface has no second homology.** -/
theorem subsingleton_homologyTwo_carrier (g : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥(carrier g))) := by
  have hA := isOfType_carrier g
  have := hA.compactSpace
  have := hA.pathConnectedSpace
  obtain ⟨Φ, hΦ, h0⟩ := circleMap_mem_boundary g 1
  exact (subsingleton_homology_univ_iff 2).1 (subsingleton_homology_univ_of_boundary_point ℤ
    (TopManifold.exists_halfSpace_embedding hA.isTopologicalManifold)
    ⟨Φ.source, fun z => Φ z, ⟨_, hΦ⟩, Φ.open_source, Φ.isOpenEmbedding_restrict, h0⟩)

end Surface.StandardCut

end
