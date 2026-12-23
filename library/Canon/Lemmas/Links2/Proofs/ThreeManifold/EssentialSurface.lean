/-
Essential surfaces of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Manifold3.BoundsBall
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Bridge.Proofs.Manifold3.Sides.PushedOff
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Links2.Proofs.ThreeManifold.Pi1Incompressible
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TubularInjective
import Canon.Lemmas.Manifold3.BoundaryParallelDisc
import Canon.Lemmas.Manifold3.CompactOrientableModels
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface

/-!
# Essential surfaces of the proofs and the official ones

In a compact 3-manifold the surfaces with `Manifold3.IsEssentialSurface S` that are boundary
incompressible for paths are the non-empty proper surfaces which are injective on fundamental groups
and boundary incompressible for paths, whether `S` is two-sided or not. The notion of the proofs,
`Canon.IsEssentialSurface S`, excludes the components that are projective planes, that bound a ball,
or that are parallel into the boundary without being spheres. So, among the surfaces that are
boundary incompressible for paths, those of the proofs are the official ones without such
components, and a disc of the solid cylinder separates the two notions.

## Main statements

* `Published2.Links.ThreeManifold.boundsBall_iff`: sets that bound a ball.
* `Published2.Links.ThreeManifold.isEssentialSurface_iff_isPi1Injective`: the official essential
  surfaces in terms of fundamental groups.
* `Published2.Links.ThreeManifold.isEssentialSurface_iff`: the two notions compared.
* `Published2.Links.ThreeManifold.isEssentialSurface_disc_and_not`: an example that separates them.
-/

open Set Metric Topology Manifold3

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- In a topological 3-manifold the proofs and the library agree on the sets that bound a ball: the
interior of an embedded ball is open. -/
theorem boundsBall_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.BoundsBall S ↔ Manifold3.BoundsBall S := by
  refine ⟨fun ⟨f, hf, hS⟩ => ⟨f, hf, ?_, hS⟩, fun h => h.toOther⟩
  exact Brouwer.isOpen_image_ball_of_continuous_of_injective rfl
    (continuous_subtype_val : Continuous (Subtype.val : EuclideanHalfSpace 3 → _))
    Subtype.val_injective hM.toOther.exists_chart hf.continuous hf.injective

/-- **Essential surfaces and fundamental groups.** In a compact 3-manifold the essential surfaces,
two-sided or not, that are boundary incompressible for paths are the non-empty proper surfaces that
are injective on fundamental groups and boundary incompressible for paths. -/
theorem isEssentialSurface_iff_isPi1Injective [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    Manifold3.IsEssentialSurface S ∧ IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S ↔
      TopManifold.IsProperSubmanifold 3 2 S ∧ S.Nonempty ∧
      IsPi1Injective S ∧ IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  constructor
  · rintro ⟨⟨hS, hne, htwo, hone, -⟩, hb⟩
    have hS2 := TopManifold.IsProperSubmanifold.isTopologicalManifold hS hM
    refine ⟨hS, hne, ?_, hb⟩
    by_cases h : IsTwoSided S
    · exact (isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther
        ((isProperlyEmbeddedSurface_iff hM).2 hS) (h.toOther hM hS2)).1 (htwo h).1
    · obtain ⟨D, hSD, hDp, hl, -⟩ := hone h
      exact (isPi1Injective_iff_of_isTubularBoundary hSD).2
        ((isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther
          ((isProperlyEmbeddedSurface_iff hM).2 hDp) (hSD.isTwoSided_other hM.toOther hDp)).1 hl)
  · rintro ⟨hS, hne, hinj, hb⟩
    refine ⟨isEssentialSurface_of_isPi1Injective hM hS.2.1 hne (fun x hx => ?_) hinj hb, hb⟩
    obtain ⟨e, hxe, he⟩ := Canon.exists_halfSpaceChart_of_charts (hS.exists_middleLevelChart hx)
    exact ⟨e, he, hxe⟩

/-- A proper surface that is a disc meets the boundary of the 3-manifold in the rim of the disc. -/
theorem image_rim_eq_inter_boundary (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (e : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (fun v => (e.symm v : M)) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      S ∩ Canon.manifoldBoundary 3 M := by
  have := hM.t2Space
  have key : ∀ x : S, ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔
      (x : M) ∈ Canon.manifoldBoundary 3 M := fun x => by
    rw [← Canon.mem_manifoldBoundary_closedBall_iff, ← Canon.image_manifoldBoundary (n := 2) e,
      e.injective.mem_set_image, ← (hS.isTopologicalManifold hM).boundary_eq_other,
      hS.mem_boundary_subtype_iff, hM.boundary_eq_other]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(e.symm v).2, (key _).1 (by rw [e.apply_symm_apply]; exact hv)⟩
  · rintro ⟨hx, hb⟩
    exact ⟨e ⟨x, hx⟩, (key ⟨x, hx⟩).2 hb, by simp⟩

/-- A proper disc is parallel into the boundary exactly when it bounds a ball together with a disc
of the boundary. -/
theorem isBoundaryParallel_iff_exists_boundsBall (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (e : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Canon.IsBoundaryParallel S ↔ ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
      IsEmbedding g ∧ range g ⊆ Canon.manifoldBoundary 3 M ∧
      g '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = S ∩ Canon.manifoldBoundary 3 M ∧
      Canon.BoundsBall (S ∪ range g) := by
  have := hM.t2Space
  have hf : IsEmbedding fun v => (e.symm v : M) := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range (fun v => (e.symm v : M)) = S := by
    rw [show (fun v => (e.symm v : M)) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hrim := image_rim_eq_inter_boundary hM hS e
  constructor
  · intro h
    obtain ⟨g, hg, hgb, hgr, hB⟩ :=
      Canon.exists_boundsBall_of_isBoundaryParallel_range hf (by rwa [hr])
    exact ⟨g, hg, hgb, hgr.trans hrim, by rwa [hr] at hB⟩
  · rintro ⟨g, hg, hgb, hgr, hB⟩
    have h := Canon.isBoundaryParallel_range_of_boundsBall hf hg (hrim.trans hgr.symm)
      (fun x hx => hrim.symm ▸ ⟨hr ▸ hx.1, hgb hx.2⟩) hgb (by rwa [hr])
    rwa [hr] at h

/-- A sphere is no disc. -/
theorem isEmpty_sphere_homeomorph_disc :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨fun e => ?_⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have h := Canon.image_manifoldBoundary (n := 2) e
  rw [Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace,
    image_empty] at h
  have h1 : (⟨EuclideanSpace.single 0 1, by simp⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
      Canon.manifoldBoundary 2 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Canon.mem_manifoldBoundary_closedBall_iff.2 (by simp)
  rw [← h] at h1
  exact h1

/-- **Essential surfaces of the proofs and of the library.** In a compact 3-manifold a surface is
essential in the sense of the proofs, and boundary incompressible for all paths and not only for
embedded arcs, exactly when it is essential in the official sense, boundary incompressible for all
paths, and none of its components is a projective plane, bounds a ball, or is parallel into the
boundary without being a sphere. -/
theorem isEssentialSurface_iff [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsEssentialSurface S ∧ IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S ↔
      (Manifold3.IsEssentialSurface S ∧
        IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S) ∧ ∀ x ∈ S,
        ¬ Surface.IsProjectivePlane (connectedComponentIn S x) ∧
        ¬ Manifold3.BoundsBall (connectedComponentIn S x) ∧
        (Manifold3.IsBoundaryParallel (connectedComponentIn S x) →
          Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hpar (hS : TopManifold.IsProperSubmanifold 3 2 S) (x : M) :
      Canon.IsBoundaryParallel (connectedComponentIn S x) ↔
        Manifold3.IsBoundaryParallel (connectedComponentIn S x) :=
    isBoundaryParallel_iff hM (hS.connectedComponentIn x)
      (hS.connectedComponentIn x).2.1.isCompact
  constructor
  · rintro ⟨h, hb⟩
    have hS := (isProperlyEmbeddedSurface_iff hM).1 h.properlyEmbedded
    refine ⟨(isEssentialSurface_iff_isPi1Injective hM).2 ⟨hS, h.nonempty, h.isPi1Injective, hb⟩,
      fun x hx => ⟨fun hp => (h.not_projectivePlane x hx).false (isProjectivePlane_iff.1 hp).some,
        fun hB => h.sphere_not_boundsBall x hx hB.nonempty_homeomorph_sphere hB.toOther,
        fun hp => by_contra fun hs => ?_⟩⟩
    rw [← hpar hS] at hp
    by_cases hd : Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    · obtain ⟨g, hg, hgb, hgr, hB⟩ := (isBoundaryParallel_iff_exists_boundsBall hM
        (hS.connectedComponentIn x) hd.some).1 hp
      exact h.disc_not_boundsBall x hx hd g hg hgb hgr hB
    · exact h.not_boundaryParallel x hx (not_nonempty_iff.1 hs) (not_nonempty_iff.1 hd) hp
  · rintro ⟨h, hex⟩
    obtain ⟨hS, hne, hinj, hb⟩ := (isEssentialSurface_iff_isPi1Injective hM).1 h
    refine ⟨⟨(isProperlyEmbeddedSurface_iff hM).2 hS, hne, hinj,
      (isBoundaryIncompressible_iff hM).2
        ⟨hS, hb.isBoundaryIncompressible_of_isProperSubmanifold hS rfl⟩,
      fun x hx => not_nonempty_iff.1 fun he => (hex x hx).1 (isProjectivePlane_iff.2 he),
      fun x hx _ hB => (hex x hx).2.1 ((boundsBall_iff hM).1 hB),
      fun x hx ⟨e⟩ g hg hgb hgr hB => ?_,
      fun x hx hs _ hp => hs.false ((hex x hx).2.2 ((hpar hS x).1 hp)).some⟩, hb⟩
    obtain ⟨e'⟩ := (hex x hx).2.2 ((hpar hS x).1 ((isBoundaryParallel_iff_exists_boundsBall hM
      (hS.connectedComponentIn x) e).2 ⟨g, hg, hgb, hgr, hB⟩))
    exact isEmpty_sphere_homeomorph_disc.false (e'.symm.trans e)

/-- **The two notions differ.** The middle disc of the solid cylinder is an essential surface of the
library, which does not exclude discs, and it is not one of the proofs, as it is parallel into the
boundary. -/
theorem isEssentialSurface_disc_and_not :
    Manifold3.IsEssentialSurface BoundaryParallelDisc.disc ∧
      ¬ Canon.IsEssentialSurface BoundaryParallelDisc.disc := by
  have hM := CompactOrientableModels.cylinder.2.1
  have := BoundaryParallelDisc.contractibleSpace
  have hS := BoundaryParallelDisc.isProperSubmanifold
  have hb : IsBoundaryIncompressibleRel
      (TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × unitInterval)) BoundaryParallelDisc.disc :=
    BoundaryParallelDisc.boundary_eq ▸ BoundaryParallelDisc.isBoundaryIncompressibleRel
  refine ⟨((isEssentialSurface_iff_isPi1Injective (S := BoundaryParallelDisc.disc) hM).2 ⟨hS,
    BoundaryParallelDisc.isConnected.nonempty, fun x => ?_, hb⟩).1, fun h => ?_⟩
  · exact Function.injective_of_subsingleton _
  · obtain ⟨x, hx⟩ := BoundaryParallelDisc.isConnected.nonempty
    have hC : connectedComponentIn BoundaryParallelDisc.disc x = BoundaryParallelDisc.disc :=
      BoundaryParallelDisc.isConnected.isPreconnected.connectedComponentIn hx
    obtain ⟨e⟩ := (((isEssentialSurface_iff hM).1 ⟨h, hb⟩).2 x hx).2.2
      (hC.symm ▸ BoundaryParallelDisc.isBoundaryParallel)
    obtain ⟨d⟩ := BoundaryParallelDisc.nonempty_homeomorph_closedBall
    obtain ⟨c⟩ := nonempty_disc_homeomorph
    exact isEmpty_sphere_homeomorph_disc.false
      ((e.symm.trans (Homeomorph.setCongr hC)).trans (d.trans c))

end Published2.Links.ThreeManifold
