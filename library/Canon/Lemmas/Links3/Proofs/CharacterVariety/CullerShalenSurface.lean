/-
The surfaces of Culler and Shalen in the two parts of the library.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.CompressibleSurface
import Canon.Lemmas.Links3.Proofs.ThreeManifold.Small
import Canon.Lemmas.Manifold3.ColourCover.Proofs.BoundaryInjective
import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Published3.Manifold3.CullerShalenSurface

/-!
# The surfaces of Culler and Shalen

`Canon.CharacterVariety.IsCullerShalenSurface S` speaks of a smooth surface in a smooth 3-manifold
and asks that no smooth disc compress it.  `Published3.IsCullerShalenSurface S` speaks of a
topological surface and asks that the fundamental groups of its components inject.  For a smooth
two-sided surface in a compact 3-manifold the two agree, by the loop theorem.

## Main results

* `Published3.Links.CullerShalenSurface.isCompressibleSurface_iff`: compressing discs and
  fundamental groups.
* `Published3.Links.CullerShalenSurface.isCullerShalenSurface_iff`
-/

open Set Metric Topology Canon
open scoped Manifold ContDiff

namespace Published3.Links.CullerShalenSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- **Compressing discs and fundamental groups.**  A smooth two-sided surface in a compact
3-manifold can be compressed exactly when it is not injective on fundamental groups. -/
theorem isCompressibleSurface_iff (hS : IsSmoothTwoSidedSurface S) :
    IsCompressibleSurface S ↔ ¬ Canon.IsPi1Injective S := by
  refine ⟨fun h hinj => ?_, CompressibleSurface.isCompressibleSurface_of_not_isPi1Injective hS⟩
  have hno := hinj.not_isCompressingDisc hS.isProperlyEmbeddedSurface.isSurface
  obtain ⟨e, hsrc, -, -, -, heS, hb⟩ | ⟨f, hf, -, hfS, hb⟩ := h
  · have hmem : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((p : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ e.source := fun p => hsrc ▸
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).trans_lt one_lt_two), by norm_num⟩
    refine hno (fun p => e (p, 0)) ⟨?_, Set.ext fun p => heS _ (hmem p), ?_⟩
    · refine (Continuous.isClosedEmbedding (e.continuousOn.comp_continuous (by fun_prop) hmem)
        fun p q h => Subtype.ext ?_).isEmbedding
      exact congrArg Prod.fst (e.injOn (hmem p) (hmem q) h)
    · convert hb using 2
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p, 0), ⟨mem_sphere_zero_iff_norm.2 hp, rfl⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, rfl : t = 0⟩, rfl⟩
        exact ⟨⟨x, sphere_subset_closedBall hx⟩, mem_sphere_zero_iff_norm.1 hx, rfl⟩
  · exact hno f ⟨hf, hfS, hb⟩

/-- **The surfaces of Culler and Shalen.**  A subset of a compact smooth 3-manifold is such a
surface in the sense of the proofs exactly when it is a smooth two-sided surface and officially one.
-/
theorem isCullerShalenSurface_iff : CharacterVariety.IsCullerShalenSurface S ↔
    IsSmoothTwoSidedSurface S ∧ Published3.IsCullerShalenSurface S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : TopManifold.IsTopologicalManifold 3 M := .of_chartedSpace
  have hpar : ∀ h : IsSmoothTwoSidedSurface S, ∀ x,
      Canon.IsBoundaryParallel (connectedComponentIn S x) ↔
        Manifold3.IsBoundaryParallel (connectedComponentIn S x) := fun h x =>
    isBoundaryParallel_iff hM (h.component x).isProperlyEmbeddedSurface
      (h.isClosed_component x).1.isCompact
  constructor
  · intro h
    have hinj : Canon.IsPi1Injective S :=
      not_not.1 (mt (isCompressibleSurface_iff h.smooth).2 h.incompressible)
    refine ⟨h.smooth, h.nonempty, h.isCompact,
      h.smooth.isProperlyEmbeddedSurface.isProperSubmanifold, h.smooth.isTwoSided.toManifold3,
      fun s hs => ⟨hinj.connectedComponentIn s, fun hb =>
        h.sphere_not_boundsBall s hs hb.nonempty_homeomorph_sphere hb.toOther, fun hb =>
        h.not_boundaryParallel s hs ((hpar h.smooth s).2 hb)⟩⟩
  · rintro ⟨hS, hne, hK, -, -, hC⟩
    exact ⟨hS, hK, hne, fun h => (isCompressibleSurface_iff hS).1 h
      (NormalSurfaces.TorusUniqueness.isPi1Injective_of_components fun x hx => (hC x hx).1),
      fun x hx _ hb => (hC x hx).2.1 ((boundsBall_iff_boundsBall hM).1 hb),
      fun x hx hb => (hC x hx).2.2 ((hpar hS x).1 hb)⟩

end Published3.Links.CullerShalenSurface
