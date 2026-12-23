/-
Two hyperbolic structures with totally geodesic boundary on one manifold.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.GeodesicBoundary.Atlas
import Canon.Lemmas.GeodesicBoundary.CoverExists
import Canon.Lemmas.GeodesicBoundary.MirrorGroup
import Canon.Lemmas.GeodesicBoundary.TopologicalBoundary
import Canon.Lemmas.GeodesicBoundary.UniversalCovering

/-!
# Comparison of two structures with totally geodesic boundary

Let `S` and `T` be hyperbolic structures with totally geodesic boundary on a manifold `M`.  Their
regions are universal covers of `M`, so there is a homeomorphism between them over `M`.  It carries
the group of `S` to that of `T` and the boundary planes of `S` to those of `T`, because the frontier
points are the points over the boundary of `M`.

## Main results

* `Hyperbolic.GeodesicBoundaryStructure.exists_homeomorph`: the homeomorphism of the regions.
* `Hyperbolic.GeodesicBoundaryStructure.nonempty_marking`: the groups and planes correspond.
-/

open Set Topology ComparisonTheorems.GeodesicBoundary Checks.GeodesicBoundaryPlanes

namespace Hyperbolic.GeodesicBoundaryStructure

variable {M : Type*} [TopologicalSpace M] (S T : GeodesicBoundaryStructure M)

/-- The projection of the region onto the manifold is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj S) :=
  let := S.domainAction
  (isQuotientCoveringMap_proj S).isCoveringMap

include S in
/-- The manifold is locally path-connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace M := by
  obtain ⟨A, hA, -⟩ := exists_atlas S
  refine locallyPathConnectedSpace_of_isSideChart (A := A.atlas) (fun φ hφ => ?_)
    A.exists_mem_source
  obtain ⟨U, hU, g, h⟩ := hA φ hφ
  exact ⟨A.isOpen_source φ hφ, U, g, hU, h⟩

/-- The frontier points are the points over the boundary of the manifold. -/
theorem mem_frontier_iff (p : S.domain) :
    (p : UpperHalfSpace) ∈ frontier S.domain ↔ proj S p ∈ TopManifold.boundary 3 M := by
  obtain ⟨A, hA, -, hdev⟩ := exists_atlas S
  obtain ⟨φ, hφ, hp⟩ := A.exists_mem_source (proj S p)
  obtain ⟨U, hU, g, h⟩ := hA φ hφ
  rw [mem_frontier_iff_of_isDevelopingMap S hdev hφ hU h hp,
    mem_boundary_iff (A.isOpen_source φ hφ) hU h hp]

/-- **The regions of two structures on one manifold are homeomorphic over it.** -/
theorem exists_homeomorph : ∃ f : S.domain ≃ₜ T.domain, ∀ p, proj T (f p) = proj S p := by
  have := contractibleSpace_of_convex (S.interior_nonempty.mono interior_subset) S.convex
  have := contractibleSpace_of_convex (T.interior_nonempty.mono interior_subset) T.convex
  have := S.locallyPathConnectedSpace
  have := S.isCoveringMap_proj.locallyPathConnectedSpace
  have := T.isCoveringMap_proj.locallyPathConnectedSpace
  obtain ⟨p, hp⟩ := S.interior_nonempty
  obtain ⟨q, hq⟩ := surjective_proj T (proj S ⟨p, interior_subset hp⟩)
  obtain ⟨f, hf, -⟩ := S.isCoveringMap_proj.exists_homeomorph_of_simplyConnected
    T.isCoveringMap_proj _ q hq.symm
  exact ⟨f, congrFun hf⟩

variable {S T}

/-- An element of the group is determined by the image of a point. -/
theorem eq_of_apply_eq {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) (hh : h ∈ S.Γ)
    {p : UpperHalfSpace} (e : g p = h p) : g = h := by
  refine (inv_mul_eq_one.1 (S.free _ (mul_mem (inv_mem hh) hg) p ?_)).symm
  rw [IsometryEquiv.mul_apply, e, IsometryEquiv.inv_apply_self]

/-- A boundary plane contains a point of the region. -/
theorem exists_mem_of_mem_planes {P : Set UpperHalfSpace} (hP : P ∈ planes S) :
    ∃ p : S.domain, (p : UpperHalfSpace) ∈ P := by
  obtain ⟨g, hg⟩ := hP.2
  have hp : g (UpperHalfSpace.mk 0 1 one_pos) ∈ P := hg ▸ mem_image_of_mem g rfl
  exact ⟨⟨_, S.isClosed.frontier_subset (hP.1 hp)⟩, hp⟩

section Lift

variable {f : S.domain ≃ₜ T.domain} (hf : ∀ p, proj T (f p) = proj S p)
include hf

/-- A homeomorphism over the manifold carries the group to the group. -/
theorem exists_apply_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) : ∃ h ∈ T.Γ,
    ∀ p : S.domain, (f ⟨g p, S.apply_mem_domain hg p.2⟩ : UpperHalfSpace) = h (f p) := by
  have := contractibleSpace_of_convex (S.interior_nonempty.mono interior_subset) S.convex
  have hp : ∀ p : S.domain, proj S ⟨g p, S.apply_mem_domain hg p.2⟩ = proj S p := fun p =>
    ((proj_eq_proj_iff S).2 ⟨g, hg, rfl⟩).symm
  obtain ⟨p₀, hp₀⟩ := S.interior_nonempty
  obtain ⟨h, hh, e⟩ := (proj_eq_proj_iff T).1 (((hf ⟨p₀, interior_subset hp₀⟩).trans
    (hp _).symm).trans (hf _).symm)
  refine ⟨h, hh, fun p => congrArg Subtype.val (congrFun (T.isCoveringMap_proj.eq_of_comp_eq
    (g₁ := fun p : S.domain => f ⟨g p, S.apply_mem_domain hg p.2⟩)
    (g₂ := fun p => ⟨h (f p), T.apply_mem_domain hh (f p).2⟩) ?_ ?_ ?_ _ (Subtype.ext e.symm)) p)⟩
  · exact f.continuous.comp ((g.continuous.comp continuous_subtype_val).subtype_mk _)
  · exact (h.continuous.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _
  · funext p
    exact ((hf _).trans (hp p)).trans ((hf p).symm.trans ((proj_eq_proj_iff T).2 ⟨h, hh, rfl⟩))

/-- A homeomorphism over the manifold maps a boundary plane into a boundary plane. -/
theorem exists_mem_planes {P : Set UpperHalfSpace} (hP : P ∈ planes S) : ∃ Q ∈ planes T,
    ∀ p : S.domain, (p : UpperHalfSpace) ∈ P → (f p : UpperHalfSpace) ∈ Q := by
  have hfr : ∀ p : S.domain, (p : UpperHalfSpace) ∈ P →
      (f p : UpperHalfSpace) ∈ frontier T.domain := fun p hp =>
    (T.mem_frontier_iff _).2 (hf p ▸ (S.mem_frontier_iff p).1 (hP.1 hp))
  have hPD : P ⊆ S.domain := hP.1.trans S.isClosed.frontier_subset
  obtain ⟨g, hg⟩ := hP.2
  obtain ⟨x, hx⟩ := exists_mem_of_mem_planes hP
  obtain ⟨Q, hQ, hxQ, -⟩ := exists_mem_planes_mem_nhdsWithin T (hfr x hx)
  have hconn : IsPreconnected
      ((fun p : S.domain => (f p : UpperHalfSpace)) '' (Subtype.val ⁻¹' P)) := by
    refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp f.continuous).continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hPD, hg]
    exact isPreconnected_verticalPlane.image g g.continuous.continuousOn
  refine ⟨Q, hQ, fun p hp => ?_⟩
  rw [← connectedComponentIn_frontier T hQ hxQ]
  exact hconn.subset_connectedComponentIn ⟨x, hx, rfl⟩ (image_subset_iff.2 hfr) ⟨p, hp, rfl⟩

/-- The inverse of a homeomorphism over the manifold is one. -/
theorem proj_symm_apply (q : T.domain) : proj S (f.symm q) = proj T q := by
  rw [← hf, f.apply_symm_apply]

/-- **A homeomorphism over the manifold carries the boundary planes to the boundary planes.** -/
theorem exists_planes_equiv : ∃ σ : planes S ≃ planes T, ∀ P (p : S.domain),
    (f p : UpperHalfSpace) ∈ (σ P).1 ↔ (p : UpperHalfSpace) ∈ P.1 := by
  have key : ∀ P : planes S, ∃ Q : planes T, ∀ p : S.domain,
      (f p : UpperHalfSpace) ∈ Q.1 ↔ (p : UpperHalfSpace) ∈ P.1 := fun P => by
    obtain ⟨Q, hQ, h⟩ := exists_mem_planes hf P.2
    obtain ⟨P', hP', h'⟩ := exists_mem_planes (proj_symm_apply hf) hQ
    obtain ⟨p, hp⟩ := exists_mem_of_mem_planes P.2
    have h1 : ∀ p : S.domain, (f p : UpperHalfSpace) ∈ Q → (p : UpperHalfSpace) ∈ P' :=
      fun p hp => by simpa using h' (f p) hp
    have e := (pairwiseDisjoint_planes S).elim_set hP' P.2 _ (h1 p (h p hp)) hp
    exact ⟨⟨Q, hQ⟩, fun p => ⟨fun hp => e ▸ h1 p hp, h p⟩⟩
  choose σ hσ using key
  refine ⟨Equiv.ofBijective σ ⟨fun P P' e => ?_, fun Q => ?_⟩, hσ⟩
  · obtain ⟨p, hp⟩ := exists_mem_of_mem_planes P.2
    exact Subtype.ext ((pairwiseDisjoint_planes S).elim_set P.2 P'.2 _ hp
      ((hσ P' p).1 (e ▸ (hσ P p).2 hp)))
  · obtain ⟨q, hq⟩ := exists_mem_of_mem_planes Q.2
    obtain ⟨P, hP, h⟩ := exists_mem_planes (proj_symm_apply hf) Q.2
    refine ⟨⟨P, hP⟩, Subtype.ext ((pairwiseDisjoint_planes T).elim_set (σ _).2 Q.2 _ ?_ hq)⟩
    simpa using (hσ ⟨P, hP⟩ (f.symm q)).2 (h q hq)

/-- **The groups and the boundary planes of two structures on one manifold correspond.** -/
theorem nonempty_marking : letI := planesAction S; Nonempty (Marking T S.Γ (planes S)) := by
  let := planesAction S
  obtain ⟨σ, hσ⟩ := exists_planes_equiv hf
  choose φ hφ hφf using fun g : S.Γ => exists_apply_eq hf g.2
  obtain ⟨p₀, hp₀⟩ := S.interior_nonempty
  let p : S.domain := ⟨p₀, interior_subset hp₀⟩
  refine ⟨⟨.mk' φ fun g h => eq_of_apply_eq (hφ _) (mul_mem (hφ g) (hφ h)) (p := f p) ?_,
    fun g h e => Subtype.ext (eq_of_apply_eq g.2 h.2 (p := p) ?_),
    le_antisymm ?_ fun h hh => ?_, σ, fun g P => ?_⟩⟩
  · rw [IsometryEquiv.mul_apply, ← hφf h, ← hφf g, ← hφf]
    rfl
  · replace e : φ g = φ h := e
    have := (hφf g p).trans (e ▸ (hφf h p).symm)
    exact congrArg Subtype.val (f.injective (Subtype.ext this))
  · rintro _ ⟨g, rfl⟩
    exact hφ g
  · obtain ⟨g, hg, e⟩ := exists_apply_eq (proj_symm_apply hf) hh
    refine ⟨⟨g, hg⟩, eq_of_apply_eq (hφ _) hh (p := f p) ((hφf _ p).symm.trans ?_)⟩
    have h1 := e (f p)
    rw [f.symm_apply_apply] at h1
    have h2 : f.symm _ = ⟨g p, S.apply_mem_domain hg p.2⟩ := Subtype.ext h1
    exact congrArg Subtype.val (f.toEquiv.symm_apply_eq.1 h2).symm
  · obtain ⟨p, hp⟩ := exists_mem_of_mem_planes P.2
    refine (pairwiseDisjoint_planes T).elim_set (σ _).2 (image_mem_planes T (hφ g) (σ P).2) _
      ((hσ _ ⟨g.1 p, S.apply_mem_domain g.2 p.2⟩).2 (mem_image_of_mem g.1 hp)) ?_
    rw [hφf]
    exact mem_image_of_mem _ ((hσ P p).2 hp)

end Lift

end Hyperbolic.GeodesicBoundaryStructure
