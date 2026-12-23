/-
Rigidity of compact hyperbolic 3-manifolds with totally geodesic boundary.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.GeodesicBoundary.Lift
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.ExtendConjugacy
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.Reflection.Determination

/-!
# Rigidity with totally geodesic boundary

Two hyperbolic structures with totally geodesic boundary on a compact manifold differ by an
isometry.  For each of them the reflections in the boundary planes and the covering transformations
generate a group that contains a torsion-free lattice, and these two groups are isomorphic, so that
Mostow's rigidity theorem applies.  In particular the volume is an invariant of the manifold.

## Main results

* `Hyperbolic.GeodesicBoundaryStructure.exists_isometry`: rigidity.
* `Hyperbolic.GeodesicBoundaryStructure.geodesicBoundaryVolume_eq`: the volume of the manifold is
  that of every structure.
-/

open Set CoxeterExtension ComparisonTheorems.GeodesicBoundary Checks.GeodesicBoundaryPlanes
open Checks.ChernSimonsMetric MeasureTheory

namespace Hyperbolic.GeodesicBoundaryStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : GeodesicBoundaryStructure M}
  {T : GeodesicBoundaryStructure N}

namespace Marking

variable {G F : Type*} [Group G] [MulAction G F] (m : Marking S G F) (m' : Marking T G F)

/-- Two compact structures with the same group and planes have conjugate mirror groups. -/
theorem exists_rep_apply_eq [CompactSpace M] [CompactSpace N] :
    ∃ Φ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ z p, Φ (m.rep z p) = m'.rep z (Φ p) := by
  have h := m.isTorsionFreeLattice
  have h' := m'.isTorsionFreeLattice
  rw [Subgroup.map_map] at h h'
  obtain ⟨Φ, hΦ⟩ := LowDimensionalTopology.exists_isometry_conj le_rfl (ρ := conjUpperHalfSpace.comp m.rep)
    (ρ' := conjUpperHalfSpace.comp m'.rep) (conjUpperHalfSpace_injective.comp m.rep_injective)
    (conjUpperHalfSpace_injective.comp m'.rep_injective) _ _ h h' (.refl _) (Subgroup.map_id _)
  set ι := upperHalfSpaceIsometryEquiv
  refine ⟨ι.trans (Φ.trans ι.symm), fun z p => ?_⟩
  have h1 := hΦ z (ι p)
  rw [MonoidHom.comp_apply, conjUpperHalfSpace_apply] at h1
  show ι.symm (Φ (ι (m.rep z p))) = m'.rep z (ι.symm (Φ (ι p)))
  rw [h1, ι.symm_apply_eq, ← conjUpperHalfSpace_apply, ι.apply_symm_apply]
  rfl

/-- **Two compact structures with the same group and planes are isometric.** -/
theorem exists_isometry [CompactSpace M] [CompactSpace N] : ∃ Φ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
    (∀ g p, Φ (m.hom g p) = m'.hom g (Φ p)) ∧
    ∀ x p, (wall T (m'.plane x)).value (Φ p) = (wall S (m.plane x)).value p := by
  obtain ⟨Φ, hΦ⟩ := m.exists_rep_apply_eq m'
  have hval : ∀ x, (∀ p, (wall T (m'.plane x)).value (Φ p) = (wall S (m.plane x)).value p) ∨
      ∀ p, (wall T (m'.plane x)).value (Φ p) = -(wall S (m.plane x)).value p := fun x => by
    obtain ⟨w, hw⟩ := Wall.exists_value_apply_eq Φ (wall S (m.plane x))
    have h : w.refl = (wall T (m'.plane x)).refl := by
      rw [← Wall.conj_refl hw, mul_inv_eq_iff_eq_mul, ← m.rep_gen, ← m'.rep_gen]
      exact IsometryEquiv.ext (hΦ _)
    obtain h | h := Wall.eq_or_eq_neg_of_refl_eq h
    · exact .inl fun p => by rw [h, hw]
    · exact .inr fun p => by rw [h, Wall.value_neg, hw]
  have hom : ∀ g p, Φ (m.hom g p) = m'.hom g (Φ p) := fun g p => by
    rw [← m.rep_incl, hΦ, m'.rep_incl]
  by_cases h : ∃ x, ∀ p, (wall T (m'.plane x)).value (Φ p) = -(wall S (m.plane x)).value p
  · obtain ⟨x, hx⟩ := h
    -- there is only one plane
    have hsub : ∀ y, y = x := fun y => by
      obtain ⟨p, hp⟩ := exists_mem_of_mem_planes (m.plane y).2
      have h0 := value_wall_eq_zero_iff.2 hp
      have h1 : (wall T (m'.plane y)).value (Φ p) = 0 := by
        obtain h | h := hval y <;> simp [h, h0]
      have h2 := value_wall_nonneg (m'.plane x)
        (T.isClosed.frontier_subset ((m'.plane y).2.1 (value_wall_eq_zero_iff.1 h1)))
      have h3 := value_wall_nonneg (m.plane x) p.2
      rw [hx] at h2
      exact m.plane.injective (Subtype.ext ((pairwiseDisjoint_planes S).elim_set (m.plane y).2
        (m.plane x).2 _ hp (value_wall_eq_zero_iff.1 (by linarith))))
    refine ⟨(wall T (m'.plane x)).refl * Φ, fun g p => ?_, fun y p => ?_⟩
    · have hc := mul_inv_eq_iff_eq_mul.1 (Wall.conj_refl (m'.value_smul g x))
      rw [hsub (g • x)] at hc
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hom]
      exact (DFunLike.congr_fun hc (Φ p)).symm
    · rw [hsub y, IsometryEquiv.mul_apply, Wall.value_refl_self, hx, neg_neg]
  · exact ⟨Φ, hom, fun x => (hval x).resolve_right fun h' => h ⟨x, h'⟩⟩

end Marking

/-- **Rigidity with totally geodesic boundary.** Two hyperbolic structures with totally geodesic
boundary on a compact manifold differ by an isometry of hyperbolic space. -/
theorem exists_isometry [CompactSpace M] (S T : GeodesicBoundaryStructure M) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, T.domain = g '' S.domain ∧
      ∀ k, k ∈ T.Γ ↔ g⁻¹ * k * g ∈ S.Γ := by
  obtain ⟨f, hf⟩ := exists_homeomorph S T
  let := planesAction S
  obtain ⟨m⟩ := nonempty_marking (S := S) (T := S) (f := .refl _) fun _ => rfl
  obtain ⟨m'⟩ := nonempty_marking hf
  obtain ⟨Φ, hom, hval⟩ := m.exists_isometry m'
  have hmem : ∀ p, Φ p ∈ T.domain ↔ p ∈ S.domain := fun p => by
    rw [← closedChamber_walls, ← closedChamber_walls]
    refine m'.plane.surjective.forall.trans (Iff.trans ?_ m.plane.surjective.forall.symm)
    exact forall_congr' fun x => by rw [walls, hval]; rfl
  have hconj : ∀ g, Φ⁻¹ * m'.hom g * Φ = m.hom g := fun g => by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact IsometryEquiv.ext fun p => (hom g p).symm
  refine ⟨Φ, Subset.antisymm (fun q hq => ?_) (image_subset_iff.2 fun p => (hmem p).2), fun k => ?_⟩
  · exact ⟨Φ.symm q, (hmem _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply q⟩
  · rw [← m.range_eq, ← m'.range_eq]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (hconj g).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, by simpa [← hconj, mul_assoc] using hg⟩

/-- **The volume is an invariant.** All hyperbolic structures with totally geodesic boundary on a
compact manifold have one volume. -/
theorem volume_eq [CompactSpace M] (S T : GeodesicBoundaryStructure M) : S.volume = T.volume := by
  suffices h : ∀ S T : GeodesicBoundaryStructure M, S.volume ≤ T.volume from
    (h S T).antisymm (h T S)
  refine fun S T => iSup₂_le fun B hB => ?_
  obtain ⟨g, hd, hΓ⟩ := exists_isometry S T
  rw [← Hyperbolic.UpperHalfSpace.volume_image_isometryEquiv g]
  refine le_iSup₂_of_le (g '' B) ⟨?_, (image_mono hB.2.1).trans hd.ge, fun k hk hne => ?_⟩ le_rfl
  · exact g.toHomeomorph.measurableEmbedding.measurableSet_image.2 hB.1
  · have h := hB.2.2 _ ((hΓ k).1 hk) fun h =>
      hne (by simpa [mul_assoc, mul_eq_one_iff_eq_inv] using h)
    have e : k '' (g '' B) = g '' ((g⁻¹ * k * g) '' B) := by
      rw [image_image, image_image]
      exact image_congr fun p _ => (g.apply_symm_apply (k (g p))).symm
    exact e ▸ (disjoint_image_iff g.injective).2 h

/-- The volume of a compact manifold with totally geodesic boundary is that of each structure. -/
theorem geodesicBoundaryVolume_eq [CompactSpace M] (S : GeodesicBoundaryStructure M) :
    Hyperbolic.geodesicBoundaryVolume M = S.volume :=
  (iInf_le _ S).antisymm (le_iInf fun T => (S.volume_eq T).le)

end Hyperbolic.GeodesicBoundaryStructure
