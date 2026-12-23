/-
Infinitely many isomorphisms over the complement of a surface and a sheet.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ManySigns
import Canon.Lemmas.FurtherProofs.SingularCobordism.MarkedCobordism
import Canon.Lemmas.Topology.PuncturedPreconnected

/-!
# Isomorphisms over a cobordism

The isomorphisms of a bundle over the complement of a surface and a sheet in `ℝ × S³` are
conjugations by unit quaternions, which are given up to their signs.  Among infinitely many of them
there are two, whose ratio is continuous if its signs are chosen well.

## Main results

* `SingularInstanton.IsSheet.exists_isPreconnected`: a sheet is connected near the points of the
  surface.
* `FurtherProofs.Orbifold.IsStructureOf.exists_continuousOn_ratio`: two isomorphisms with a
  continuous ratio.
-/

open scoped ContDiff Manifold Quaternion
open Filter Set SingularInstanton Topology
open Metric (ball closedBall sphere)

namespace SingularInstanton

variable {S P : Set (ℝ × ℍ[ℝ])}

/-- Near the points of the surface a sheet is connected off the surface. -/
theorem IsSheet.exists_isPreconnected (h : IsSheet S P) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ IsPreconnected ((U ∩ P) \ S) := by
  by_cases hpP : p ∈ P
  swap
  · refine ⟨Pᶜ, h.1.isOpen_compl, hpP, ?_⟩
    rw [compl_inter_self, empty_sdiff]
    exact isPreconnected_empty
  obtain ⟨φ, U, ε, hε, hU, hpU, hφ, h0, -, hi, h1⟩ := h.2.2 p hpP
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.ball_mem_nhds 0 hε)
    (hφ.continuous.continuousAt (hU.mem_nhds (h0.symm ▸ hpU))))
  have hC : IsClosed (φ '' (closedBall 0 ε \ ball 0 δ)) :=
    (((isCompact_closedBall _ _).diff Metric.isOpen_ball).image hφ.continuous).isClosed
  have h2 {v : ℝ × ℝ} (hv : v ∈ closedBall 0 ε) :
      φ v ∈ φ '' (closedBall 0 ε \ ball 0 δ) ↔ v ∉ ball 0 δ :=
    ⟨fun ⟨w, hw, h⟩ => hi hw.1 hv h ▸ hw.2, fun h => ⟨v, ⟨hv, h⟩, rfl⟩⟩
  -- the part of the sheet is the image of a part of the disc
  have h3 {A : Set (ℝ × ℝ)} (hA : A ⊆ ball 0 ε) (hP : P ∩ U = φ '' A ∩ U) :
      ((U \ φ '' (closedBall 0 ε \ ball 0 δ)) ∩ P) \ S = φ '' {v ∈ A ∩ ball 0 δ | φ v ∉ S} := by
    ext q
    constructor
    · rintro ⟨⟨⟨hqU, hq⟩, hqP⟩, hqS⟩
      obtain ⟨⟨v, hv, rfl⟩, -⟩ := hP.subset ⟨hqP, hqU⟩
      exact ⟨v, ⟨⟨hv, not_not.1 ((h2 (Metric.ball_subset_closedBall (hA hv))).not.1 hq)⟩, hqS⟩, rfl⟩
    · rintro ⟨v, ⟨⟨hvA, hv⟩, hvS⟩, rfl⟩
      exact ⟨⟨⟨(hδU hv).2, (h2 (Metric.ball_subset_closedBall (hA hvA))).not.2 (not_not.2 hv)⟩,
        (hP.superset ⟨⟨v, hvA, rfl⟩, (hδU hv).2⟩).1⟩, hvS⟩
  refine ⟨U \ φ '' (closedBall 0 ε \ ball 0 δ), hU.sdiff hC, ⟨hpU, ?_⟩, ?_⟩
  · rw [← h0, h2 (Metric.mem_closedBall_self hε.le), not_not]
    exact Metric.mem_ball_self hδ
  obtain ⟨hP, hS⟩ | ⟨hP, hS, -⟩ := h1
  · rw [h3 subset_rfl hP]
    convert (Metric.isPreconnected_ball_diff_center (E := ℝ × ℝ)
      (by simp [one_add_one_eq_two]) 0 δ).image φ hφ.continuous.continuousOn using 2
    ext v
    have h4 (hv : v ∈ ball 0 δ) : φ v ∈ S ↔ v = 0 := by
      refine ⟨fun h => hi (Metric.ball_subset_closedBall (hδU hv).1)
        (Metric.mem_closedBall_self hε.le) (((hS hp).1.subset ⟨⟨h, ?_⟩, (hδU hv).2⟩).trans h0.symm),
        fun h => h ▸ h0.symm ▸ hp⟩
      exact (hP.superset ⟨⟨v, (hδU hv).1, rfl⟩, (hδU hv).2⟩).1
    exact ⟨fun h => ⟨h.1.2, (h4 h.1.2).not.1 h.2⟩,
      fun h => ⟨⟨(hδU h.1).1, h.1⟩, (h4 h.1).not.2 h.2⟩⟩
  · rw [h3 inter_subset_left hP]
    refine (Convex.isPreconnected ?_).image φ hφ.continuous.continuousOn
    convert (convex_ball (0 : ℝ × ℝ) δ).inter
      (convex_halfSpace_gt (f := Prod.fst) (LinearMap.fst ℝ ℝ ℝ).isLinear 0) using 1
    ext v
    constructor
    · rintro ⟨⟨hv, hvδ⟩, hvS⟩
      exact ⟨hvδ, lt_of_le_of_ne hv.2 fun h => hvS ((hS v hv).2 h.symm)⟩
    · rintro ⟨hvδ, hv⟩
      have hv' : v ∈ halfSquare ε := ⟨(hδU hvδ).1, (le_of_lt hv : (0 : ℝ) ≤ v.1)⟩
      exact ⟨⟨hv', hvδ⟩, (hS v hv').not.2 (ne_of_gt hv)⟩

end SingularInstanton

namespace FurtherProofs.Orbifold

open OrbifoldSpace

attribute [local instance] fact_finrank_four

variable {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **Two isomorphisms with a continuous ratio.**  There are infinitely many families of unit
quaternions, such that the conjugations by them are continuous off a surface and a sheet.  If the
signs of the ratios can be chosen continuously for early and late times, then there are two families
for which this can be done at all times. -/
theorem IsStructureOf.exists_continuousOn_ratio (hD : IsStructureOf D S G) (hP : IsSheet S P)
    {ι : Type*} [Infinite ι] {r : ι → ConeManifold D → ℍ[ℝ]} (hr : ∀ i x, ‖r i x‖ = 1)
    (hc : ∀ i q, ContinuousOn (fun x => r i x * q * (r i x)⁻¹)
      {x : ConeManifold D | toQuaternion x.2 ∈ sliceComplement S P x.1})
    {m : ℝ} (hm : ∀ i j, ∃ u : ConeManifold D → ℍ[ℝ],
      (∀ x, u x = r j x * (r i x)⁻¹ ∨ u x = -(r j x * (r i x)⁻¹)) ∧ ContinuousOn u
        {x : ConeManifold D | m < |x.1| ∧ toQuaternion x.2 ∈ sliceComplement S P x.1}) :
    ∃ i j, i ≠ j ∧ ∃ u : ConeManifold D → ℍ[ℝ],
      (∀ x, u x = r j x * (r i x)⁻¹ ∨ u x = -(r j x * (r i x)⁻¹)) ∧ ContinuousOn u
        {x : ConeManifold D | toQuaternion x.2 ∈ sliceComplement S P x.1} := by
  have hcp : Continuous (cylinderPoint : ConeManifold D → _) := contMDiff_cylinderPoint.continuous
  have hPc : IsClosed {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P} := hP.1.preimage hcp
  have hV : {x : ConeManifold D | toQuaternion x.2 ∈ sliceComplement S P x.1} =
      (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪
        {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ P})ᶜ := by
    rw [hD.singularSet_eq]
    ext x
    simp [sliceComplement, norm_toQuaternion_coe]
  have hVo : IsOpen {x : ConeManifold D | toQuaternion x.2 ∈ sliceComplement S P x.1} :=
    hV ▸ (isClosed_singularSet.union hPc).isOpen_compl
  have ht : Continuous fun x : ConeManifold D => |x.1| := continuous_abs.comp continuous_fst
  have : SimplyConnectedSpace (ConeManifold D) := by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    exact SimplyConnectedSpace.prod (X := ℝ)
  have : LocallyPathConnectedSpace (ConeManifold D) := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact Prod.locallyPathConnectedSpace (X := ℝ)
  rw [hV] at hc ⊢
  refine (hD.isMarking hP).exists_continuousOn_ratio
    hPc (fun x hx => ?_) hr hc (isCompact_Icc (a := -m) (b := m) |>.prod isCompact_univ)
    fun i j x hx => ?_
  · rw [hD.singularSet_eq] at hx ⊢
    obtain ⟨U, hU, hxU, hUc⟩ := hP.exists_isPreconnected (p := cylinderPoint x) hx
    refine ⟨cylinderPoint ⁻¹' U, hcp.continuousAt (hU.mem_nhds hxU),
      isClosedEmbedding_cylinderPoint.isInducing.isPreconnected_image.1 ?_⟩
    convert hUc using 1
    exact image_preimage_eq_of_subset (f := cylinderPoint) (s := (U ∩ P) \ S) fun p hp =>
      exists_cylinderPoint_eq (hP.2.1 p hp.1.2)
  · obtain ⟨u, hu, huc⟩ := hm i j
    have h1 : IsOpen {x : ConeManifold D | m < |x.1|} := isOpen_lt continuous_const ht
    have h2 : m < |x.1| := not_le.1 fun h => hx ⟨abs_le.1 h, mem_univ _⟩
    refine ⟨u, ?_⟩
    filter_upwards [h1.mem_nhds h2] with y hy hyV
    exact ⟨hu y, huc.continuousAt ((h1.inter hVo).mem_nhds ⟨hy, hV ▸ hyV⟩)⟩

end FurtherProofs.Orbifold
