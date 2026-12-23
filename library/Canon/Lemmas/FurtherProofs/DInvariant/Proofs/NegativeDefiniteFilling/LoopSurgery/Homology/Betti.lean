import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Shell
import Canon.Lemmas.SingularCohomology.FreeRank

/-!
# The Betti numbers of a surgery on a loop

Let a loop be exchanged for a sphere and let a class of degree one be non-zero on the loop.  By
Mayer-Vietoris the classes of degree one of `X` are those of the complement of the loop and those
of `X'` are the ones among them which are zero on a circle about the sphere; and, when the boundary
has no classes of degree one, the classes of degree two of both sides are those of the common
complement.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.bijective_map_compl_two`,
  `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.bijective_map_two`: the
  classes of degree two.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.finrank_one_add_one`: the
  first Betti number drops by one.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.finrank_two_eq`: the second
  Betti number is kept. -/

open Set Function Metric Topology AlgebraicTopology Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant

/-- The classes of degree one of the circle are the multiples of any one which is not zero. -/
theorem exists_smul_eq_circle {c : singularCohomologyB ℚ Circle ℚ 1} (hc : c ≠ 0)
    (c' : singularCohomologyB ℚ Circle ℚ 1) : ∃ r : ℚ, r • c = c' := by
  let E := singularCohomologyOneCircle ℚ ℚ
  refine ⟨E c' / E c, E.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ((LinearEquiv.map_ne_zero_iff E).2 hc)]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {T : LoopModel → X} {F : BeltModel → X'} {h : X → X'}

namespace IsLoopTube

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The complement of the loop and the tube cover. -/
theorem compl_core_union_range (T : LoopModel → X) : (loopCore T)ᶜ ∪ range T = univ :=
  eq_univ_of_univ_subset fun x _ => (em (x ∈ loopCore T)).elim
    (fun hx => Or.inr (image_subset_range _ _ hx)) Or.inl

/-- Below degree two the classes of the intersection come from the tube. -/
theorem exists_map_range_eq (hT : IsLoopTube oX T) {k : ℕ} (hk : k ≤ 1)
    (g : singularCohomologyB ℚ ↥((loopCore T)ᶜ ∩ range T) ℚ k) :
    ∃ β : singularCohomologyB ℚ ↥(range T) ℚ k,
      singularCohomologyB.map ℚ ℚ k (inclusionMap inter_subset_right) β = g := by
  obtain ⟨γ, hγ⟩ : ∃ γ, singularCohomologyB.map ℚ ℚ k (farAngle 0) γ =
      singularCohomologyB.map ℚ ℚ k (hT.farTube (compl_loopCore_eq T)) g := by
    interval_cases k
    · exact surjective_map_farAngle_zero le_rfl _
    · exact (bijective_map_farAngle le_rfl).2 _
  obtain ⟨ν, rfl⟩ := (bijective_map_loopZero k).2 γ
  obtain ⟨β, rfl⟩ := (hT.bijective_map_tubeMap k).2 ν
  exact ⟨β, (hT.bijective_map_farTube (compl_loopCore_eq T) k).1
    ((hT.map_farTube_inclusionMap (compl_loopCore_eq T) k β).trans hγ)⟩

/-- A class of degree one of the tube which is zero on the intersection is zero. -/
theorem eq_zero_of_map_inter_eq_zero (hT : IsLoopTube oX T)
    (β : singularCohomologyB ℚ ↥(range T) ℚ 1)
    (hβ : singularCohomologyB.map ℚ ℚ 1 (inclusionMap inter_subset_right) β =
      (0 : singularCohomologyB ℚ ↥((loopCore T)ᶜ ∩ range T) ℚ 1)) : β = 0 := by
  refine (hT.bijective_map_tubeMap 1).1 ((bijective_map_loopZero 1).1
    ((bijective_map_farAngle le_rfl).1 ?_))
  rw [← hT.map_farTube_inclusionMap (compl_loopCore_eq T), hβ]
  simp only [map_zero]

/-- **The classes of degree one of `X` are those of the complement of the loop.** -/
theorem bijective_map_compl_one [T2Space X] (hT : IsLoopTube oX T) :
    Bijective (singularCohomologyB.map ℚ ℚ 1 (subsetInclusion (loopCore T)ᶜ)) := by
  have hU := hT.isClosed_core.isOpen_compl
  have hV := hT.isOpenEmbedding.isOpen_range
  refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, fun u => ?_⟩
  · refine singularCohomologyB.eq_zero_of_openCover hU hV (compl_core_union_range T)
      (fun g => ?_) γ hγ (hT.eq_zero_of_map_inter_eq_zero _ ?_)
    · obtain ⟨β, rfl⟩ := hT.exists_map_range_eq zero_le_one g
      exact ⟨0, β, by rw [map_zero, zero_add]⟩
    · rw [singularCohomologyB.map_inclusionMap_subsetInclusion,
        ← singularCohomologyB.map_inclusionMap_subsetInclusion inter_subset_left, hγ, map_zero]
  · obtain ⟨β, hβ⟩ := hT.exists_map_range_eq le_rfl
      (singularCohomologyB.map ℚ ℚ 1 (inclusionMap inter_subset_left) u)
    obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hV
      (compl_core_union_range T) u β hβ.symm
    exact ⟨γ, hγ⟩

/-- **The classes of degree two of `X` are those of the complement of the loop.** -/
theorem bijective_map_compl_two [T2Space X] [CompactSpace X] (hT : IsLoopTube oX T)
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    {a : singularCohomologyB ℚ X ℚ 1} (ha : singularCohomologyB.map ℚ ℚ 1 hT.coreMap a ≠ 0) :
    Bijective (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (loopCore T)ᶜ)) := by
  have hU := hT.isClosed_core.isOpen_compl
  have hV := hT.isOpenEmbedding.isOpen_range
  have := hT.subsingleton_cohomology_range (k := 2) le_rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, fun u => ?_⟩
  · refine singularCohomologyB.eq_zero_of_openCover hU hV (compl_core_union_range T)
      (fun g => ?_) γ hγ (Subsingleton.elim _ _)
    obtain ⟨β, rfl⟩ := hT.exists_map_range_eq le_rfl g
    exact ⟨0, β, by rw [map_zero, zero_add]⟩
  · obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hV
      (compl_core_union_range T) u (0 : singularCohomologyB ℚ ↥(range T) ℚ 2) (by
        refine (hT.bijective_map_farTube (compl_loopCore_eq T) 2).1 ?_
        rw [map_zero, map_zero, singularCohomologyB.map_map]
        exact hT.map_farInclusion_eq_zero ha u)
    exact ⟨γ, hγ⟩

end IsLoopTube

namespace IsLoopExchange

/-- Restricting to the complement of the sphere and exchanging is the exchange. -/
theorem map_complMap (e : IsLoopExchange oX oX' T F h) (k : ℕ)
    (c : singularCohomologyB ℚ X' ℚ k) :
    singularCohomologyB.map ℚ ℚ k (e.map _ subset_rfl) c =
      singularCohomologyB.map ℚ ℚ k e.complMap
        (singularCohomologyB.map ℚ ℚ k (subsetInclusion (beltCore F)ᶜ) c) := by
  rw [singularCohomologyB.map_map]
  rfl

variable [T2Space X] [T2Space X'] (e : IsLoopExchange oX oX' T F h)

include e

omit [T2Space X] [T2Space X'] in
/-- The sphere's tube has no classes of degree one. -/
theorem subsingleton_cohomology_range_belt :
    Subsingleton (singularCohomologyB ℚ ↥(range F) ℚ 1) := by
  have := subsingleton_singularCohomology_one_sphere ℚ ℚ (le_refl 2)
  refine ⟨fun x y => (e.beltTube.bijective_map_tubeMap 1).1 ?_⟩
  obtain ⟨x', hx⟩ := (bijective_map_fst_belt 1).2
    (singularCohomologyB.map ℚ ℚ 1 e.beltTube.tubeMap x)
  obtain ⟨y', hy⟩ := (bijective_map_fst_belt 1).2
    (singularCohomologyB.map ℚ ℚ 1 e.beltTube.tubeMap y)
  rw [← hx, ← hy, Subsingleton.elim x' y']

omit [T2Space X'] in
/-- The classes of the intersection of degree zero and two come from the tube of the sphere,
uniquely in degree two. -/
theorem bijective_map_inter_belt :
    Surjective (singularCohomologyB.map ℚ ℚ 0
      (inclusionMap inter_subset_right : C(↥((beltCore F)ᶜ ∩ range F), ↥(range F)))) ∧
    Bijective (singularCohomologyB.map ℚ ℚ 2
      (inclusionMap inter_subset_right : C(↥((beltCore F)ᶜ ∩ range F), ↥(range F)))) := by
  have hs : ∀ k, Surjective (singularCohomologyB.map ℚ ℚ k (farDirection (le_refl (0 : ℝ)))) →
      Surjective (singularCohomologyB.map ℚ ℚ k
        (inclusionMap inter_subset_right : C(↥((beltCore F)ᶜ ∩ range F), ↥(range F)))) := by
    intro k hk g
    obtain ⟨γ, hγ⟩ := hk (singularCohomologyB.map ℚ ℚ k (e.loopTube.farTube (compl_loopCore_eq T))
      (singularCohomologyB.map ℚ ℚ k e.interMap g))
    obtain ⟨β, hβ⟩ := (e.beltTube.bijective_map_tubeMap k).2
      (singularCohomologyB.map ℚ ℚ k ContinuousMap.fst γ)
    refine ⟨β, (e.bijective_map_interMap k).1
      ((e.loopTube.bijective_map_farTube (compl_loopCore_eq T) k).1 ?_)⟩
    rw [e.map_farTube_interMap k β γ hβ.symm, hγ]
  refine ⟨hs 0 (surjective_map_farDirection_zero le_rfl), ⟨(injective_iff_map_eq_zero _).2
    fun β hβ => ?_, hs 2 (bijective_map_farDirection le_rfl).2⟩⟩
  obtain ⟨γ, hγ⟩ := (bijective_map_fst_belt 2).2
    (singularCohomologyB.map ℚ ℚ 2 e.beltTube.tubeMap β)
  have h0 := e.map_farTube_interMap 2 β γ hγ
  rw [hβ, map_zero, map_zero] at h0
  rw [(bijective_map_farDirection le_rfl).1 (h0.symm.trans (map_zero _).symm), map_zero] at hγ
  exact (e.beltTube.bijective_map_tubeMap 2).1 (hγ.symm.trans (map_zero _).symm)

omit [T2Space X'] in
/-- When a class is not zero on the loop, every class of degree one of the intersection about the
sphere extends to the complement of the sphere. -/
theorem exists_map_compl_eq {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0)
    (g : singularCohomologyB ℚ ↥((beltCore F)ᶜ ∩ range F) ℚ 1) :
    ∃ u : singularCohomologyB ℚ ↥(beltCore F)ᶜ ℚ 1,
      singularCohomologyB.map ℚ ℚ 1 (inclusionMap inter_subset_left) u = g := by
  have hT := e.loopTube
  obtain ⟨β, hβ⟩ := hT.exists_map_range_eq le_rfl (singularCohomologyB.map ℚ ℚ 1 e.interMap g)
  have hcore : ∀ b, singularCohomologyB.map ℚ ℚ 1 loopZero (singularCohomologyB.map ℚ ℚ 1
      hT.tubeMap (singularCohomologyB.map ℚ ℚ 1 (subsetInclusion (range T)) b)) =
      singularCohomologyB.map ℚ ℚ 1 hT.coreMap b := fun b => by
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
    rfl
  obtain ⟨r, hr⟩ := exists_smul_eq_circle ha
    (singularCohomologyB.map ℚ ℚ 1 loopZero (singularCohomologyB.map ℚ ℚ 1 hT.tubeMap β))
  have hβa : singularCohomologyB.map ℚ ℚ 1 (subsetInclusion (range T)) (r • a) = β :=
    (hT.bijective_map_tubeMap 1).1 ((bijective_map_loopZero 1).1 (by rw [hcore, map_smul, hr]))
  obtain ⟨u, hu⟩ := (e.bijective_map_complMap 1).2
    (singularCohomologyB.map ℚ ℚ 1 (subsetInclusion (loopCore T)ᶜ) (r • a))
  refine ⟨u, (e.bijective_map_interMap 1).1 ?_⟩
  rw [← hβ, ← hβa, singularCohomologyB.map_inclusionMap_subsetInclusion,
    ← singularCohomologyB.map_inclusionMap_subsetInclusion inter_subset_left, ← hu,
    singularCohomologyB.map_map, singularCohomologyB.map_map]
  rfl

/-- **The classes of degree two of `X'` are those of the common complement.** -/
theorem bijective_map_two {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0) :
    Bijective (singularCohomologyB.map ℚ ℚ 2 (e.map _ (subset_refl (loopCore T)ᶜ))) := by
  have hU := e.beltTube.isOpen_compl_core
  have hV := e.beltTube.isOpenEmbedding.isOpen_range
  refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, fun u => ?_⟩
  · rw [e.map_complMap] at hγ
    have hγU := (e.bijective_map_complMap 2).1 (hγ.trans (map_zero _).symm)
    refine singularCohomologyB.eq_zero_of_openCover hU hV (IsBeltTube.compl_core_union_range F)
      (fun g => ?_) γ hγU (e.bijective_map_inter_belt.2.1 ?_)
    · obtain ⟨u, rfl⟩ := e.exists_map_compl_eq ha g
      exact ⟨u, 0, by rw [map_zero, add_zero]⟩
    · rw [singularCohomologyB.map_inclusionMap_subsetInclusion, map_zero,
        ← singularCohomologyB.map_inclusionMap_subsetInclusion inter_subset_left, hγU, map_zero]
  · obtain ⟨u', rfl⟩ := (e.bijective_map_complMap 2).2 u
    obtain ⟨β, hβ⟩ := e.bijective_map_inter_belt.2.2
      (singularCohomologyB.map ℚ ℚ 2 (inclusionMap inter_subset_left) u')
    obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hV
      (IsBeltTube.compl_core_union_range F) u' β hβ.symm
    exact ⟨γ, by rw [e.map_complMap, hγ]⟩

/-- The classes of degree one of `X'` inject into those of the common complement, with image the
classes which vanish on the intersection. -/
theorem injective_map_one_and_range_eq :
    Injective (singularCohomologyB.map ℚ ℚ 1 (e.map _ (subset_refl (loopCore T)ᶜ))) ∧
    LinearMap.range (singularCohomologyB.map ℚ ℚ 1 (e.map _ (subset_refl (loopCore T)ᶜ))) =
      LinearMap.ker (singularCohomologyB.map ℚ ℚ 1
        (e.loopTube.farInclusion (compl_loopCore_eq T))) := by
  have hU := e.beltTube.isOpen_compl_core
  have hV := e.beltTube.isOpenEmbedding.isOpen_range
  have := e.subsingleton_cohomology_range_belt
  refine ⟨(injective_iff_map_eq_zero _).2 fun γ hγ => ?_, le_antisymm ?_ fun u hu => ?_⟩
  · rw [e.map_complMap] at hγ
    refine singularCohomologyB.eq_zero_of_openCover hU hV (IsBeltTube.compl_core_union_range F)
      (fun g => ?_) γ ((e.bijective_map_complMap 1).1 (hγ.trans (map_zero _).symm))
      (Subsingleton.elim _ _)
    obtain ⟨β, rfl⟩ := e.bijective_map_inter_belt.1 g
    exact ⟨0, β, by rw [map_zero, zero_add]⟩
  · rintro _ ⟨γ, rfl⟩
    rw [LinearMap.mem_ker, singularCohomologyB.map_map]
    have hf : (e.map _ subset_rfl).comp (e.loopTube.farInclusion (compl_loopCore_eq T)) =
        (subsetInclusion (range F)).comp (((inclusionMap inter_subset_right).comp e.interMap).comp
          (e.loopTube.farTube (compl_loopCore_eq T))) := rfl
    rw [hf, ← singularCohomologyB.map_map _ (subsetInclusion (range F)),
      Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 (subsetInclusion (range F)) γ) 0, map_zero]
  · obtain ⟨u', rfl⟩ := (e.bijective_map_complMap 1).2 u
    obtain ⟨γ, hγ, -⟩ := singularCohomologyB.exists_map_eq_of_openCover hU hV
      (IsBeltTube.compl_core_union_range F) u' (0 : singularCohomologyB ℚ ↥(range F) ℚ 1) (by
        refine (e.bijective_map_interMap 1).1
          ((e.loopTube.bijective_map_farTube (compl_loopCore_eq T) 1).1 ?_)
        rw [LinearMap.mem_ker, singularCohomologyB.map_map] at hu
        rw [map_zero, map_zero, map_zero, singularCohomologyB.map_map, singularCohomologyB.map_map]
        exact hu)
    exact ⟨γ, by rw [e.map_complMap, hγ]⟩

/-- **The first Betti number drops by one.** -/
theorem finrank_one_add_one [CompactSpace X] {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0) :
    finrank ℚ (singularCohomologyB ℚ X' ℚ 1) + 1 = finrank ℚ (singularCohomologyB ℚ X ℚ 1) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) X
  have := hN.finite_singularCohomologyB_rat 1
  let eU := LinearEquiv.ofBijective _ e.loopTube.bijective_map_compl_one
  have := Module.Finite.equiv eU
  set f := singularCohomologyB.map ℚ ℚ 1 (e.loopTube.farInclusion (compl_loopCore_eq T))
  have hfar : finrank ℚ (singularCohomologyB ℚ (farModel 0) ℚ 1) = 1 := by
    rw [← (LinearEquiv.ofBijective _ (bijective_map_farAngle (le_refl (0 : ℝ)))).finrank_eq,
      (singularCohomologyOneCircle ℚ ℚ).finrank_eq, finrank_self]
  have hfs : Surjective f := fun g => by
    obtain ⟨g', rfl⟩ := (e.loopTube.bijective_map_farTube (compl_loopCore_eq T) 1).2 g
    obtain ⟨g'', rfl⟩ := (e.bijective_map_interMap 1).2 g'
    obtain ⟨u, rfl⟩ := e.exists_map_compl_eq ha g''
    refine ⟨singularCohomologyB.map ℚ ℚ 1 e.complMap u, ?_⟩
    simp only [f, singularCohomologyB.map_map]
    rfl
  obtain ⟨hinj, hrange⟩ := e.injective_map_one_and_range_eq
  have hrank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hfs, finrank_top, hfar] at hrank
  rw [(LinearEquiv.ofInjective _ hinj).finrank_eq, hrange, eU.finrank_eq, ← hrank, add_comm]

/-- **The second Betti number is kept.** -/
theorem finrank_two_eq [CompactSpace X]
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0) :
    finrank ℚ (singularCohomologyB ℚ X' ℚ 2) = finrank ℚ (singularCohomologyB ℚ X ℚ 2) :=
  ((LinearEquiv.ofBijective _ (e.bijective_map_two ha)).trans
    (LinearEquiv.ofBijective _ (e.loopTube.bijective_map_compl_two ha)).symm).finrank_eq

/-- The rank of the second integral cohomology is kept. -/
theorem finrank_int_two_eq [CompactSpace X] [CompactSpace X']
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    {a : singularCohomologyB ℚ X ℚ 1}
    (ha : singularCohomologyB.map ℚ ℚ 1 e.loopTube.coreMap a ≠ 0) :
    finrank ℤ (singularCohomologyB ℤ X' ℤ 2) = finrank ℤ (singularCohomologyB ℤ X ℤ 2) := by
  rw [finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) X' 1,
    finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) X 1]
  exact e.finrank_two_eq ha

end IsLoopExchange

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
