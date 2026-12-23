import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Models

/-!
# The pieces of a surgery on a loop

The manifold `X` is covered by the complement of the loop, or of a closed tube about it, and the
open tube; they meet in the part of the tube away from the loop.  The manifold `X'` is covered by
the complement of the sphere and its tube, and the exchange carries the first intersection onto
the second.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.tubeMap`, `farInclusion`,
  `farTube`: the pieces on the side of the loop.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopExchange.complMap`, `interMap`: the
  pieces on the other side. -/

open Set Function Metric Topology AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant

/-- A surjective embedding pulls cohomology back bijectively. -/
theorem bijective_map_of_isEmbedding {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (hf : IsEmbedding f) (hs : Surjective f) (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k f) :=
  singularCohomologyB.bijective_map_of_homotopyEquiv
    (hf.toHomeomorphOfSurjective hs).toHomotopyEquiv f rfl k

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {T : LoopModel → X} {F : BeltModel → X'} {h : X → X'}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- A point is off the loop when it is off the closed tube of radius zero. -/
theorem compl_loopCore_eq (T : LoopModel → X) : (loopCore T)ᶜ = (T '' {p | ‖p.1‖ ≤ 0})ᶜ := by
  simp only [loopCore, norm_le_zero_iff]

namespace IsLoopTube

/-- The tube, onto its image. -/
def tubeMap (hT : IsLoopTube oX T) : C(LoopModel, ↥(range T)) :=
  ⟨fun p => ⟨T p, mem_range_self p⟩, hT.isOpenEmbedding.continuous.subtype_mk _⟩

/-- The tube is homeomorphic to its image. -/
theorem bijective_map_tubeMap (hT : IsLoopTube oX T) (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k hT.tubeMap) :=
  bijective_map_of_isEmbedding _ (hT.isOpenEmbedding.isEmbedding.codRestrict _ _)
    (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩) k

/-- The image of a tube has no classes above degree one. -/
theorem subsingleton_cohomology_range (hT : IsLoopTube oX T) {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (singularCohomologyB ℚ ↥(range T) ℚ k) :=
  have := subsingleton_cohomology_circle hk
  ((bijective_map_loopZero k).1.comp (hT.bijective_map_tubeMap k).1).subsingleton

variable {R : ℝ} {U : Set X}

/-- The part of the tube away from the loop lies in the complement of a closed tube. -/
theorem apply_mem_of_mem_farModel (hT : IsLoopTube oX T) (hU : U = (T '' {p | ‖p.1‖ ≤ R})ᶜ)
    {p : LoopModel} (hp : p ∈ farModel R) : T p ∈ U :=
  hU ▸ fun hp' => not_le.2 (show R < ‖p.1‖ from hp) (hT.injective.mem_set_image.1 hp')

/-- The part of the tube away from the loop, in the complement of a closed tube. -/
def farInclusion (hT : IsLoopTube oX T) (hU : U = (T '' {p | ‖p.1‖ ≤ R})ᶜ) : C(farModel R, U) :=
  ⟨fun p => ⟨T p.1, hT.apply_mem_of_mem_farModel hU p.2⟩,
    (hT.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The part of the tube away from the loop, as the intersection of the two pieces. -/
def farTube (hT : IsLoopTube oX T) (hU : U = (T '' {p | ‖p.1‖ ≤ R})ᶜ) :
    C(farModel R, ↥(U ∩ range T)) :=
  ⟨fun p => ⟨T p.1, hT.apply_mem_of_mem_farModel hU p.2, mem_range_self p.1⟩,
    (hT.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The part of the tube away from the loop is homeomorphic to the intersection. -/
theorem bijective_map_farTube (hT : IsLoopTube oX T) (hU : U = (T '' {p | ‖p.1‖ ≤ R})ᶜ) (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k (hT.farTube hU)) := by
  refine bijective_map_of_isEmbedding (hT.farTube hU)
    ((hT.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.subtypeVal (p := (· ∈ farModel R)))).codRestrict
      _ fun p => (hT.farTube hU p).2) ?_ k
  rintro ⟨_, hx, p, rfl⟩
  refine ⟨⟨p, ?_⟩, rfl⟩
  rw [hU] at hx
  exact not_le.1 fun (hp : ‖p.1‖ ≤ R) => hx (mem_image_of_mem T hp)

/-- A class of the tube, pulled back to the part away from the loop, comes from the angle. -/
theorem map_farTube_inclusionMap (hT : IsLoopTube oX T) (hU : U = (T '' {p | ‖p.1‖ ≤ R})ᶜ)
    (k : ℕ) (β : singularCohomologyB ℚ ↥(range T) ℚ k) :
    singularCohomologyB.map ℚ ℚ k (hT.farTube hU)
        (singularCohomologyB.map ℚ ℚ k (inclusionMap inter_subset_right) β) =
      singularCohomologyB.map ℚ ℚ k (farAngle R)
        (singularCohomologyB.map ℚ ℚ k loopZero (singularCohomologyB.map ℚ ℚ k hT.tubeMap β)) := by
  have hsnd : ∀ γ : singularCohomologyB ℚ LoopModel ℚ k, singularCohomologyB.map ℚ ℚ k
      (ContinuousMap.snd : C(LoopModel, Circle)) (singularCohomologyB.map ℚ ℚ k loopZero γ) = γ :=
    fun γ => (bijective_map_loopZero k).1 (by
      rw [singularCohomologyB.map_map]
      exact LinearMap.congr_fun (singularCohomologyB.map_id ℚ ℚ k) _)
  calc _ = singularCohomologyB.map ℚ ℚ k
        (⟨Subtype.val, continuous_subtype_val⟩ : C(farModel R, LoopModel))
        (singularCohomologyB.map ℚ ℚ k hT.tubeMap β) := by
        rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
        rfl
    _ = _ := by
        conv_lhs => rw [← hsnd (singularCohomologyB.map ℚ ℚ k hT.tubeMap β)]
        rw [singularCohomologyB.map_map]
        rfl

end IsLoopTube

namespace IsBeltTube

/-- The tube about the sphere, onto its image. -/
def tubeMap (hF : IsBeltTube oX' F) : C(BeltModel, ↥(range F)) :=
  ⟨fun p => ⟨F p, mem_range_self p⟩, hF.isOpenEmbedding.continuous.subtype_mk _⟩

/-- The tube about the sphere is homeomorphic to its image. -/
theorem bijective_map_tubeMap (hF : IsBeltTube oX' F) (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k hF.tubeMap) :=
  bijective_map_of_isEmbedding _ (hF.isOpenEmbedding.isEmbedding.codRestrict _ _)
    (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩) k

/-- The complement of the sphere is open. -/
theorem isOpen_compl_core [T2Space X'] (hF : IsBeltTube oX' F) : IsOpen (beltCore F)ᶜ := by
  have : {q : BeltModel | q.2 = 0} = univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext q; simp
  rw [beltCore, this]
  exact ((isCompact_univ.prod isCompact_singleton).image
    hF.isOpenEmbedding.continuous).isClosed.isOpen_compl

omit [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X'] in
/-- The complement of the sphere and its tube cover. -/
theorem compl_core_union_range (F : BeltModel → X') : (beltCore F)ᶜ ∪ range F = univ :=
  eq_univ_of_univ_subset fun x _ => (em (x ∈ beltCore F)).elim
    (fun hx => Or.inr (image_subset_range _ _ hx)) Or.inl

end IsBeltTube

namespace IsLoopExchange

/-- The exchange as a map of the complements. -/
def complMap (e : IsLoopExchange oX oX' T F h) : C(↥(loopCore T)ᶜ, ↥(beltCore F)ᶜ) :=
  ⟨fun x => ⟨h x, e.image_eq.subset (mem_image_of_mem h x.2)⟩,
    (e.map _ subset_rfl).continuous.subtype_mk _⟩

/-- The exchange on the complement of the loop is an open embedding. -/
theorem isOpenEmbedding_map [T2Space X] (e : IsLoopExchange oX oX' T F h) :
    IsOpenEmbedding (e.map _ (subset_refl (loopCore T)ᶜ)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (e.map _ subset_rfl).continuous
    (fun x y hxy => Subtype.ext (e.injOn x.2 y.2 hxy)) fun O hO => ?_
  have hO' := e.loopTube.isClosed_core.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap O hO
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hxf, hf⟩ := e.isLocalDiffeomorphAt x.1 x.2
  refine Filter.mem_of_superset ((f.toOpenPartialHomeomorph.isOpen_image_source_inter hO').mem_nhds
    ⟨x.1, ⟨hxf, mem_image_of_mem _ hx⟩, (hf hxf).symm⟩) ?_
  rintro _ ⟨_, ⟨hy, z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, hf hy⟩

/-- The complements are homeomorphic by the exchange. -/
theorem bijective_map_complMap [T2Space X] (e : IsLoopExchange oX oX' T F h) (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k e.complMap) :=
  bijective_map_of_isEmbedding _ (e.isOpenEmbedding_map.isEmbedding.codRestrict _ _)
    (fun ⟨_, hy⟩ => let ⟨x, hx, hxy⟩ := e.image_eq.symm.subset hy
      ⟨⟨x, hx⟩, Subtype.ext hxy⟩) k

/-- The exchange sends the tube of the loop, off the loop, into the tube of the sphere. -/
theorem map_tube_mem (e : IsLoopExchange oX oX' T F h) {x : X} (hx : x ∈ (loopCore T)ᶜ)
    (hxT : x ∈ range T) : h x ∈ range F := by
  obtain ⟨p, rfl⟩ := hxT
  exact ⟨_, (e.map_tube p fun hp => hx (mem_image_of_mem T hp)).symm⟩

/-- The exchange as a map of the intersections. -/
def interMap (e : IsLoopExchange oX oX' T F h) :
    C(↥((loopCore T)ᶜ ∩ range T), ↥((beltCore F)ᶜ ∩ range F)) :=
  ⟨fun x => ⟨h x, (e.complMap ⟨x, x.2.1⟩).2, e.map_tube_mem x.2.1 x.2.2⟩,
    ((e.map _ subset_rfl).continuous.comp
      (continuous_inclusion inter_subset_left)).subtype_mk _⟩

/-- The intersections are homeomorphic by the exchange. -/
theorem bijective_map_interMap [T2Space X] (e : IsLoopExchange oX oX' T F h) (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k e.interMap) := by
  refine bijective_map_of_isEmbedding e.interMap ((e.isOpenEmbedding_map.isEmbedding.comp
    (IsEmbedding.inclusion (inter_subset_left (t := range T)))).codRestrict _ fun x =>
      (e.interMap x).2) ?_ k
  rintro ⟨_, hy, q, rfl⟩
  have hq : q.2 ≠ 0 := fun hq => hy (mem_image_of_mem F hq)
  have hp := BordismB.SphereDiscModel.exchangeInv_fst_ne hq
  refine ⟨⟨T (BordismB.SphereDiscModel.exchangeInv q),
    fun hx => hp (e.loopTube.mem_core_iff.1 hx), mem_range_self _⟩, Subtype.ext ?_⟩
  show h (T _) = F q
  rw [e.map_tube _ hp, BordismB.SphereDiscModel.exchange_exchangeInv hq]

/-- A class of the tube about the sphere, pulled back to the tube about the loop off the loop,
comes from the direction. -/
theorem map_farTube_interMap (e : IsLoopExchange oX oX' T F h) (k : ℕ)
    (β : singularCohomologyB ℚ ↥(range F) ℚ k)
    (γ : singularCohomologyB ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ k)
    (hγ : singularCohomologyB.map ℚ ℚ k ContinuousMap.fst γ =
      singularCohomologyB.map ℚ ℚ k e.beltTube.tubeMap β) :
    singularCohomologyB.map ℚ ℚ k (e.loopTube.farTube (compl_loopCore_eq T))
        (singularCohomologyB.map ℚ ℚ k e.interMap
          (singularCohomologyB.map ℚ ℚ k (inclusionMap inter_subset_right) β)) =
      singularCohomologyB.map ℚ ℚ k (farDirection le_rfl) γ := by
  let q : C(farModel 0, BeltModel) :=
    ⟨fun p => BordismB.SphereDiscModel.exchange p.1, continuous_iff_continuousAt.2 fun p =>
      (BordismB.SphereDiscModel.contMDiffAt_exchange
        (fst_ne_zero_of_mem_farModel le_rfl p.2)).continuousAt.comp
        continuous_subtype_val.continuousAt⟩
  rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
  have h1 : ((inclusionMap inter_subset_right).comp e.interMap).comp
      (e.loopTube.farTube (compl_loopCore_eq T)) = e.beltTube.tubeMap.comp q :=
    ContinuousMap.ext fun p => Subtype.ext (e.map_tube _ (fst_ne_zero_of_mem_farModel le_rfl p.2))
  rw [← ContinuousMap.comp_assoc, h1, ← singularCohomologyB.map_map, ← hγ,
    singularCohomologyB.map_map]
  congr 2
  exact ContinuousMap.ext fun p => Subtype.ext
    (Schoenflies.coe_sphereRetraction (fst_ne_zero_of_mem_farModel le_rfl p.2))

end IsLoopExchange

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
