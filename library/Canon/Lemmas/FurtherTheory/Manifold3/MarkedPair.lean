/-
Adding a disc to a surface in the boundary of a 3-manifold.
-/
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.TopManifold.DisjointUnion
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.DiscCone

/-!
# Marking the boundary with a disc

A loop in a disc is trivial, so a surface which is injective on fundamental groups remains so when
a disc is added to it, and an annulus which is injective on fundamental groups has no parallel copy
of its core in a disc.

## Main results

* `FurtherTheory.isPi1Injective_union_disc`.
* `FurtherTheory.ends_union_disc`.
* `FurtherTheory.false_of_isPi1Injective_annulus`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples

namespace FurtherTheory

/-- A loop in a disc bounds a disc. -/
theorem exists_extension_disc {D : Type*} [TopologicalSpace D] (e : D ≃ₜ closedBall (0 : ℂ) 1)
    {f : Circle → D} (hf : Continuous f) :
    ∃ g : closedBall (0 : ℂ) 1 → D, Continuous g ∧ ∀ z, g (Circle.toClosedBall z) = f z := by
  have := Circle.contractibleSpace_closedBall
  have : ContractibleSpace D := e.contractibleSpace
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic (γ := ⟨f, hf⟩)
    ((id_nullhomotopic D).comp_left ⟨f, hf⟩)
  exact ⟨g, g.continuous, hg⟩

variable {M : Type*} [TopologicalSpace M] {A D : Set M}

/-- A surface that is injective on fundamental groups remains so when a disc is added to it. -/
theorem isPi1Injective_union_disc (hA : IsClosed A) (hD : IsClosed D) (hAD : Disjoint A D)
    (h : IsPi1Injective A) (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) : IsPi1Injective (A ∪ D) := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
  have hr : IsPreconnected (range fun z : Circle => d (Circle.toClosedBall z)) :=
    isPreconnected_range (by fun_prop)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hr A D hA hD
    (range_subset_iff.2 fun z => hb _ (Circle.norm_coe z))
    (by rw [hAD.inter_eq, inter_empty]) with h1 | h1
  · obtain ⟨g, hg, hgA, hgd⟩ := h.exists_extension d hd fun z hz => h1 ⟨Circle.ofNormOne z hz, rfl⟩
    exact ⟨g, hg, hgA.trans subset_union_left, hgd⟩
  · obtain ⟨g, hg, hgd⟩ := exists_extension_disc e
      (f := fun z => ⟨d (Circle.toClosedBall z), h1 ⟨z, rfl⟩⟩) (by fun_prop)
    refine ⟨fun z => g z, by fun_prop, range_subset_iff.2 fun z => Or.inr (g z).2, fun z hz => ?_⟩
    exact congrArg Subtype.val (hgd (Circle.ofNormOne z hz))

/-- The two ends of a product with a disc on its side. -/
theorem ends_union_disc {F : Type*} [TopologicalSpace F] [CompactSpace F]
    (hF : IsTopologicalManifold 2 F) {D : Set (F × unitInterval)}
    (hD : D ⊆ boundary 3 (F × unitInterval)) (hd : Disjoint (ends F) D)
    (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) :
    IsClosed (ends F ∪ D) ∧ ends F ∪ D ⊆ boundary 3 (F × unitInterval) ∧
      IsTopologicalManifold 2 ↥(ends F ∪ D) ∧ IsPi1Injective (ends F ∪ D) := by
  have := hF.t2Space
  have := hF.secondCountableTopology
  have : CompactSpace ↥D := e.symm.compactSpace
  have hDc : IsClosed D := (isCompact_iff_compactSpace.2 this).isClosed
  refine ⟨(isClosed_ends F).union hDc, union_subset ?_ hD,
    isTopologicalManifold_union_of_disjoint (isClosed_ends F) hDc hd (isTopologicalManifold_ends hF)
      (isTopologicalManifold_complexClosedBall.of_homeomorph e.symm),
    isPi1Injective_union_disc (isClosed_ends F) hDc hd (isPi1Injective_ends F) e⟩
  have h := hF.boundary_prod_unitInterval
  change boundary 3 (F × unitInterval) = _ at h
  rw [h]
  exact fun p hp => Or.inr hp

/-- The circle is no retract of the disc. -/
theorem false_of_extension_circle {Z : closedBall (0 : ℂ) 1 → Circle} (hZ : Continuous Z)
    (h : ∀ z, Z (Circle.toClosedBall z) = z) : False := by
  have := Circle.contractibleSpace_closedBall
  obtain ⟨F, hF⟩ := Bruschlinsky.isNull_of_contractibleSpace ⟨Z, hZ⟩
  have h1 : Bruschlinsky.IsNull (ContinuousMap.id Circle) :=
    ⟨F.comp Circle.toClosedBall, fun z => (h z).symm.trans (hF _)⟩
  rw [Bruschlinsky.isNull_iff_degree_eq_zero, Circle.degree_id] at h1
  exact one_ne_zero h1

/-- In an annulus that is injective on fundamental groups, the core has no copy in a disc. -/
theorem false_of_isPi1Injective_annulus {κ : Circle × unitInterval → M} (hκ : IsEmbedding κ)
    (h : IsPi1Injective (range κ)) (e : ↥D ≃ₜ closedBall (0 : ℂ) 1) (s : unitInterval)
    (hs : ∀ z, κ (z, s) ∈ D) : False := by
  obtain ⟨d, hd, hds⟩ := exists_extension_disc e (f := fun z => ⟨κ (z, s), hs z⟩)
    (Continuous.subtype_mk (hκ.continuous.comp (by fun_prop)) _)
  obtain ⟨g, hg, hgκ, hgd⟩ := h.exists_extension (fun z => d z) (by fun_prop) fun z hz => by
    rw [← Circle.toClosedBall_ofNormOne z hz, hds]
    exact mem_range_self _
  choose q hq using fun z => hgκ (mem_range_self z)
  have hqc : Continuous q := hκ.continuous_iff.2 (by rwa [show κ ∘ q = g from funext hq])
  refine false_of_extension_circle (hqc.fst) fun z => ?_
  have h1 : κ (q (Circle.toClosedBall z)) = κ (z, s) := by
    rw [hq, hgd _ (Circle.norm_coe z), hds]
  exact congrArg Prod.fst (hκ.injective h1)

end FurtherTheory
