/-
The pieces of an e-surface cut along a cut system have genus zero.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SurfaceType
import Canon.Lemmas.FurtherNotions.CutComplex.PieceGenus

/-!
# The pieces of a cut e-surface have genus zero

An e-surface is a disjoint union of compact surfaces, so disjoint simple closed curves in its
interior cut it into surfaces of some genus with boundary circles and ends.  The curves are a cut
system exactly when all these genera are zero.

## Main results

* `FurtherNotions.CutComplex.isCutSystem_iff_isOfType`: the cut systems, in terms of the genus.
-/

open Set Metric Topology Function Surface
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {C : Set (Set S)}

/-- A piece of an e-surface cut along disjoint simple closed curves in the interior is a surface of
some genus, with boundary circles and ends. -/
theorem exists_isOfType_piece (X : ESurface I S) (hf : C.Finite)
    (hc : ∀ c ∈ C, IsSimpleClosedCurve c) (hb : ∀ c ∈ C, Disjoint c (I.boundary S))
    (hd : C.Pairwise Disjoint) {x : S} (hx : x ∈ (⋃₀ C)ᶜ) :
    ∃ h b m, IsOfType ↥(connectedComponentIn (⋃₀ C)ᶜ x) h b m := by
  have := X.t2Space
  have := X.compactSpace
  have : LocallyConnectedSpace S := by
    obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
      (TopManifold.isTopologicalManifold_of_model I S X.finrank_eq_two)
    exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  -- the component of the point is a connected surface
  let T : TopologicalSpace.Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hxT : x ∈ T := mem_connectedComponent
  have hsub : ∀ {A : Set S}, IsPreconnected A → ∀ y ∈ A, y ∈ T → A ⊆ T := fun hA y hy hyT =>
    (hA.subset_connectedComponent hy).trans (connectedComponent_eq hyT).symm.subset
  have : CompactSpace T := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨g, n, hT⟩ := FurtherTheorems.MaximalMarkings.exists_isOfType_of_compactSpace
    (X.orientation.restrictOpens T) X.finrank_eq_two
  -- the curves in it
  let ι := {c : C // c.1 ⊆ T}
  have : Finite C := hf
  let c : ι → Set T := fun i => Subtype.val ⁻¹' i.1.1
  have hcc : (⋃ i, c i)ᶜ = Subtype.val ⁻¹' (⋃₀ C)ᶜ := by
    ext y
    refine not_congr ?_
    simp only [mem_iUnion, mem_preimage, mem_sUnion, c]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.1.1, i.1.2, hi⟩
    · rintro ⟨a, ha, hya⟩
      obtain ⟨γ, hγ, rfl⟩ := hc a ha
      exact ⟨⟨⟨_, ha⟩, hsub (isPreconnected_range hγ.continuous) _ hya y.2⟩, hya⟩
  have hp : ∀ y : T, IsPlanarAt y ↔ (y : S) ∉ I.boundary S := fun y => by
    rw [← isPlanarAt_subtype_iff T.isOpen, boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
    simp
  obtain ⟨h, b, m, ht⟩ := exists_isOfType_connectedComponentIn hT (c := c) (x := ⟨x, hxT⟩)
    (fun i => by
      obtain ⟨γ, hγ, hγc⟩ := hc _ i.1.2
      refine ⟨fun z => ⟨γ z, i.2 (hγc ▸ mem_range_self z)⟩, hγ.codRestrict _ _, ?_⟩
      ext y
      simp only [mem_range, c, mem_preimage, ← hγc, Subtype.ext_iff])
    (fun i y hy => (hp y).2 (disjoint_left.1 (hb _ i.1.2) hy))
    (fun i k hik => (hd i.1.2 k.1.2 fun e => hik (Subtype.ext (Subtype.ext e))).preimage _)
    (hcc ▸ hx)
  -- its piece is the piece of the whole surface
  have himg : Subtype.val '' connectedComponentIn (⋃ i, c i)ᶜ (⟨x, hxT⟩ : T) =
      connectedComponentIn (⋃₀ C)ᶜ x := by
    rw [hcc]
    refine subset_antisymm ?_ ?_
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨⟨x, hxT⟩, mem_connectedComponentIn hx, rfl⟩ ?_
      exact image_subset_iff.2 (connectedComponentIn_subset _ _)
    · have hA := hsub isPreconnected_connectedComponentIn x (mem_connectedComponentIn hx) hxT
      have hval : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn (⋃₀ C)ᶜ x : Set T) =
          connectedComponentIn (⋃₀ C)ᶜ x :=
        (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hA)
      refine hval.symm.subset.trans (image_mono ?_)
      exact (IsInducing.subtypeVal.isPreconnected_image.1
        (hval.symm ▸ isPreconnected_connectedComponentIn)).subset_connectedComponentIn
          (mem_connectedComponentIn hx) (preimage_mono (connectedComponentIn_subset _ _))
  exact ⟨h, b, m, ht.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr himg))⟩

/-- **Cut systems and genus.**  A finite family of disjoint simple closed curves in the interior of
an e-surface is a cut system exactly when each piece of the surface off the curves has genus zero:
it is a sphere without some open discs and without some points, which are its ends at the
curves. -/
theorem isCutSystem_iff_isOfType (X : ESurface I S) :
    X.IsCutSystem C ↔ C.Finite ∧ (∀ c ∈ C, IsSimpleClosedCurve c) ∧
      (∀ c ∈ C, Disjoint c (I.boundary S)) ∧ C.Pairwise Disjoint ∧
      ∀ x ∈ (⋃₀ C)ᶜ, ∃ b m, IsOfType ↥(connectedComponentIn (⋃₀ C)ᶜ x) 0 b m := by
  constructor
  · rintro ⟨hf, hc, hb, hd, hp⟩
    refine ⟨hf, hc, hb, hd, fun x hx => ?_⟩
    obtain ⟨h, b, m, ht⟩ := exists_isOfType_piece X hf hc hb hd hx
    obtain rfl := (exists_isEmbedding_sphere_iff_eq_zero ht).1 (hp x hx)
    exact ⟨b, m, ht⟩
  · rintro ⟨hf, hc, hb, hd, hp⟩
    refine ⟨hf, hc, hb, hd, fun x hx => ?_⟩
    obtain ⟨b, m, ht⟩ := hp x hx
    exact ht.exists_isEmbedding_sphere

end FurtherNotions.CutComplex
