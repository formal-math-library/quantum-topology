import Canon.Knot.SeifertSurface
import Canon.Lemmas.Links.Proofs.Manifold3.EmbeddedSeifertSurface
import Canon.Lemmas.Manifold.Orientation.OnSets

/-!
# Seifert surfaces of links as embedded surfaces with boundary

A Seifert surface of a link is a subset of the ambient manifold for `Knot.Link.IsSeifertSurface`:
charts of the manifold flatten it onto a plane off the link and onto a half-plane along the link,
and each of its components is of the type of a compact orientable surface with boundary.  The
theorem of this file says that these subsets are the images of the smooth embeddings of compact
oriented surfaces with boundary, possibly disconnected, whose boundary goes onto the link and which
have no closed component.

## Main results

* `Manifold.nonempty_orientation_of_connectedComponent`: a manifold is orientable if its connected
  components are.
* `Published.Links.SeifertSurface.link_isSeifertSurface_iff`: the Seifert surfaces of a link are the
  images of the embedded compact oriented surfaces without closed components bounded by it.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

/-- A manifold is orientable if its connected components are. -/
theorem Manifold.nonempty_orientation_of_connectedComponent {E H : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LocallyConnectedSpace M]
    (h : ∀ x : M, Nonempty (Orientation I (⟨connectedComponent x, isOpen_connectedComponent⟩ :
      Opens M))) : Nonempty (Orientation I M) := by
  choose f hf using fun x : M => exists_orientsOn _ (h x).some
  let r : M → M := fun x => (Quotient.mk (connectedComponentSetoid M) x).out
  have hr : ∀ x, connectedComponent (r x) = connectedComponent x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (connectedComponentSetoid M) x))
  refine ⟨⟨fun x => f (r x) x, fun x₀ => ?_⟩⟩
  have hx₀ : x₀ ∈ connectedComponent (r x₀) := hr x₀ ▸ mem_connectedComponent
  filter_upwards [hf (r x₀) x₀ hx₀, isOpen_connectedComponent.mem_nhds
    (mem_connectedComponent (x := x₀))] with x ⟨A, hA, hAf⟩ hx
  have e : r x = r x₀ := congrArg Quotient.out (Quotient.sound (connectedComponent_eq hx).symm)
  exact ⟨A, hA, by rw [e]; exact hAf⟩

namespace Published.Links.SeifertSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A surface of finite type has boundary circles exactly when it has boundary points. -/
theorem boundary_nonempty_iff {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] (U : Opens F) {g n p : ℕ}
    (h : Surface.IsOfType U g n p) : ((𝓡∂ 2).boundary U).Nonempty ↔ 0 < n := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨u⟩⟩ := h
  have hT : T2Space (Surface.standard g) := inferInstance
  have key := @Surface.forall_isPlanarAt_iff_of_homeomorph (Surface.standard g) _ hT _ D P _ _
    (Surface.StandardModel.exists_chart g) (fun j => (hD j).continuous) (fun j => (hD j).injective)
    hdisj P.finite_toSet hDP u
  rw [nonempty_iff_ne_empty, Ne, Surface.boundary_eq_empty_iff (𝓡∂ 2) finrank_euclideanSpace_fin,
    key, pos_iff_ne_zero]

/-- **Seifert surfaces of links are embedded surfaces.**  The Seifert surfaces of a link are the
images of the smoothly embedded compact oriented surfaces whose boundary goes onto the link and each
of whose components has non-empty boundary. -/
theorem link_isSeifertSurface_iff {n : ℕ} {L : Knot.Link (𝓡 3) M n} {S : Set M} :
    L.IsSeifertSurface S ↔
      ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
        (_ : IsManifold (𝓡∂ 2) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
        (_ : Manifold.Orientation (𝓡∂ 2) F) (f : F → M),
        IsEmbedding f ∧ ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f ∧
          (∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x)) ∧
          range f = S ∧ f '' (𝓡∂ 2).boundary F = L.carrier ∧
          ∀ x : F, (connectedComponent x ∩ (𝓡∂ 2).boundary F).Nonempty := by
  constructor
  · rintro ⟨hc, hS, hC, hT⟩
    obtain ⟨_, _, hval, hinj, hbd⟩ := exists_smoothStructure hS hC
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
    have hT' : ∀ x : S, ∃ g b : ℕ, 0 < b ∧ Surface.IsOfType (connectedComponent x) g b 0 :=
      fun x => by
        obtain ⟨g, b, hb, h⟩ := hT x x.2
        exact ⟨g, b, hb, h.of_homeomorph ((Homeomorph.setCongr
          (connectedComponentIn_eq_image x.2)).trans
            (IsEmbedding.subtypeVal.homeomorphImage _).symm)⟩
    have hT2 : T2Space S := ⟨fun x y hxy => by
      by_cases hy : y ∈ connectedComponent x
      · obtain ⟨g, b, -, h⟩ := hT' x
        have := h.t2Space
        obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation
          (x := (⟨x, mem_connectedComponent⟩ : connectedComponent x)) (y := ⟨y, hy⟩)
          fun h => hxy (congrArg Subtype.val h)
        exact ⟨_, _, isOpen_connectedComponent.isOpenMap_subtype_val u hu,
          isOpen_connectedComponent.isOpenMap_subtype_val v hv, mem_image_of_mem _ hxu,
          mem_image_of_mem _ hyv, (disjoint_image_iff Subtype.val_injective).2 huv⟩
      · exact ⟨_, _, isOpen_connectedComponent, isClosed_connectedComponent.isOpen_compl,
          mem_connectedComponent, hy, disjoint_compl_right⟩⟩
    obtain ⟨o⟩ : Nonempty (Manifold.Orientation (𝓡∂ 2) S) :=
      Manifold.nonempty_orientation_of_connectedComponent fun x => by
        obtain ⟨g, b, -, h⟩ := hT' x
        exact Surface.IsOfType.isOrientable (F := (⟨connectedComponent x,
          isOpen_connectedComponent⟩ : Opens S)) h
    refine ⟨S, inferInstance, inferInstance, inferInstance, hT2, isCompact_iff_compactSpace.1 hc, o,
      Subtype.val, IsEmbedding.subtypeVal, hval, hinj, Subtype.range_coe, ?_, fun x => ?_⟩
    · refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (hbd x).1 hx
      · exact ⟨⟨y, (hC y hy).mem hy⟩, (hbd _).2 hy, rfl⟩
    · obtain ⟨g, b, hb, h⟩ := hT' x
      obtain ⟨z, hz⟩ := (boundary_nonempty_iff (⟨connectedComponent x, isOpen_connectedComponent⟩ :
        Opens S) h).2 hb
      exact ⟨z, z.2, hz⟩
  · rintro ⟨F, _, _, _, _, _, o, f, hf, hfs, hinj, rfl, hb, hcomp⟩
    refine ⟨isCompact_range hf.continuous, ?_, fun p hp => ?_, ?_⟩
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      exact isSurfaceAt_range hf hfs (hinj x) (hb ▸ hx)
    · obtain ⟨x, -, rfl⟩ := hb.ge hp
      exact hb ▸ isSurfaceWithEdgeAt_range hf hfs (hinj x)
    · rintro _ ⟨x, rfl⟩
      have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
      let U : Opens F := ⟨connectedComponent x, isOpen_connectedComponent⟩
      have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
      have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
      obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation (o.restrictOpens U)
      refine ⟨g, _, ?_, hg.of_homeomorph ?_⟩
      · obtain ⟨y, hy, hyb⟩ := hcomp x
        exact (boundary_nonempty_iff U hg).1 ⟨⟨y, hy⟩, hyb⟩
      · refine (hf.homeomorphImage _).trans (Homeomorph.setCongr (Subset.antisymm ?_ ?_))
        · exact (isPreconnected_connectedComponent.image f
            hf.continuous.continuousOn).subset_connectedComponentIn
              (mem_image_of_mem f mem_connectedComponent) (image_subset_range f _)
        · have e := image_preimage_eq_of_subset (connectedComponentIn_subset (range f) (f x))
          rw [← e]
          exact image_mono ((hf.isInducing.isPreconnected_image.1
            (e.symm ▸ isPreconnected_connectedComponentIn)).subset_connectedComponent
              (mem_connectedComponentIn (mem_range_self x)))

end Published.Links.SeifertSurface
