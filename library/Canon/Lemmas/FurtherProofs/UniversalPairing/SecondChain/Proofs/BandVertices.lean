/-
The pieces of a cut manifold describe the vertices of the tree of the cut.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BandTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Frontier
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VertexTypes
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Ends

/-!
# The pieces of a cut and the edges at their vertices

A manifold is cut along a collared surface, and a space is embedded onto a piece.  It is a model of
the vertex of this piece: its fundamental group is the stabiliser, and the edges at the vertex are
the pieces of its universal cover over the ends of the collar.  So the stabilisers of the edges are
the subgroups of these ends.

## Main results

* `UniversalPairing.exists_isVertexModel`: the model of a vertex.
* `UniversalPairing.edgeSubgroups_eq_arcSubgroups`: the stabilisers of the edges at a vertex.
-/

open Function Set Topology MulAction NormalSurfaces.TorusUniqueness LowDimensionalTopology.Chambers
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

/-- The stabilisers of the edges in a model of a vertex. -/
theorem IsVertexModel.edgeSubgroups_eq {G Γ E V : Type} [Group G] [Group Γ] [MulAction G E]
    [MulAction Γ V] {T : SimpleGraph V} {v : V} {f : G →* Γ} {ε : E → V}
    (h : IsVertexModel T v f ε) : edgeSubgroups T f v = range (stabilizer G : E → Subgroup G) := by
  ext F
  constructor
  · rintro ⟨w, hw, hF⟩
    obtain ⟨e, rfl⟩ := h.adj_iff.1 hw
    exact ⟨e, Subgroup.map_injective h.injective ((h.map_stabilizer_edge e).trans hF.symm)⟩
  · rintro ⟨e, rfl⟩
    exact ⟨ε e, h.adj e, h.map_stabilizer_edge e⟩

/-- The stabilisers of the pieces over a set are the subgroups that belong to the set. -/
theorem range_stabilizer_piece {M : Type} [TopologicalSpace M] (W : Set M) (x₀ : M) :
    range (stabilizer (FundamentalGroup M x₀) : Piece x₀ W → Subgroup _) =
      arcSubgroups (inclusionMap W) x₀ := by
  have key : ∀ {x} (hx : x ∈ W) (γ : Path x₀ x), stabilizer _ (Piece.of hx (qmk γ)) =
      (peripheral (inclusionMap W) (s := ⟨x, hx⟩) γ).range := fun hx γ =>
    (range_peripheral_eq_stabilizer Subset.rfl (fun _ _ h => h) hx γ).symm
  ext F
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨x, hx, q, rfl⟩ := e.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact ⟨⟨x, hx⟩, γ, key hx γ⟩
  · rintro ⟨x, γ, rfl⟩
    exact ⟨Piece.of x.2 (qmk γ), key x.2 γ⟩

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {C : TwoSidedCut M} {x₀ : M} {f : C(N, M)} {y : N}
  (hloc : ∀ x : M, ∃ U ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ U → l.Homotopic (.refl a))
  (hf : IsEmbedding f) (hy : f y ∈ cutSet C.collar) (hP : range f = piece C (f y))
  (hinj : ∀ a, Injective (FundamentalGroup.map f a)) (γ : Path x₀ (f y))
include hloc hf hP hinj

/-- **The model of a vertex** given by an embedding onto a piece. -/
theorem exists_isVertexModel :
    ∃ ε : Piece y (f ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1})) → Piece x₀ C.surfaceᶜ,
      IsVertexModel (C.graph x₀) (Piece.of (cutSet_subset_compl C hy) (qmk γ)) (peripheral f γ)
        ε := by
  let e : N ≃ₜ ↥(piece C (f y)) := hf.toHomeomorph.trans (Homeomorph.setCongr hP)
  let val : C(↥(piece C (f y)), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap : ∀ z g, FundamentalGroup.map f z g =
      FundamentalGroup.map val (e z) (FundamentalGroup.map (e : C(N, ↥(piece C (f y)))) z g) :=
    fun z g => Canon.fundamentalGroup_map_comp_apply val (e : C(N, ↥(piece C (f y)))) z g
  have hinj' : Canon.IsPi1Injective (piece C (f y)) := fun z => by
    obtain ⟨z, rfl⟩ := e.surjective z
    intro g k hgk
    obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e z).2 g
    obtain ⟨k, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e z).2 k
    exact congrArg _ (hinj z ((hmap z g).trans (hgk.trans (hmap z k).symm)))
  obtain ⟨F, hadj, hF, hsurj, hsmul⟩ := exists_endPlanes hy hloc hinj' γ
  have hE : MapsTo (e : C(N, ↥(piece C (f y)))) (f ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}))
      (pieceEnds C (f y)) := fun _ h => h
  let π : Piece y _ → Piece (e y) (pieceEnds C (f y)) :=
    pieceMap (e : C(N, ↥(piece C (f y)))) (Path.refl (e y)) hE
  have hhom : ∀ g, pieceHom hy γ (peripheral (e : C(N, ↥(piece C (f y)))) (s := y)
      (Path.refl (e y)) g) = peripheral f γ g := fun g => by
    have h1 : peripheral (e : C(N, ↥(piece C (f y)))) (s := y) (Path.refl (e y)) =
        FundamentalGroup.map (e : C(N, ↥(piece C (f y)))) y :=
      MonoidHom.ext fun g => DFunLike.congr_fun (congrArg MulEquiv.symm
        (mulEquivOfPath_refl (e y))) _
    rw [h1]
    exact congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (hmap y g).symm
  have hinjπ : Injective π := pieceMap_injective _ e.isEmbedding
    (fun a => (FundamentalGroup.map_homeomorph_bijective e a).1) hE (fun _ h => h)
    fun {_ _ η ζ} _ _ _ hζ h => ⟨ζ, fun t => ⟨e.surjective _, hζ t⟩, h.symm⟩
  refine ⟨F ∘ π, (peripheral_injective_iff f γ).2 (hinj y), ?_, hF.comp hinjπ,
    fun {a} => ⟨fun h => ?_, ?_⟩, fun g w => ?_⟩
  · rw [← range_pieceHom hy]
    refine Subgroup.ext fun g => ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, hhom g⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e y).2 g
      exact ⟨g, congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm (hmap y g)⟩
  · obtain ⟨w, rfl⟩ := hsurj a h
    obtain ⟨z, hz, q, rfl⟩ := w.exists_of
    obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨η, rfl⟩ := exists_map_path_eq (f := (e : C(N, ↥(piece C (f y))))) e.isEmbedding η
      fun t => e.surjective _
    refine ⟨Piece.of hz (qmk η), congrArg F ?_⟩
    exact congrArg (Piece.of hz) (Path.Homotopic.Quotient.refl_trans _)
  · rintro ⟨w, rfl⟩
    exact hadj _
  · exact (congrArg F (pieceMap_smul _ _ hE g w)).trans ((hsmul _ _).trans
      (congrArg (· • F (π w)) (hhom g)))

/-- **The stabilisers of the edges at the vertex of a piece** are the subgroups of its ends. -/
theorem edgeSubgroups_eq_arcSubgroups :
    edgeSubgroups (C.graph x₀) (peripheral f γ) (Piece.of (cutSet_subset_compl C hy) (qmk γ)) =
      arcSubgroups (inclusionMap (f ⁻¹' (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}))) y := by
  obtain ⟨ε, hε⟩ := exists_isVertexModel hloc hf hy hP hinj γ
  rw [hε.edgeSubgroups_eq, range_stabilizer_piece]

end UniversalPairing
