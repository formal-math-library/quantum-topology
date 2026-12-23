/-
The tree of the tori at free pieces in a union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.CutEdges
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.UnionTorsion
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.ClassVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FreeClass
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.TwoTrees
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.UnionPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.VisibleClass
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.AllKinds

/-!
# The tree of the tori at free pieces

Let a closed three-manifold be the union of `A` and `B`, and cut `A` along a least family of tori.
A Seifert piece of `A` is free if no power of its fibre is freely homotopic into the boundary.  The
union is cut along the tori at free pieces.  Then the free pieces are vertices of fibre classes, and
every torus is at a free piece.  So the tori are boundary flats of the groups at both sides.

## Main results

* `UniversalPairing.isPieceVertex_of_free`: the tree of the tori at free pieces.
* `UniversalPairing.isClassVertex_of_free`: the free pieces.
* `UniversalPairing.exists_isFibreVertex_of_adj`: the neighbours of the piece that contains `B`.
-/

noncomputable section

open Function Set Topology MulAction BordismB FieldTheoryResults.UniversalPairing
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open NormalSurfaces NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers

namespace UniversalPairing

section Model

variable {G X Γ E V V' : Type} [Group G] [Group X] [Group Γ] [MulAction G E] [MulAction X V]
  [MulAction Γ V'] {T : SimpleGraph V} {T' : SimpleGraph V'} {v : V} {v' : V'} {t : X} {φ : G →* X}
  {f : X →* Γ} {ε : E → V} {ε' : E → V'} (hv : IsSeifertVertex T v t)
  (h : IsVertexModel T v φ ε) (h' : IsVertexModel T' v' (f.comp φ) ε') (hf : Injective f)
include h h'

/-- The group of the vertex. -/
theorem IsVertexModel.map_stabilizer_eq : (stabilizer X v).map f = stabilizer Γ v' := by
  rw [← h.range_eq, ← h'.range_eq, MonoidHom.range_comp]

/-- The groups of the edges. -/
theorem IsVertexModel.map_stabilizer_inf_eq (e : E) :
    (stabilizer X v ⊓ stabilizer X (ε e)).map f = stabilizer Γ v' ⊓ stabilizer Γ (ε' e) := by
  rw [← h.map_stabilizer_edge, ← h'.map_stabilizer_edge, Subgroup.map_map]

include hv hf

/-- **The vertex of a fibre class**, if it has a model in common with a Seifert vertex. -/
theorem IsSeifertVertex.isFibreVertex_of_isVertexModel
    (ht : stabilizer Γ (PowerClass.mk (f t)) ≤ stabilizer Γ v') : IsFibreVertex T' v' (.mk (f t)) :=
  hv.isFibreVertex hf (h.map_stabilizer_eq h') ht (δ := extend ε' ε fun _ => v) (fun a ha => by
      obtain ⟨e, rfl⟩ := h'.adj_iff.1 ha
      rw [h'.injective_edge.extend_apply]
      exact ⟨h.adj e, h.map_stabilizer_inf_eq h' e⟩) fun a ha b hb hab => by
    obtain ⟨e, rfl⟩ := h'.adj_iff.1 ha
    obtain ⟨e', rfl⟩ := h'.adj_iff.1 hb
    rw [h'.injective_edge.extend_apply, h'.injective_edge.extend_apply] at hab
    rw [h.injective_edge hab]

/-- **The vertex of a fibre class in the first tree**, if its vertex in the second one has a model
in common with it. -/
theorem IsPieceVertex.isClassVertex_of_isVertexModel (hT : IsPieceVertex Γ T' v') :
    IsClassVertex T v f (.mk (f t)) :=
  hT.isClassVertex hf hv (h.map_stabilizer_eq h') fun F => by
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨e, rfl⟩ := h.adj_iff.1 ha
      exact ⟨_, h'.adj e, (h.map_stabilizer_inf_eq h' e).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨e, rfl⟩ := h'.adj_iff.1 ha
      exact ⟨_, h.adj e, h.map_stabilizer_inf_eq h' e⟩

end Model

namespace IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  (h : IsTorusSide C g)

variable [ConnectedSpace A.carrier] [Nonempty S.carrier] {x : A.carrier} (hx : x ∈ cutSet C.collar)
include h hx

/-- The pieces of a least cut. -/
theorem isTorusPiece : IsTorusPiece C x :=
  have := secondCountableTopology_carrier A
  h.isLeastCut.isTorusPiece ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective nonempty_boundary hx

/-- The pieces are path connected. -/
theorem exists_path_piece {z : A.carrier} (hz : z ∈ piece C x) :
    ∃ η : Path x z, ∀ t, η t ∈ piece C x := by
  have hP := h.isTorusPiece hx
  have := hP.connectedSpace
  have := hP.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(piece C x) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact ⟨(PathConnectedSpace.somePath (pieceBase hx) ⟨z, hz⟩).map continuous_subtype_val,
    fun t => Subtype.prop _⟩

/-- The vertex of a piece is an end of every edge over the ends of the collar in the piece. -/
theorem exists_side_eq (γ : Path a x) {s : C.surface} {t : ℝ} (ht : t ≠ 0)
    (hs : C.collar (s, t) ∈ piece C x) : ∃ p : Path.Homotopic.Quotient a (s : A.carrier),
    Piece.of (cutSet_subset_compl C hx) (qmk γ) = C.side ht (Piece.of s.2 p) := by
  obtain ⟨η, hη⟩ := h.exists_path_piece hx hs
  refine ⟨(qmk (γ.trans η)).trans (C.out s t).symm, ?_⟩
  refine Eq.trans ?_ (C.side_edgeAt ht ht (mul_self_pos.2 ht) (qmk (γ.trans η))).symm
  exact (Piece.of_trans _ _ _ _ fun r => cutSet_subset_compl C
    (connectedComponentIn_subset _ _ (hη r))).symm

variable {γ : Path a x} (hv : .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) ∈ h.freeVertices)
include hv

/-- **The pieces of the free vertices** do not meet the boundary. -/
theorem disjoint_piece : Disjoint (piece C x) (range (boundaryInclusion A)) := by
  refine disjoint_left.2 ?_
  rintro _ hz ⟨p, rfl⟩
  obtain ⟨η, hη⟩ := h.exists_path_piece hx hz
  have hp := cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem p)
  have h1 : Piece.of (cutSet_subset_compl C hx) (qmk γ) = Piece.of hp (qmk (γ.trans η)) :=
    (Piece.of_trans _ _ _ _ fun r => cutSet_subset_compl C
      (connectedComponentIn_subset _ _ (hη r))).symm
  obtain ⟨t, ht, hfree⟩ := hv
  by_cases hpt : boundaryInclusion A p ∈ torusBoundary A.carrier
  · have hsub : torusBoundary A.carrier ⊆ range (boundaryInclusion A) := fun y hy =>
      (range_boundaryMap A).superset hy.1
    have hadj : h.tree.Adj (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)))
        (.inr (Piece.of hpt (qmk (γ.trans η)))) := h1.symm
    have h2 := Sum.inr_injective (ht.smul_eq_of_adj hadj)
    exact hfree (Piece.ofSubset hsub (Piece.of hpt (qmk (γ.trans η))))
      ⟨t, (Piece.ofSubset_smul hsub t _).symm.trans (congrArg (Piece.ofSubset hsub) h2), rfl⟩
  · have h2 := h.boundaryVertex_mem hp (γ.trans η)
    rw [boundaryVertex_of_notMem _ hpt, ← h1] at h2
    exact ht.smul_ne h.isTorusTree (h.isCuspVertex h2) 1 (one_smul _ _)

end IsTorusSide

section Union

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  {C : TwoSidedCut A.carrier} {p₀ : A.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path p₀ (boundaryInclusion A (Quotient.out k))}
  (hA : IsTorusSide C g) {N : Set A.carrier}
  {hN : N ⊆ C.surface} {hN' : IsClopen (Subtype.val ⁻¹' N : Set C.surface)}
  (hfree : ∀ {y : A.carrier} (hy : y ∈ C.surface) (p : Path.Homotopic.Quotient p₀ y), y ∈ N ↔
    .inl (C.minus (Piece.of hy p)) ∈ hA.freeVertices ∨
      .inl (C.plus (Piece.of hy p)) ∈ hA.freeVertices)
  {R : TopBandFamily A.carrier} (hR : R.cut = cutSet (subCut C hN hN').collar)
  (hends : R.ends = (subCut C hN hN').collar '' {p | p.2 = 1 ∨ p.2 = -1})
  (hi : ∀ p, Injective (FundamentalGroup.map (unionLeft h) p))
  [ConnectedSpace A.carrier] [Nonempty S.carrier] [ConnectedSpace X.carrier] {x₀ : X.carrier}

omit [ConnectedSpace X.carrier] in
include hfree in
/-- All tori of a free piece are cut. -/
theorem mem_of_collar_mem_piece {x : A.carrier} (hx : x ∈ cutSet C.collar) {γ : Path p₀ x}
    (hv : .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) ∈ hA.freeVertices) (s : C.surface)
    (t : ℝ) (ht : t = 1 ∨ t = -1) (hs : C.collar (s, t) ∈ piece C x) : (s : A.carrier) ∈ N := by
  obtain ⟨p, hp⟩ := hA.exists_side_eq hx γ
    (show t ≠ 0 by rcases ht with rfl | rfl <;> norm_num) hs
  rw [hp] at hv
  rw [hfree s.2 p]
  rcases ht with rfl | rfl
  exacts [.inr hv, .inl hv]

include hfree hR hends in
/-- **A common model** of a free vertex and of its vertex in the tree of the union. -/
theorem exists_isVertexModel_of_free {x : A.carrier} (hx : x ∈ cutSet C.collar) {γ : Path p₀ x}
    (hv : .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) ∈ hA.freeVertices)
    (κ : Path x₀ (unionLeft h x))
    (hx' : unionLeft h x ∈ (bandCut (unionBands h R hi)).surfaceᶜ) :
    ∃ (ε : Piece (pieceBase hx) (pieceEnds C x) →
        Piece p₀ C.surfaceᶜ ⊕ Piece p₀ (torusBoundary A.carrier))
      (ε' : Piece (pieceBase hx) (pieceEnds C x) →
        Piece x₀ (bandCut (unionBands h R hi)).surfaceᶜ),
      IsVertexModel hA.tree (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) (pieceHom hx γ) ε ∧
      IsVertexModel ((bandCut (unionBands h R hi)).graph x₀) (Piece.of hx' (qmk κ))
        ((peripheral (unionLeft h) (κ.trans (γ.map (unionLeft h).continuous).symm)).comp
          (pieceHom hx γ)) ε' := by
  have hbd := hA.disjoint_piece hx hv
  obtain ⟨ε, ε', hε, hε'⟩ := exists_isVertexModel_unionBands h hi hR hx hbd
    (mem_of_collar_mem_piece hA hfree hx hv) hends (hA.isTorusPiece hx).isPi1Injective γ κ hx'
  refine ⟨_, ε', ⟨hε.injective, hε.range_eq.trans ?_, Sum.inl_injective.comp hε.injective_edge,
    fun {w} => ?_, fun g e => congrArg Sum.inl (hε.smul_edge g e)⟩, hε'⟩
  · exact Subgroup.ext fun g => Sum.inl_injective.eq_iff.symm
  · rcases w with w | w
    · exact hε.adj_iff.trans (by simp)
    · refine ⟨fun hw => ?_, fun ⟨e, he⟩ => (Sum.inl_ne_inr he).elim⟩
      obtain ⟨y, hy, q, rfl⟩ := w.exists_of
      obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 (Eq.symm hw)
      have hyb := (range_boundaryMap A).superset hy.1
      obtain ⟨p, rfl⟩ := id hyb
      obtain ⟨η', hη', -⟩ := exists_pushed C η hη hx (hA.isLeastCut.boundaryInclusion_mem p)
      have h1 := LowDimensionalTopology.Chambers.mem_piece_of_path (mem_connectedComponentIn hx) η' hη' 1
      rw [η'.target] at h1
      exact (disjoint_left.1 hbd h1 hyb).elim

variable (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))

include hfree hR hends hSB in
/-- **The vertices of free pieces** are vertices of fibre classes. -/
theorem isFibreVertex_of_free {x : A.carrier} (hx : x ∈ cutSet C.collar) {γ : Path p₀ x}
    (hv : .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) ∈ hA.freeVertices)
    {t : FundamentalGroup A.carrier p₀}
    (ht : IsSeifertVertex hA.tree (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) t)
    (κ : Path x₀ (unionLeft h x))
    (hx' : unionLeft h x ∈ (bandCut (unionBands h R hi)).surfaceᶜ) :
    IsFibreVertex ((bandCut (unionBands h R hi)).graph x₀) (Piece.of hx' (qmk κ))
      (.mk (peripheral (unionLeft h) (κ.trans (γ.map (unionLeft h).continuous).symm) t)) := by
  obtain ⟨ε, ε', hε, hε'⟩ := exists_isVertexModel_of_free h hA hfree hR hends hi hx hv κ hx'
  refine ht.isFibreVertex_of_isVertexModel hε hε' ((peripheral_injective_iff _ _).2 (hi _)) ?_
  obtain ⟨t', ht', hmeet⟩ := hv
  rw [← ht.mk_eq ht'] at hmeet
  rw [← hε.map_stabilizer_eq hε', ← hA.stabilizer_mk ht]
  exact (stabilizer_map_unionLeft h hA.injective_map hSB _ hmeet).le

omit [ConnectedSpace A.carrier] [Nonempty S.carrier] [ConnectedSpace X.carrier] in
/-- What is taken out of a union along bands lies in the part. -/
theorem compl_cut_unionBands : (unionBands h R hi).cutᶜ = i '' R.cutᶜ := by
  obtain ⟨-, -, -, -, hii, -, hcov, -⟩ := id h
  rw [cut_unionBands]
  ext x
  constructor
  · intro hx
    rcases (hcov ▸ mem_univ x : x ∈ range i ∪ range j) with ⟨p, rfl⟩ | hj
    exacts [⟨p, fun hp => hx (.inl ⟨p, hp, rfl⟩), rfl⟩, (hx (.inr hj)).elim]
  · rintro ⟨p, hp, rfl⟩ (⟨q, hq, e⟩ | hj)
    · exact hp (hii e ▸ hq)
    · obtain ⟨s, rfl⟩ := (unionLeft_mem_range h).1 hj
      exact hp (boundaryInclusion_mem_cut A R s)

omit [Nonempty S.carrier] in
include hfree hR in
/-- **The edges at free pieces**: every edge of the tree of the union is the image of an edge at a
free vertex. -/
theorem exists_adj_of_adj {v w : Piece x₀ (bandCut (unionBands h R hi)).surfaceᶜ}
    (hvw : ((bandCut (unionBands h R hi)).graph x₀).Adj v w) :
    ∃ (x y : A.carrier) (hx : x ∈ cutSet C.collar) (hy : y ∈ cutSet C.collar) (γ : Path p₀ x)
      (δ : Path p₀ y) (κ : Path x₀ (unionLeft h p₀))
      (hx' : unionLeft h x ∈ (bandCut (unionBands h R hi)).surfaceᶜ)
      (hy' : unionLeft h y ∈ (bandCut (unionBands h R hi)).surfaceᶜ),
      (C.graph p₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ))
        (Piece.of (cutSet_subset_compl C hy) (qmk δ)) ∧
      .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) ∈ hA.freeVertices ∧
      (v = Piece.of hx' (qmk (κ.trans (γ.map (unionLeft h).continuous))) ∧
          w = Piece.of hy' (qmk (κ.trans (δ.map (unionLeft h).continuous))) ∨
        w = Piece.of hx' (qmk (κ.trans (γ.map (unionLeft h).continuous))) ∧
          v = Piece.of hy' (qmk (κ.trans (δ.map (unionLeft h).continuous)))) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := secondCountableTopology_carrier A
  have hlocA := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := A.carrier)
  have hlocX := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)
  obtain ⟨⟨y, hy⟩, q, h₁, h₂, hq⟩ := exists_ends_of_adj (D := subCut C hN hN')
    (isClosedEmbedding_unionLeft h).isEmbedding (by
      rw [cutSet_bandCut, compl_cut_unionBands, hR]
      rfl) hlocX hvw
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let π : Path p₀ y := PathConnectedSpace.somePath p₀ y
  let κ : Path x₀ (unionLeft h p₀) := q.trans (π.map (unionLeft h).continuous).symm
  let o (τ : ℝ) : Path y (C.collar (⟨y, hN hy⟩, τ)) :=
    (C.fibrePath ⟨y, hN hy⟩ 0 τ).cast (C.collar_zero ⟨y, hN hy⟩).symm rfl
  let γ (τ : ℝ) : Path p₀ (C.collar (⟨y, hN hy⟩, τ)) := π.trans (o τ)
  have hmem : ∀ {τ : ℝ}, τ = 1 ∨ τ = -1 → C.collar (⟨y, hN hy⟩, τ) ∈ cutSet C.collar := by
    rintro τ hτ ⟨p, hp, e⟩
    rw [C.isOpenEmbedding.injective e] at hp
    rcases hτ with rfl | rfl <;> simp at hp
  have hγ : ∀ τ, (qmk q).trans (((subCut C hN hN').out ⟨y, hy⟩ τ).map (unionLeft h)) =
      qmk (κ.trans ((γ τ).map (unionLeft h).continuous)) := fun τ => by
    have h1 : ((subCut C hN hN').out ⟨y, hy⟩ τ).map (unionLeft h) =
        qmk ((o τ).map (unionLeft h).continuous) := congrArg
      (fun p : Path.Homotopic.Quotient _ _ => p.map (unionLeft h)) (C.out_eq ⟨y, hN hy⟩ τ)
    have h2 : (γ τ).map (unionLeft h).continuous =
        (π.map (unionLeft h).continuous).trans ((o τ).map (unionLeft h).continuous) :=
      Path.map_trans _ _ _
    rw [h2]
    refine (congrArg (qmk q).trans h1).trans ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc _ _ (qmk (Path.map _ _)),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rfl
  rw [hγ, hγ] at hq
  have hadj := C.adj_ends hlocA (Piece.of (hN hy) (qmk π))
  rcases (hfree (hN hy) (qmk π)).1 hy with h3 | h3
  · exact ⟨_, _, hmem (.inr rfl), hmem (.inl rfl), γ (-1), γ 1, κ, h₁, h₂, hadj, h3,
      hq.imp id And.symm⟩
  · exact ⟨_, _, hmem (.inl rfl), hmem (.inr rfl), γ 1, γ (-1), κ, h₂, h₁, hadj.symm, h3,
      hq.symm.imp id And.symm⟩

omit [ConnectedSpace A.carrier] [Nonempty S.carrier] [ConnectedSpace X.carrier] in
include hR in
/-- The pieces of the part lie in the union cut along the bands. -/
theorem mem_cutSet_bandCut {z : A.carrier} (hz : z ∈ cutSet C.collar) :
    unionLeft h z ∈ cutSet (bandCut (unionBands h R hi)).collar := by
  rw [cutSet_bandCut, cut_unionBands, hR]
  refine .inl ⟨z, ?_, rfl⟩
  rintro ⟨⟨s, t⟩, ht, rfl⟩
  exact hz ⟨(⟨s, hN s.2⟩, t), ht, rfl⟩

/-- A path there and back can be left out. -/
theorem homotopic_trans_trans_symm {Y : Type*} [TopologicalSpace Y] {x y z : Y} (κ : Path x y)
    (γ : Path y z) : ((κ.trans γ).trans γ.symm).Homotopic κ := Path.Homotopic.Quotient.eq.1 (by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl])

include hfree hR hends in
/-- The group of the vertex behind a torus at a free piece is not contained in that of the piece. -/
theorem not_stabilizer_le_of_adj {x y : A.carrier} (hx : x ∈ cutSet C.collar)
    (hy : y ∈ cutSet C.collar) {γ : Path p₀ x} {δ : Path p₀ y} (κ : Path x₀ (unionLeft h p₀))
    (hx' : unionLeft h x ∈ (bandCut (unionBands h R hi)).surfaceᶜ)
    (hy' : unionLeft h y ∈ (bandCut (unionBands h R hi)).surfaceᶜ)
    (hadj : (C.graph p₀).Adj (Piece.of (cutSet_subset_compl C hx) (qmk γ))
      (Piece.of (cutSet_subset_compl C hy) (qmk δ)))
    (hv : .inl (Piece.of (cutSet_subset_compl C hx) (qmk γ)) ∈ hA.freeVertices) :
    ¬ stabilizer (FundamentalGroup X.carrier x₀)
          (Piece.of hy' (qmk (κ.trans (δ.map (unionLeft h).continuous)))) ≤
        stabilizer _ (Piece.of hx' (qmk (κ.trans (γ.map (unionLeft h).continuous)))) := by
  intro hle
  have := secondCountableTopology_carrier A
  obtain ⟨ε, ε', hε, hε'⟩ := exists_isVertexModel_of_free h hA hfree hR hends hi hx hv
    (κ.trans (γ.map (unionLeft h).continuous)) hx'
  obtain ⟨p, q, hpq⟩ := hA.isLeastCut.exists_not_commute ⟨A.orientation⟩ hA.isIrreducible
    hA.isPi1Injective IsTorusSide.nonempty_boundary hA.exists_not_commute hy
  have key : ∀ c, pieceHom hy δ c • Piece.of (cutSet_subset_compl C hx) (qmk γ) =
      Piece.of (cutSet_subset_compl C hx) (qmk γ) := fun c => by
    have h1 : peripheral (unionLeft h) κ (pieceHom hy δ c) ∈ stabilizer _
        (Piece.of hy' (qmk (κ.trans (δ.map (unionLeft h).continuous)))) := by
      obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
      refine (congrArg (· • Piece.of hy' _) (peripheral_peripheral (inclusionMap (piece C y))
        (unionLeft h) (s := pieceBase hy) κ δ (qmk η))).trans ?_
      exact (smul_of_eq_of_iff hy' hy' _ _ _).2 ⟨η.map ((unionLeft h).comp
        (inclusionMap (piece C y))).continuous, fun t => cutSet_subset_compl _
          (mem_cutSet_bandCut h hR hi (connectedComponentIn_subset _ _ (η t).2)), rfl⟩
    obtain ⟨c', hc'⟩ := hε'.range_eq.ge (hle h1)
    rw [peripheral_congr _ (homotopic_trans_trans_symm κ _)] at hc'
    rw [← (peripheral_injective_iff _ _).2 (hi _) hc']
    exact (range_pieceHom hx γ).le ⟨c', rfl⟩
  have hfix : ∀ c, pieceHom hy δ c • Piece.of (cutSet_subset_compl C hy) (qmk δ) =
      Piece.of (cutSet_subset_compl C hy) (qmk δ) := fun c =>
    (range_pieceHom hy δ).le ⟨c, rfl⟩
  exact hpq (((hA.isTorusTree.isCommutativeTree.commute (a := .inl _) (b := .inl _) hadj _ _
    (congrArg Sum.inl (key p)) (congrArg Sum.inl (hfix p)) (congrArg Sum.inl (key q))
    (congrArg Sum.inl (hfix q)))).of_map ((hA.isTorusPiece hy).pieceHom_injective hy δ))

include hfree hR hends hSB in
/-- **The tree of the tori at free pieces**: its edges are boundary flats at both ends. -/
theorem isPieceVertex_of_free (hB : Manifold3.IsIrreducible B.carrier) (hX : IsToral X)
    (v : Piece x₀ (bandCut (unionBands h R hi)).surfaceᶜ) :
    IsPieceVertex (FundamentalGroup X.carrier x₀) ((bandCut (unionBands h R hi)).graph x₀) v := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hA.infinite
  obtain ⟨V, _, Q, hQ, hV, hKK⟩ := hX.exists_isTorusTree x₀
  have hT := isTorusTree_bandCut (unionBands h R hi) (x₀ := x₀)
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)) fun g hg =>
      eq_one_of_isOfFinOrder_union h hA.isIrreducible hB hA.injective_map hSB p₀ hg
  refine hT.isPieceVertex hQ hV hKK (fun v w hvw => ?_) (fun v w c hc hvw hw => ?_) v
  · obtain ⟨x, y, hx, hy, γ, δ, κ, hx', hy', hadj, hv, h1⟩ :=
      exists_adj_of_adj h hA hfree hR hi hvw
    obtain ⟨t, ht, -⟩ := id hv
    have h2 := isFibreVertex_of_free h hA hfree hR hends hi hSB hx hv ht
      (κ.trans (γ.map (unionLeft h).continuous)) hx'
    rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl ⟨_, h2⟩, .inr ⟨_, h2⟩]
  · obtain ⟨x, y, hx, hy, γ, δ, κ, hx', hy', hadj, hv, h1⟩ :=
      exists_adj_of_adj h hA hfree hR hi hvw
    obtain ⟨t, ht, -⟩ := id hv
    have h2 := isFibreVertex_of_free h hA hfree hR hends hi hSB hx hv ht
      (κ.trans (γ.map (unionLeft h).continuous)) hx'
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact not_stabilizer_le_of_adj h hA hfree hR hends hi hx hy κ hx' hy' hadj hv
    · exact (hw _ h2).elim

include hfree hR hends hSB in
/-- **The free vertices are the vertices of fibre classes** of the union. -/
theorem isClassVertex_of_free (hB : Manifold3.IsIrreducible B.carrier) (hX : IsToral X)
    {v : Piece p₀ C.surfaceᶜ ⊕ Piece p₀ (torusBoundary A.carrier)} (hv : v ∈ hA.freeVertices)
    {t : FundamentalGroup A.carrier p₀} (ht : IsSeifertVertex hA.tree v t)
    (κ : Path x₀ (unionLeft h p₀)) :
    IsClassVertex hA.tree v (peripheral (unionLeft h) κ) (.mk (peripheral (unionLeft h) κ t)) := by
  have hi := (injective_map_union h hA.injective_map hSB).1
  obtain ⟨v, rfl⟩ := ht.exists_inl hA.isTorusTree
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  have hx' := cutSet_subset_compl _ (mem_cutSet_bandCut h hR hi hx)
  obtain ⟨ε, ε', hε, hε'⟩ := exists_isVertexModel_of_free h hA hfree hR hends hi hx hv
    (κ.trans (γ.map (unionLeft h).continuous)) hx'
  rw [peripheral_congr _ (homotopic_trans_trans_symm κ _)] at hε'
  exact (isPieceVertex_of_free h hA hfree hR hends hi hSB hB hX _).isClassVertex_of_isVertexModel ht
    hε hε' ((peripheral_injective_iff _ _).2 (hi _))

include hfree hR hends hSB in
/-- **The neighbours of the second part** are the vertices of fibre classes that have no member in
its group. -/
theorem exists_isFibreVertex_of_adj {q : B.carrier} (κ : Path x₀ (unionRight h q))
    (hq : unionRight h q ∈ (bandCut (unionBands h R hi)).surfaceᶜ)
    {w : Piece x₀ (bandCut (unionBands h R hi)).surfaceᶜ}
    (hw : ((bandCut (unionBands h R hi)).graph x₀).Adj (Piece.of hq (qmk κ)) w) :
    ∃ d : PowerClass (FundamentalGroup X.carrier x₀),
      IsFibreVertex ((bandCut (unionBands h R hi)).graph x₀) w d ∧
        ∀ {z : B.carrier} (δ : Path x₀ (unionRight h z)),
          ¬ d.Meets (peripheral (unionRight h) δ).range := by
  obtain ⟨x, y, hx, hy, γ, δ, κ', hx', hy', hadj, hv, h1⟩ :=
    exists_adj_of_adj h hA hfree hR hi hw
  obtain ⟨t, ht, hmeet⟩ := id hv
  have h2 := isFibreVertex_of_free h hA hfree hR hends hi hSB hx hv ht
    (κ'.trans (γ.map (unionLeft h).continuous)) hx'
  rcases h1 with ⟨h3, -⟩ | ⟨rfl, -⟩
  · obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 h3.symm
    have hxc := mem_cutSet_bandCut h hR hi hx
    have hqc : unionRight h q ∈ cutSet (bandCut (unionBands h R hi)).collar := by
      rw [cutSet_bandCut, cut_unionBands]
      exact .inr ⟨q, rfl⟩
    obtain ⟨η', hη', -⟩ := exists_pushed _ η hη hxc hqc
    have h4 := LowDimensionalTopology.Chambers.mem_piece_of_path (mem_connectedComponentIn hxc) η' hη' 1
    have hbd := hA.disjoint_piece hx hv
    rw [η'.target, piece_bandCut] at h4
    obtain ⟨z, hz, e⟩ := (piece_unionBands h hi hR hx hbd
      (mem_of_collar_mem_piece hA hfree hx hv)).subset h4
    exact (disjoint_left.1 hbd hz ((unionLeft_mem_range h).1 ⟨q, e.symm⟩)).elim
  · exact ⟨_, h2, fun δ => not_meets_unionRight h hA.injective_map hSB _ δ hmeet⟩

end Union

end UniversalPairing
