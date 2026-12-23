/-
The tree of tori of a part of a closed three-manifold, in a tree of the manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.TorusBands
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.UnionTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.AtoroidalPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Vertices
import Canon.Manifold3.TorusDecomposition.Proofs.Position.Neighbours

/-!
# The tree of tori of a part of a union

Let a closed three-manifold be the union of two manifolds `A` and `B` with the same boundary.  It is
cut along tori in `A` and along the tori of the boundary of `A`.  The tree of tori of `A` is mapped
to the tree of this cut, and every edge goes to the edge over the same torus.

## Main results

* `UniversalPairing.exists_boundaryPush`: a homotopy that pushes a manifold off its boundary.
* `UniversalPairing.of_trans_mem_sides`: paths that leave a surface at once.
* `UniversalPairing.exists_regions`: the map of the trees.
-/

noncomputable section

open BordismB Function NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold unitInterval

namespace UniversalPairing

section Short

variable {M : Type*} [TopologicalSpace M] {x₀ x y : M} {W : Set M}

/-- A path that enters a set at once reaches the same lift as a short part of it. -/
theorem exists_short_path (η : Path x y) (hη : ∀ t, t ≠ 0 → η t ∈ W) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ (z : M) (hz : z ∈ W) (ξ : Path x z), (∀ t, ξ t ∈ U) ∧ (∀ t, t ≠ 0 → ξ t ∈ W) ∧
      ∀ (hy : y ∈ W) (p : Quotient x₀ x),
        Piece.of hy (p.trans (qmk η)) = Piece.of hz (p.trans (qmk ξ)) := by
  have h0 : η ⁻¹' U ∈ 𝓝[≥] (0 : I) :=
    nhdsWithin_le_nhds (η.continuous.continuousAt.preimage_mem_nhds (η.source.symm ▸ hU))
  obtain ⟨u, hu, huU⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset (zero_lt_one (α := I))).1 h0
  obtain ⟨δ, hδ, hδu⟩ := exists_between hu.1
  let ξ : Path x (η δ) := (η.subpath 0 δ).cast η.source.symm rfl
  let ζ : Path (η δ) y := (η.subpath δ 1).cast rfl η.target.symm
  refine ⟨η δ, hη δ hδ.ne', ξ, fun t => ?_, fun t ht => hη _ fun h => ?_, fun hy p => ?_⟩
  · obtain ⟨r, hr, hrt⟩ := (η.range_subpath_of_le 0 δ hδ.le).subset (mem_range_self t)
    exact hrt ▸ huU ⟨hr.1, hr.2.trans_lt hδu⟩
  · have h1 : (t : ℝ) * δ = 0 := by simpa using congrArg Subtype.val h
    exact (mul_eq_zero.1 h1).elim (fun h => ht (Subtype.ext h)) fun h => hδ.ne' (Subtype.ext h)
  · have h1 : qmk η = (qmk ξ).trans (qmk ζ) := by
      rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      have := (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath η 0 δ 1⟩).pathCast
        η.source.symm η.target.symm
      rwa [Path.subpath_zero_one] at this
    rw [h1, ← Path.Homotopic.Quotient.trans_assoc]
    refine Piece.of_trans _ _ _ ζ fun t => ?_
    obtain ⟨r, hr, hrt⟩ := (η.range_subpath_of_le δ 1 le_top).subset (mem_range_self t)
    exact hrt ▸ hη r (hδ.trans_le hr.1).ne'

/-- The sides of a surface are reached on short paths that leave it at once. -/
theorem exists_short_fibre (C : TwoSidedCut M) (hx : x ∈ C.surface) {c : ℝ} (hc : c ≠ 0) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ (z : M) (hz : z ∈ C.surfaceᶜ) (ξ : Path x z), (∀ t, ξ t ∈ U) ∧
      (∀ t, t ≠ 0 → ξ t ∈ C.surfaceᶜ) ∧
        ∀ p : Quotient x₀ x, C.side hc (Piece.of hx p) = Piece.of hz (p.trans (qmk ξ)) := by
  let η : Path x (C.collar (⟨x, hx⟩, c)) :=
    (C.fibrePath ⟨x, hx⟩ 0 c).cast (C.collar_zero ⟨x, hx⟩).symm rfl
  have hη : ∀ t, t ≠ 0 → η t ∈ C.surfaceᶜ := fun t ht h => by
    have h1 : AffineMap.lineMap 0 c (t : ℝ) = 0 := C.collar_mem_surface_iff.1 h
    rw [AffineMap.lineMap_apply_ring', sub_zero, add_zero] at h1
    exact (mul_ne_zero (fun h => ht (Subtype.ext h)) hc) h1
  obtain ⟨z, hz, ξ, h1, h2, h3⟩ := exists_short_path (x₀ := x₀) η hη hU
  exact ⟨z, hz, ξ, h1, h2, fun p => by rw [C.side_of, C.out_eq]; exact h3 _ p⟩

/-- A path that leaves a surface at once ends on a side of the surface. -/
theorem of_trans_mem_sides (C : TwoSidedCut M) (hx : x ∈ C.surface) (hy : y ∈ C.surfaceᶜ)
    (η : Path x y) (hη : ∀ t, t ≠ 0 → η t ∈ C.surfaceᶜ) (p : Quotient x₀ x) :
    Piece.of hy (p.trans (qmk η)) ∈ s(C.minus (Piece.of hx p), C.plus (Piece.of hx p)) := by
  obtain ⟨z, hz, ξ, hξ, -, h⟩ := exists_short_path (x₀ := x₀) η hη
    (C.isOpenEmbedding.isOpen_range.mem_nhds (C.surface_subset_range hx))
  rw [h hy p]
  exact Sym2.mem_iff.2 (C.of_trans_eq_minus_or_plus hx hz ξ hξ p)

/-- The map of lifted pieces commutes with the actions. -/
theorem map_smul_piece {Y : Type*} [TopologicalSpace Y] (φ : C(M, Y)) {V : Set Y}
    (hφ : MapsTo φ W V) (g : FundamentalGroup M x₀) (v : Piece x₀ W) :
    Piece.map φ hφ (g • v) = FundamentalGroup.map φ x₀ g • Piece.map φ hφ v := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  exact (map_smul_of_map φ (hφ hx) g p).symm

end Short

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- **A manifold is pushed off its boundary**, and a closed set in the interior stays apart. -/
theorem exists_boundaryPush {K : Set A.carrier} (hK : IsClosed K)
    (hKb : ∀ s, boundaryInclusion A s ∉ K) :
    ∃ (f : C(A.carrier, A.carrier)) (H : (ContinuousMap.id A.carrier).Homotopy f),
      (∀ x ∉ K, ∀ t, H (t, x) ∉ K) ∧ ∀ t, t ≠ 0 → ∀ x s, H (t, x) ≠ boundaryInclusion A s := by
  obtain ⟨k, hk, hk0, hkK, hkb, hko⟩ := exists_thinCollar A isClopen_univ hK hKb
  obtain ⟨G, hGk, hG⟩ := TopManifold.exists_collarPush_map hk hko ⟨fun p => p.1 ⊔ p.2, by fun_prop⟩
    fun s => sup_eq_left.2 le_top
  refine ⟨⟨fun x => G (x, 1), by fun_prop⟩, ⟨⟨fun p => G (p.2, p.1), by fun_prop⟩, fun x => ?_,
    fun x => rfl⟩, fun x hx t => ?_, fun t ht x s h => ?_⟩
  · show G (x, 0) = x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      exact (hGk y t 0).trans (congrArg (fun r => k (y, r)) (sup_eq_left.2 bot_le))
    · exact hG x hx 0
  · show G (x, t) ∉ K
    by_cases hx' : x ∈ range k
    · obtain ⟨⟨y, r⟩, rfl⟩ := hx'
      exact hGk y r t ▸ hkK _
    · exact (hG x hx' t).symm ▸ hx
  · replace h : G (x, t) = _ := h
    by_cases hx : x ∈ range k
    · obtain ⟨⟨y, r⟩, rfl⟩ := hx
      exact ht (le_bot_iff.1 (le_sup_right.trans (hkb y _ s ((hGk y r t).symm.trans h)).le))
    · exact hx ⟨(⟨x, s, trivial, h.symm.trans (hG x hx t)⟩, 0), hk0 _⟩

variable {α : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B α β X i j)
  {a : A.carrier} {C : TwoSidedCut A.carrier} [ConnectedSpace X.carrier]

omit [ConnectedSpace X.carrier] in
include h in
/-- Open sets off the boundary are open in a union. -/
theorem isOpen_image_unionLeft {V : Set A.carrier} (hV : IsOpen V)
    (hb : ∀ s, boundaryInclusion A s ∉ V) : IsOpen (i '' V) := by
  obtain ⟨O, hO, rfl⟩ := (isClosedEmbedding_unionLeft h).isInducing.isOpen_iff.1 hV
  obtain ⟨-, -, -, -, -, -, hcov, hmeet, -⟩ := id h
  convert hO.inter (isCompact_range (unionRight h).continuous).isClosed.isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hp, ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨s, rfl, -⟩ := (hmeet p q).1 hq.symm
    exact hb s hp
  · rintro ⟨hx, hxj⟩
    obtain ⟨p, rfl⟩ := (hcov ▸ mem_univ x : x ∈ range i ∪ range j).resolve_right hxj
    exact ⟨p, hx, rfl⟩

/-- **The tree of tori of a part of a union** is mapped to the tree of the union which is cut along
these tori. -/
theorem exists_regions (hint : range C.collar ⊆ (𝓡∂ 3).interior A.carrier)
    {E : TwoSidedCut X.carrier} (hE : E.surface = i '' (C.surface ∪ torusBoundary A.carrier))
    (hC : MapsTo (unionLeft h) C.surface E.surface)
    (hT : MapsTo (unionLeft h) (torusBoundary A.carrier) E.surface) :
    ∃ r : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → Piece (unionLeft h a) E.surfaceᶜ,
      (∀ (x : FundamentalGroup A.carrier a) v,
        r (x • v) = FundamentalGroup.map (unionLeft h) a x • r v) ∧
      (∀ e : Piece a C.surface, s(r (.inl (C.minus e)), r (.inl (C.plus e))) =
        s(E.minus (Piece.map (unionLeft h) hC e), E.plus (Piece.map (unionLeft h) hC e))) ∧
      (∀ b : Piece a (torusBoundary A.carrier),
        s(r (.inl (leafVertex a (torusBoundary_subset_compl hint) b)), r (.inr b)) =
          s(E.minus (Piece.map (unionLeft h) hT b), E.plus (Piece.map (unionLeft h) hT b))) ∧
      ∀ {x} (hx : x ∈ C.surfaceᶜ) (hx' : unionLeft h x ∈ E.surfaceᶜ) (p : Quotient a x),
        r (.inl (Piece.of hx p)) = Piece.of hx' (p.map (unionLeft h)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)
  have hemb := isClosedEmbedding_unionLeft h
  have hbd : ∀ s, boundaryInclusion A s ∉ range C.collar := fun s hs =>
    (𝓡∂ 3).disjoint_interior_boundary.le_bot
      ⟨hint hs, A.isBoundary_boundaryMap.2.2.1.subset ⟨s, rfl⟩⟩
  have htb : ∀ x ∈ torusBoundary A.carrier, ∃ s, boundaryInclusion A s = x := fun x hx =>
    A.isBoundary_boundaryMap.2.2.1.superset (Canon.manifoldBoundary_eq_boundary.subset hx.1)
  obtain ⟨f, H, hHC, hHb⟩ := exists_boundaryPush (A := A) C.isCompact.isClosed
    fun s hs => hbd s (C.surface_subset_range hs)
  have hH : ∀ x ∉ C.surface, ∀ t, t ≠ 0 → unionLeft h (H (t, x)) ∈ E.surfaceᶜ :=
    fun x hx t ht hE' => (hemb.injective.mem_set_image.1 (hE.subset hE')).elim (hHC x hx t)
      fun hb => by
        obtain ⟨s, hs⟩ := htb _ hb
        exact hHb t ht x s hs.symm
  have hf : MapsTo f C.surfaceᶜ (unionLeft h ⁻¹' E.surfaceᶜ) := fun x hx =>
    H.apply_one x ▸ hH x hx 1 one_ne_zero
  let r₀ : Piece a C.surfaceᶜ → Piece (unionLeft h a) E.surfaceᶜ := fun v =>
    Piece.map (unionLeft h) (mapsTo_preimage _ _) (Piece.push (.of_homotopy H) hf v)
  -- the track of a point under the push
  let τ : ∀ x, Path x (f x) := fun x => H.evalAt x
  have hf' : ∀ {x}, x ∈ C.surfaceᶜ → unionLeft h (f x) ∈ E.surfaceᶜ := fun hx => hf hx
  have hr₀ : ∀ {x} (hx : x ∈ C.surfaceᶜ) (p : Quotient a x), r₀ (Piece.of hx p) =
      Piece.of (hf' hx) ((p.trans (qmk (τ x))).map (unionLeft h)) := fun {x} hx p =>
    congrArg (fun q : Quotient a (f x) => Piece.of (hf' hx) (q.map (unionLeft h)))
      (Canon.evalAt_trans_map H p)
  -- points in the interior stay apart from the surface
  have hr₁ : ∀ {x} (hx : x ∈ C.surfaceᶜ) (hx' : unionLeft h x ∈ E.surfaceᶜ) (p : Quotient a x),
      r₀ (Piece.of hx p) = Piece.of hx' (p.map (unionLeft h)) := fun {x} hx hx' p => by
    rw [hr₀, Canon.quotient_map_trans]
    refine Piece.of_trans hx' (hf' hx) _ ((τ x).map (unionLeft h).continuous) fun t => ?_
    obtain rfl | ht := eq_or_ne t 0
    · rwa [Path.source]
    · exact hH x hx t ht
  have hsmul : ∀ (g : FundamentalGroup A.carrier a) v,
      r₀ (g • v) = FundamentalGroup.map (unionLeft h) a g • r₀ v := fun g v => by
    rw [← map_smul_piece, ← Piece.push_smul]
  -- the tori in the interior
  have key : ∀ {c : ℝ} (hc : c ≠ 0) (e : Piece a C.surface),
      E.side hc (Piece.map (unionLeft h) hC e) ∈ s(r₀ (C.minus e), r₀ (C.plus e)) :=
    fun {c} hc e => by
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    obtain ⟨z, hz, ξ, hξ, -, hηξ⟩ := exists_short_fibre (x₀ := unionLeft h a) E (hC hx) hc
      ((isOpen_image_unionLeft h C.isOpenEmbedding.isOpen_range hbd).mem_nhds
        (mem_image_of_mem i (C.surface_subset_range hx)))
    obtain ⟨z, -, rfl⟩ : z ∈ i '' range C.collar := ξ.target ▸ hξ 1
    choose ζ hζ hζξ using hξ
    let ζ' : Path x z := ⟨⟨ζ, hemb.isInducing.continuous_iff.2 (ξ.continuous.congr fun t =>
      (hζξ t).symm)⟩, hemb.injective ((hζξ 0).trans ξ.source),
        hemb.injective ((hζξ 1).trans ξ.target)⟩
    have hz' : z ∈ C.surfaceᶜ := fun hz' => hz (hC hz')
    have h1 : r₀ (Piece.of hz' (p.trans (qmk ζ'))) =
        Piece.of hz ((p.map (unionLeft h)).trans (qmk ξ)) := by
      rw [hr₁ hz' hz, Canon.quotient_map_trans]
      exact congrArg (fun q => Piece.of hz ((p.map (unionLeft h)).trans (qmk q)))
        (Path.ext (funext hζξ) : ζ'.map (unionLeft h).continuous = ξ)
    rw [Piece.map_of, hηξ, ← h1]
    exact Sym2.mem_iff.2 ((C.of_trans_eq_minus_or_plus hx hz' ζ' hζ p).imp (congrArg r₀)
      (congrArg r₀))
  have key' : ∀ b : Piece a (torusBoundary A.carrier),
      r₀ (leafVertex a (torusBoundary_subset_compl hint) b) ∈
        s(E.minus (Piece.map (unionLeft h) hT b), E.plus (Piece.map (unionLeft h) hT b)) :=
    fun b => by
    obtain ⟨x, hx, p, rfl⟩ := b.exists_of
    rw [leafVertex_of, hr₀, Canon.quotient_map_trans, Piece.map_of]
    exact of_trans_mem_sides E (hT hx) _ ((τ x).map (unionLeft h).continuous)
      (hH x (torusBoundary_subset_compl hint hx)) _
  choose r₁ hb using key'
  refine ⟨Sum.elim r₀ r₁, ?_, fun e => ?_, fun b => (hb b).symm, hr₁⟩
  · rintro g (v | b)
    · exact hsmul g v
    · have h1 := hb (g • b)
      rw [map_smul_piece, E.minus_smul, E.plus_smul, leafVertex_smul, hsmul] at h1
      exact Sym2.congr_right.1 (h1.symm.trans (congrArg (Sym2.map (_ • ·)) (hb b)))
  · exact (Sym2.mem_and_mem_iff (E.minus_ne_plus_self hloc _)).1 ⟨key _ e, key _ e⟩

end UniversalPairing
