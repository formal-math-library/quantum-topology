/-
Mirror images on the tree of a union of two parts that look the same from their boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.Tie

/-!
# Outer pieces on the tree of a seam

A closed three-manifold is the union of two manifolds `A` and `B` along their boundary, and these
look the same from the boundary: the path classes between points of the boundary correspond, in the
pieces of `A` and `B` that are cut off by tori.  At each vertex of the tree of the surface the edges
belong to the outer pieces of the part at the vertex.  The edges in one outer piece are carried to
each other by elements of the fundamental group, which belong to the paths through the outer piece
and back along their mirror images.

## Main definitions

* `UniversalPairing.outerSide`: the outer piece at a vertex that contains an edge.

## Main results

* `UniversalPairing.exists_mirror_union`: the mirror images of the paths through an outer piece.
-/

open BordismB Function MulAction NormalSurfaces.TorusUniqueness Set Topology
open FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- **Mirror images at a vertex**, from elements of the group that belong to the edges there: an
edge `e` has the ends `s e` and `t e`, and it is in the outer piece `o e` at `s e`. -/
theorem exists_mirror_of_edges {G V E W : Type*} [Group G] [MulAction G V] [MulAction G E]
    {T : SimpleGraph V} {out : V → V → W} {s t : E → V} {o : E → W}
    (hs : ∀ (g : G) e, s (g • e) = g • s e) (ht : ∀ (g : G) e, t (g • e) = g • t e)
    (hst : ∀ e e', s e = s e' → t e = t e' → e = e') {e : E}
    (hadj : ∀ b, T.Adj (s e) b → ∃ e', s e' = s e ∧ t e' = b)
    (hout : ∀ e', s e' = s e → out (s e) (t e') = o e') {m : E → G} (hme : m e = 1)
    (hm : ∀ e', s e' = s e → o e' = o e → m e' • t e = t e' ∧
      (∀ k : G, k • e = e → k • e' = e' → Commute k (m e')) ∧
        ∀ e'', s e'' = s e → o e'' = o e → (m e')⁻¹ • s e = (m e'')⁻¹ • s e → e' = e'') :
    ∃ m : V → G, (m (t e))⁻¹ • s e = s e ∧
      (∀ b, T.Adj (s e) b → out (s e) b = out (s e) (t e) → m b • t e = b ∧
        ∀ k ∈ stabilizer G (s e) ⊓ stabilizer G (t e) ⊓ stabilizer G b, Commute k (m b)) ∧
      InjOn (fun b => (m b)⁻¹ • s e) {b | T.Adj (s e) b ∧ out (s e) b = out (s e) (t e)} := by
  have H : ∀ b, ∃ e', (T.Adj (s e) b ∨ b = t e) → s e' = s e ∧ t e' = b := fun b => by
    by_cases hb : T.Adj (s e) b
    · obtain ⟨e', h⟩ := hadj b hb
      exact ⟨e', fun _ => h⟩
    · exact ⟨e, fun h => ⟨rfl, (h.resolve_left hb).symm⟩⟩
  choose ε hε using H
  have hfix : ∀ {k : G} {e'}, k • s e' = s e' → k • t e' = t e' → k • e' = e' := fun h h' =>
    hst _ _ ((hs _ _).trans h) ((ht _ _).trans h')
  have hεo : ∀ {b}, T.Adj (s e) b → out (s e) b = out (s e) (t e) → o (ε b) = o e :=
    fun {b} hb h => by
      obtain ⟨h1, h2⟩ := hε b (.inl hb)
      rw [← hout _ h1, h2, h, hout e rfl]
  refine ⟨fun b => m (ε b), ?_, fun b hb h => ?_, fun b ⟨hb, h⟩ b' ⟨hb', h'⟩ hbb => ?_⟩
  · obtain ⟨h1, h2⟩ := hε (t e) (.inr rfl)
    change (m (ε (t e)))⁻¹ • s e = s e
    rw [hst _ _ h1 h2, hme, inv_one, one_smul]
  · obtain ⟨h1, h2⟩ := hε b (.inl hb)
    obtain ⟨h3, h4, -⟩ := hm _ h1 (hεo hb h)
    refine ⟨h3.trans h2, fun k hk => h4 k (hfix hk.1.1 hk.1.2) (hfix ?_ ?_)⟩
    · rw [h1]
      exact hk.1.1
    · rw [h2]
      exact hk.2
  · obtain ⟨h1, h2⟩ := hε b (.inl hb)
    obtain ⟨h1', h2'⟩ := hε b' (.inl hb')
    rw [← h2, ← h2', (hm _ h1 (hεo hb h)).2.2 _ h1' (hεo hb' h') hbb]

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {K L O O' : Set M}

/-- **The outer piece at a vertex** that contains the edge to a neighbour.  The parts `O` of `K` and
`O'` of `L` contain the seam, and `outerSide hO hO' v a` consists of the piece over `O` or `O'`
which belongs to the side of `v` and contains the lift of the seam between `v` and `a`. -/
def outerSide (hO : K ∩ L ⊆ O) (hO' : K ∩ L ⊆ O') :
    Piece x₀ K ⊕ Piece x₀ L → Piece x₀ K ⊕ Piece x₀ L → Set (Piece x₀ O ⊕ Piece x₀ O')
  | .inl P, .inr Q => {w | ∃ e, Piece.ofSubset inter_subset_left e = P ∧
      Piece.ofSubset inter_subset_right e = Q ∧ .inl (Piece.ofSubset hO e) = w}
  | .inr Q, .inl P => {w | ∃ e, Piece.ofSubset inter_subset_left e = P ∧
      Piece.ofSubset inter_subset_right e = Q ∧ .inr (Piece.ofSubset hO' e) = w}
  | .inl _, .inl _ => ∅
  | .inr _, .inr _ => ∅

section

variable (hends : ∀ e e' : Piece x₀ (K ∩ L),
    Piece.ofSubset inter_subset_left e = Piece.ofSubset (B := K) inter_subset_left e' →
      Piece.ofSubset inter_subset_right e = Piece.ofSubset (B := L) inter_subset_right e' → e = e')
  {hO : K ∩ L ⊆ O} {hO' : K ∩ L ⊆ O'} (e : Piece x₀ (K ∩ L))
include hends

theorem outerSide_inl_inr : outerSide hO hO' (.inl (Piece.ofSubset inter_subset_left e))
    (.inr (Piece.ofSubset inter_subset_right e)) = {.inl (Piece.ofSubset hO e)} :=
  Subset.antisymm (fun _ ⟨e', h, h', hw⟩ => hends e' e h h' ▸ hw.symm)
    fun _ hw => ⟨e, rfl, rfl, hw.symm⟩

theorem outerSide_inr_inl : outerSide hO hO' (.inr (Piece.ofSubset inter_subset_right e))
    (.inl (Piece.ofSubset inter_subset_left e)) = {.inr (Piece.ofSubset hO' e)} :=
  Subset.antisymm (fun _ ⟨e', h, h', hw⟩ => hends e' e h h' ▸ hw.symm)
    fun _ hw => ⟨e, rfl, rfl, hw.symm⟩

end

section Union

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- The ties of a space that contains two manifolds which look the same from their boundary. -/
theorem exists_ties_boundaryPart {F : TopBandFamily A.carrier} {F' : TopBandFamily B.carrier}
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap B F')) {i : C(A.carrier, M)}
    {j : C(B.carrier, M)} (hij : ∀ s, i (boundaryInclusion A s) = j (boundaryInclusion B s))
    (hi : IsEmbedding i) (hi' : ∀ x, Injective (FundamentalGroup.map i x))
    (hj' : ∀ y, Injective (FundamentalGroup.map j y)) {R : Set M}
    (hR : range (i.comp (boundaryInclusion A)) = R) (hRO : R ⊆ i '' boundaryPart A F)
    (hRK : R ⊆ range i) (hRL : R ⊆ range j)
    (hends : ∀ e e' : Piece x₀ R, Piece.ofSubset hRK e = Piece.ofSubset hRK e' →
      Piece.ofSubset hRL e = Piece.ofSubset hRL e' → e = e') (e : Piece x₀ R) :
    ∃ m : Piece x₀ R → FundamentalGroup M x₀, m e = 1 ∧
      ∀ e', Piece.ofSubset hRO e = Piece.ofSubset hRO e' →
        m e' • Piece.ofSubset hRL e = Piece.ofSubset hRL e' ∧
        (∀ k : FundamentalGroup M x₀, k • e = e → k • e' = e' → Commute k (m e')) ∧
        ∀ e'', Piece.ofSubset hRO e = Piece.ofSubset hRO e'' →
          (m e')⁻¹ • Piece.ofSubset hRK e = (m e'')⁻¹ • Piece.ofSubset hRK e → e' = e'' := by
  have hσ : IsEmbedding (boundaryPartMap A F) :=
    .of_comp (boundaryPartMap A F).continuous continuous_subtype_val
      (A.isBoundary_boundaryMap.2.1 : IsEmbedding (boundaryInclusion A))
  have hcomp : ∀ {Y : Type} [TopologicalSpace Y] {P : Set Y} (f : C(Y, M)) (x : P),
      Injective (FundamentalGroup.map f (x : Y)) →
        Injective (FundamentalGroup.map (inclusionMap P) x) →
          Injective (FundamentalGroup.map (f.comp (inclusionMap P)) x) :=
    fun {Y} _ {P} f x h1 h2 c c' hc => h2 (h1 (by
      induction c using Path.Homotopic.Quotient.ind with | mk l => ?_
      induction c' using Path.Homotopic.Quotient.ind with | mk l' => ?_
      exact hc))
  exact exists_ties φ (i := i.comp (inclusionMap _)) (j := j.comp (inclusionMap _)) hij hσ
    (hi.comp .subtypeVal) (fun s => hcomp i _ (hi' _) (injective_map_boundaryPart _))
    (fun s => hcomp j _ (hj' _) (injective_map_boundaryPart _))
    ((range_comp i Subtype.val).trans (congrArg _ Subtype.range_coe)) hR hRO hRK hRL
    (image_subset_range _ _) (range_subset_iff.2 fun y => ⟨y, rfl⟩) hends e

variable
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
  (F : TopBandFamily A.carrier) (F' : TopBandFamily B.carrier)

include h

/-- The boundaries of the two parts are glued. -/
theorem unionLeft_boundaryInclusion (p : S.carrier) :
    unionLeft h (boundaryInclusion A p) = unionRight h (boundaryInclusion B p) :=
  (h.2.2.2.2.2.2.2.1 _ _).2 ⟨p, rfl, rfl⟩

/-- The seam is the image of the boundary of the first part. -/
theorem range_unionLeft_comp :
    range ((unionLeft h).comp (boundaryInclusion A)) = range i ∩ range j := by
  refine Subset.antisymm (range_subset_iff.2 fun p =>
    ⟨⟨_, rfl⟩, ⟨_, (unionLeft_boundaryInclusion h p).symm⟩⟩) ?_
  rintro _ ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨p, rfl, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy.symm
  exact ⟨p, rfl⟩

/-- The seam is the image of the boundary of the second part. -/
theorem range_unionRight_comp :
    range ((unionRight h).comp (boundaryInclusion B)) = range i ∩ range j :=
  (congrArg range (funext fun p => (unionLeft_boundaryInclusion h p).symm)).trans
    (range_unionLeft_comp h)

/-- A lift of the seam of a union is given by the pieces on its two sides. -/
theorem ofSubset_injective_union [ConnectedSpace X.carrier] {x₀ : X.carrier}
    (e e' : Piece x₀ (range i ∩ range j))
    (he : Piece.ofSubset inter_subset_left e = Piece.ofSubset (B := range i) inter_subset_left e')
    (he' : Piece.ofSubset inter_subset_right e =
      Piece.ofSubset (B := range j) inter_subset_right e') : e = e' := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact eq_of_ofSubset_eq (seamCut h)
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier))
    (fun s t => (unionBicollar_mem_range_left h).trans neg_nonpos)
    (fun s t => (unionBicollar_mem_range_right h).trans neg_nonneg) _ _ he he'

/-- The seam lies in the outer part of the first side. -/
theorem seam_subset_left : range i ∩ range j ⊆ i '' boundaryPart A F := by
  rintro _ ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨p, rfl, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy.symm
  exact ⟨_, (boundaryPartMap A F p).2, rfl⟩

/-- The seam lies in the outer part of the second side. -/
theorem seam_subset_right : range i ∩ range j ⊆ j '' boundaryPart B F' := by
  rintro _ ⟨⟨x, hx⟩, y, rfl⟩
  obtain ⟨p, -, rfl⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hx
  exact ⟨_, (boundaryPartMap B F' p).2, rfl⟩

variable {F F'}

/-- **Mirror images on the tree of a union** of two manifolds that look the same from their
boundary. -/
theorem exists_mirror_union [ConnectedSpace X.carrier]
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p))
    (φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap B F')) {x₀ : X.carrier}
    {v w : Piece x₀ (range i) ⊕ Piece x₀ (range j)}
    (hvw : (seamGraph (range i) (range j) x₀).Adj v w) :
    ∃ m : Piece x₀ (range i) ⊕ Piece x₀ (range j) → FundamentalGroup X.carrier x₀,
      (m w)⁻¹ • v = v ∧
      (∀ u, (seamGraph (range i) (range j) x₀).Adj v u →
        outerSide (seam_subset_left h F) (seam_subset_right h F') v u =
          outerSide (seam_subset_left h F) (seam_subset_right h F') v w → m u • w = u ∧
            ∀ k ∈ stabilizer _ v ⊓ stabilizer _ w ⊓ stabilizer _ u, Commute k (m u)) ∧
      InjOn (fun u => (m u)⁻¹ • v) {u | (seamGraph (range i) (range j) x₀).Adj v u ∧
        outerSide (seam_subset_left h F) (seam_subset_right h F') v u =
          outerSide (seam_subset_left h F) (seam_subset_right h F') v w} := by
  have hends := ofSubset_injective_union h (x₀ := x₀)
  have hinj := injective_map_union h hSA hSB
  have hseam := unionLeft_boundaryInclusion h
  have hR := range_unionLeft_comp h
  have hR' := range_unionRight_comp h
  have hi := ((unionLeft h).continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
  have hj := ((unionRight h).continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding
  -- the ends of a lift of the seam
  let s : Piece x₀ (range i ∩ range j) → Piece x₀ (range i) ⊕ Piece x₀ (range j) := fun e =>
    .inl (Piece.ofSubset inter_subset_left e)
  let t : Piece x₀ (range i ∩ range j) → Piece x₀ (range i) ⊕ Piece x₀ (range j) := fun e =>
    .inr (Piece.ofSubset inter_subset_right e)
  have hs : ∀ (g : FundamentalGroup X.carrier x₀) e, s (g • e) = g • s e := fun g e =>
    congrArg Sum.inl (Piece.ofSubset_smul inter_subset_left g e)
  have ht : ∀ (g : FundamentalGroup X.carrier x₀) e, t (g • e) = g • t e := fun g e =>
    congrArg Sum.inr (Piece.ofSubset_smul inter_subset_right g e)
  rcases v with P | Q <;> rcases w with P' | Q'
  · exact (not_seamGraph_adj_inl_inl hvw).elim
  · obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 hvw
    obtain ⟨m, hm1, hm⟩ := exists_ties_boundaryPart φ hseam hi hinj.1 hinj.2 hR
      (seam_subset_left h F) inter_subset_left inter_subset_right hends e
    refine exists_mirror_of_edges (s := s) (t := t)
      (o := fun e => {Sum.inl (Piece.ofSubset (seam_subset_left h F) e)}) hs ht
      (fun e e' h1 h2 => hends e e' (Sum.inl_injective h1) (Sum.inr_injective h2)) (fun u hu => ?_)
      (fun e' he' => he' ▸ outerSide_inl_inr hends e') hm1 fun e' _ ho => ?_
    · rcases u with P | Q
      · exact (not_seamGraph_adj_inl_inl hu).elim
      · obtain ⟨e', h1, h2⟩ := seamGraph_adj_inl_inr.1 hu
        exact ⟨e', congrArg Sum.inl h1, congrArg Sum.inr h2⟩
    · obtain ⟨h1, h2, h3⟩ := hm e' (Sum.inl_injective (singleton_injective ho)).symm
      exact ⟨congrArg Sum.inr h1, h2, fun e'' _ ho' hh =>
        h3 e'' (Sum.inl_injective (singleton_injective ho')).symm (Sum.inl_injective hh)⟩
  · obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 hvw.symm
    obtain ⟨m, hm1, hm⟩ := exists_ties_boundaryPart φ.symm (fun p => (hseam p).symm) hj hinj.2
      hinj.1 hR' (seam_subset_right h F') inter_subset_right inter_subset_left
      (fun e e' h1 h2 => hends e e' h2 h1) e
    refine exists_mirror_of_edges (s := t) (t := s)
      (o := fun e => {Sum.inr (Piece.ofSubset (seam_subset_right h F') e)}) ht hs
      (fun e e' h1 h2 => hends e e' (Sum.inl_injective h2) (Sum.inr_injective h1)) (fun u hu => ?_)
      (fun e' he' => he' ▸ outerSide_inr_inl hends e') hm1 fun e' _ ho => ?_
    · rcases u with P | Q
      · obtain ⟨e', h1, h2⟩ := seamGraph_adj_inl_inr.1 hu.symm
        exact ⟨e', congrArg Sum.inr h2, congrArg Sum.inl h1⟩
      · exact (not_seamGraph_adj_inr_inr hu).elim
    · obtain ⟨h1, h2, h3⟩ := hm e' (Sum.inr_injective (singleton_injective ho)).symm
      exact ⟨congrArg Sum.inl h1, h2, fun e'' _ ho' hh =>
        h3 e'' (Sum.inr_injective (singleton_injective ho')).symm (Sum.inr_injective hh)⟩
  · exact (not_seamGraph_adj_inr_inr hvw).elim

end Union

end UniversalPairing
