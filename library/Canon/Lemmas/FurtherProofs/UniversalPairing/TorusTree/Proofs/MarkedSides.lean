/-
Recognition of a three-manifold over a surface by a common completion of its marks and pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TorusFlats
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Charts
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Proofs.SeifertVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.CuspVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.TorusSides

/-!
# Recognition by marks and pieces

Two irreducible three-manifolds have the same incompressible boundary and are cut along tori.  The
marks next to their tori and the pieces of finitely many kinds have a common profinite completion
over the components of the boundary.  Then the edges of the two trees are matched.  The pieces know
the groups of the lattice vertices and the exceptional fibres of the Seifert vertices.  If a torus
is visible at each Seifert vertex, or a piece that knows the invariants of the vertex, then the
manifolds are equivalent relative to their boundary.

## Main definitions

* `UniversalPairing.IsTorusSide.edgeMarks`: the tree of a manifold with marks next to its edges.
* `UniversalPairing.IsTorusSide.IsMarked`: the marks and the pieces of such a manifold.

## Main results

* `UniversalPairing.IsTorusSide.IsMarked.exists_finite`: finitely many kinds of pieces suffice.
* `UniversalPairing.IsTorusSide.isDartMatching_of_isMarkedCompletion`: the matching of the edges and
  the isomorphisms of the groups of the vertices.
* `UniversalPairing.IsTorusSide.equiv_of_isMarkedCompletion`: the equivalence.
-/

noncomputable section

open Set Function Topology MulAction FieldTheoryResults.UniversalPairing
open BordismB (SigmaManifold)
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

section Cusp

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V}

/-- A Klein vertex is no cusp vertex. -/
theorem IsKleinVertex.not_isCuspVertex (hv : IsKleinVertex X T v)
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b)) : ¬ IsCuspVertex X T v := by
  intro h
  obtain ⟨k, b, hk, hb, hkb, hall, x, hx, hxb, hxk⟩ := hv
  have hb' := hadj k hb
  have hxb' := hadj x hb'
  rw [hk] at hb' hxb'
  rw [hx] at hxb'
  refine hkb (h.eq_of_smul_eq hb hb' ?_ hx hxb ((hall _ hxb').resolve_left fun h1 =>
    hkb (smul_left_cancel x (h1.trans hxb.symm)))).symm
  rintro rfl
  exact hxk (by rw [one_mul, mul_one])

end Cusp

namespace IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g) {W : Type*}
  (ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W)
  (near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W)

/-- The tree of a manifold that is cut along tori, with marks next to its edges. -/
abbrev edgeMarks : EdgeMarks (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) W where
  tree := h.tree
  inner := h.inner
  outer := boundaryVertices (FundamentalGroup A.carrier a) h.vertex
  mark := ν
  near := near
  torus := torus

variable [ConnectedSpace A.carrier] [Nonempty S.carrier]

include h in
theorem residuallyFinite : Group.ResiduallyFinite (FundamentalGroup A.carrier a) :=
  residuallyFinite_of_isIrreducible_carrier h.isIrreducible a

/-- There is an edge at each inner vertex. -/
theorem exists_adj {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ h.inner) : ∃ w, h.tree.Adj v w := by
  obtain ⟨k, -⟩ := h.exists_mem (Classical.arbitrary S.carrier)
  obtain ⟨p⟩ := h.isTorusTree.isTree.connected.preconnected v (h.vertex k)
  cases p with
  | nil => exact (hv.1 ⟨k, 1, one_smul _ _⟩).elim
  | cons h _ => exact ⟨_, h⟩

variable {Λ : Type*} {Q P : Λ → Type} {W : Type} [MulAction (FundamentalGroup A.carrier a) W]
  [∀ l, MulAction (FundamentalGroup A.carrier a) (P l)]

/-- **The marks and the pieces of a manifold that is cut along tori.**  The kinds in `K` are those
at the tori, the kinds in `R` know the groups of the lattice vertices, and the kind `κ` consists of
the exceptional fibres. -/
structure IsMarked
    (p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup A.carrier a) W P)
    (K R : Set Λ) {κ : Λ} (r : Q κ)
    (ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W)
    (near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
      (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W) : Prop where
  isEdgeMarking : IsEdgeMarking p K (h.edgeMarks ν near torus)
  isGroupMarking : IsGroupMarking p R h.inner ν
  isSeifertMarking : IsSeifertMarking p 0 (κ := κ) false r h.tree h.inner ν

variable {h} {p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup A.carrier a) W P}
  {K R : Set Λ} {κ : Λ} {r : Q κ} {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}

/-- The mark of a lattice vertex is a solid piece. -/
theorem IsMarked.col_eq_one (hp : h.IsMarked p K R r ν near torus)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hv : v ∈ h.inner)
    (hl : IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v) : p.col (ν v) = 1 := by
  obtain ⟨w, hw⟩ := h.exists_adj hv
  have h0 : p.col (ν v) ≠ 0 := fun h0 => by
    obtain ⟨_, h1⟩ := (hp.isSeifertMarking.col_eq_iff hv).1 h0
    obtain ⟨c, -⟩ := h1.exists_fibreClass
    exact hl.isEmpty_fibreClass.false c
  have h2 : p.col (ν v) ≠ 2 := fun h2 => by
    obtain ⟨e, he⟩ := (h.isSeparated (E := h.edgeMarks ν near torus) rfl rfl rfl
      isCompletionMap_toPermLimit).exists_opposite
      (d := (v, w)) ⟨hw, .inl hv⟩
    exact hv.1 (hp.isEdgeMarking.leaf he ((congrArg p.col
      (hp.isEdgeMarking.near_eq (d := (v, w)) hw hv)).trans h2)).1
  generalize p.col (ν v) = c at h0 h2
  decide +revert

/-- **Finitely many kinds of pieces suffice**, and so does every larger family of kinds. -/
theorem IsMarked.exists_finite (hp : h.IsMarked p K R r ν near torus) :
    ∃ t : Set Λ, t.Finite ∧ ∀ {ι : Type} (k : ι → Λ), t ⊆ range k →
      h.IsMarked (p.comp fun i : Option ι => i.elim κ k) ((fun i : Option ι => i.elim κ k) ⁻¹' K)
        ((fun i : Option ι => i.elim κ k) ⁻¹' R) (κ := none) r ν near torus := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  have := h.isTorusTree.finite_orbits
  have hν := hp.isSeifertMarking.isVertexMark
  obtain ⟨t, ht, h1⟩ := hp.isEdgeMarking.exists_finite
    (h.isSeparated (E := h.edgeMarks ν near torus) rfl rfl rfl
      isCompletionMap_toPermLimit) h.isTorusTree.finite_edges
  obtain ⟨t', ht', h2⟩ := hp.isGroupMarking.exists_finite hν
  refine ⟨t ∪ t', ht.union ht', fun k hk => ?_⟩
  have hk' : t ∪ t' ⊆ range fun i : Option _ => i.elim κ k := hk.trans <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  exact ⟨h1 _ (subset_union_left.trans hk'), h2 _ (subset_union_right.trans hk'), hν,
    hp.isSeifertMarking.col_eq_iff, hp.isSeifertMarking.smul_eq, hp.isSeifertMarking.exists_piece,
    hp.isSeifertMarking.mk_val, hp.isSeifertMarking.injective⟩

end IsTorusSide

section Sides

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}
  {Λ : Type} {Q P P' : Λ → Type} {W W' : Type} [MulAction (FundamentalGroup A.carrier a) W]
  [MulAction (FundamentalGroup B.carrier b) W']
  [∀ l, MulAction (FundamentalGroup A.carrier a) (P l)]
  [∀ l, MulAction (FundamentalGroup B.carrier b) (P' l)]
  {p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup A.carrier a) W P}
  {p' : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup B.carrier b) W' P'}
  {M : ConnectedComponents S.carrier → Type} {m : ∀ k, M k → W} {n : ∀ k, M k → W'} {K R : Set Λ}
  {κ : Λ} {r : Q κ} {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}
  {ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W'}
  {near' torus' : (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) ×
    (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) → W'}
  {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
  {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}
  {β : ∀ k, (W' ⊕ Σ l, P' l) → OrbitQuotient (W ⊕ Σ l, P l)
    (permKernel (FundamentalGroup A.carrier a) k)}
  [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] [Nonempty S.carrier]

section Completion

variable [Finite (orbitRel.Quotient (FundamentalGroup A.carrier a) (W ⊕ Σ l, P l))]
  {hA : IsTorusSide C g} {hB : IsTorusSide D d} (hp : hA.IsMarked p K R r ν near torus)
  (hp' : hB.IsMarked p' K R r ν' near' torus')
  (h : IsMarkedCompletion p.total (fun k => peripheral (boundaryInclusion A) (g k))
    (fun k z => .inl (m k z)) p'.total (fun k => peripheral (boundaryInclusion B) (d k))
    (fun k z => .inl (n k z)) j q β)
  (hout : ∀ k v, hA.tree.Adj (hA.vertex k) v → ∃ v', hB.tree.Adj (hB.vertex k) v' ∧
    Corresponds β (.inl (near' (hB.vertex k, v'))) (.inl (near (hA.vertex k, v))) (q k) ∧
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k))
  (hout' : ∀ k v', hB.tree.Adj (hB.vertex k) v' → ∃ v, hA.tree.Adj (hA.vertex k) v ∧
    Corresponds β (.inl (near' (hB.vertex k, v'))) (.inl (near (hA.vertex k, v))) (q k) ∧
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k))
include hp hp' h hout hout'

/-- **The matching by a common completion of marks and pieces.**  At the boundary the given elements
of the completion match the edges and the marks next to them.  Then all edges are matched, and the
groups of the vertices have isomorphisms that respect the matching.  If the fibre of a Seifert
vertex is not visible at the boundary, then a typed piece is needed there. -/
theorem IsTorusSide.isDartMatching_of_isMarkedCompletion :
    IsDartMatching (toPermLimit (FundamentalGroup A.carrier a)) j hA.tree hB.tree
        (MatchesDarts j hA.tree hB.tree
          (hA.Matches hB j q β (fun v => .inl (ν v)) fun v => .inl (ν' v))) ∧
      ∀ v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier),
        (∀ v' r, v ∈ hA.inner →
          hA.Matches hB j q β (fun v => .inl (ν v)) (fun v => .inl (ν' v)) v v' r →
          ∀ t : FundamentalGroup B.carrier b, IsSeifertVertex hB.tree v' t →
            (∀ e : Piece b (range (boundaryInclusion B)),
              ¬ (PowerClass.mk t).Meets (stabilizer (FundamentalGroup B.carrier b) e)) →
                HasTypedPiece p p' hA.tree hB.tree {v} ν ν' v') →
        ∃ (v' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier))
          (φ : stabilizer (FundamentalGroup A.carrier a) v ≃*
            stabilizer (FundamentalGroup B.carrier b) v'),
          IsVertexIso (toPermLimit (FundamentalGroup A.carrier a)) j hA.tree
            (MatchesDarts j hA.tree hB.tree
              (hA.Matches hB j q β (fun v => .inl (ν v)) fun v => .inl (ν' v)))
            (fun k => peripheral (boundaryInclusion A) (g k))
            (fun k => peripheral (boundaryInclusion B) (d k)) hA.vertex hB.vertex φ := by
  have := fg_fundamentalGroup A a
  have := hA.residuallyFinite
  have := hB.residuallyFinite
  have hj := h.isCompletionMap
  have hq : ∀ k c, j (peripheral (boundaryInclusion B) (d k) c) =
      q k * toPermLimit _ (peripheral (boundaryInclusion A) (g k) c) * (q k)⁻¹ := fun k c =>
    Subtype.ext <| funext fun i => (h.isMarkedExtension i).map_hom k c
  have key := hA.exists_smul_vertex_iff hB hj hq
  have hν := hp.isSeifertMarking.isVertexMark
  have hν' := hp'.isSeifertMarking.isVertexMark
  have hV := hA.isVertexMatching hB h hν.inl hν'.inl
  have hs := h.isSideMatching (hA.isSeparated rfl rfl rfl isCompletionMap_toPermLimit)
    (hB.isSeparated rfl rfl rfl hj) hp.isEdgeMarking hp'.isEdgeMarking hν hν'
    (fun v hv => hA.exists_not_commute_of_mem_inner hv)
    (fun v hv => hB.exists_not_commute_of_mem_inner hv)
    (fun k l x hx => (key k l _).1 ⟨x, hx, rfl⟩) (fun k l y hy => by
      obtain ⟨x, hx, hxy⟩ := (key k l ((q l)⁻¹ * j y * q k)).2 ⟨y, hy, by group⟩
      exact ⟨x, hx, by rw [hxy]; group⟩) rfl rfl
    (disjoint_left.2 fun _ h => h.1) (disjoint_left.2 fun _ h => h.1) hout hout'
  have hex := fun c => hs.exists_matchesDarts (fun _ _ => hA.mem_or_mem) (d := c)
  have hex' := fun c => hs.exists_matchesDarts_right (fun _ _ => hB.mem_or_mem) (d' := c)
  have hex₀ := fun c hc => (hex c hc).imp fun _ => Exists.imp fun _ => And.left
  refine ⟨hA.isDartMatching hB hV hex', fun v htype => hA.exists_isVertexIso hB hV hex' hj hq hex₀
    (fun v hv hl => ?_) (fun v u w hv hu hw huw => ?_) fun hv t ht =>
      hA.exists_respectsMatching_of_isSeifertVertex hB h hp.isSeifertMarking hp'.isSeifertMarking
        hex₀ hex' hv ht fun v' r => htype v' r hv⟩
  · obtain ⟨u, hu⟩ := hA.exists_adj hv
    obtain ⟨⟨v', u'⟩, r, hr, -⟩ := hex (v, u) hu
    refine h.exists_carriesStabilizer_of_isGroupMarking hp.isGroupMarking hp'.isGroupMarking hν'
      (hp.col_eq_one hv hl) (v' := v') (p := r) ?_
    exact (hr.2.2.1.resolve_right fun h1 => h1.1 (.inl hv)).resolve_right
      fun ⟨k, x, _, hx, _⟩ => hv.1 ⟨k, x, hx⟩
  · have hvS : v ∉ hA.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) hA.vertex :=
      fun h1 => h1.elim (fun h1 => h1.2 hv) fun h1 => hv.not_isCuspVertex
        (fun x _ _ => hA.isTorusTree.smul_adj x) (hA.isCuspVertex h1)
    obtain ⟨⟨v', u'⟩, r, hr, hfar⟩ := hex (v, u) hu
    obtain ⟨c, w', hc, hcu, hw', hwu', hN⟩ := hfar hvS
    obtain ⟨k, -, -, hall, -⟩ := hv.exists_exchange (fun x _ _ => hA.isTorusTree.smul_adj x) hu
    obtain rfl : c = w := ((hall c hc).resolve_left hcu).trans
      ((hall w hw).resolve_left huw.symm).symm
    exact ⟨v', u', w', r, hr, hw', hwu'.symm, .inl hN⟩

/-- **Recognition by a common completion of marks and pieces.**  If all Seifert vertices whose fibre
is not visible at the boundary have typed pieces, then the manifolds are equivalent relative to
their boundary. -/
theorem IsTorusSide.equiv_of_isMarkedCompletion
    (htype : ∀ v v' r, v ∈ hA.inner →
      hA.Matches hB j q β (fun v => .inl (ν v)) (fun v => .inl (ν' v)) v v' r →
      ∀ t : FundamentalGroup B.carrier b, IsSeifertVertex hB.tree v' t →
        (∀ e : Piece b (range (boundaryInclusion B)),
          ¬ (PowerClass.mk t).Meets (stabilizer (FundamentalGroup B.carrier b) e)) →
            HasTypedPiece p p' hA.tree hB.tree {v} ν ν' v') : A.Equiv B := by
  have := hA.residuallyFinite
  have := hB.residuallyFinite
  obtain ⟨hD, hφ⟩ := isDartMatching_of_isMarkedCompletion hp hp' h hout hout'
  exact hA.equiv hB h.isCompletionMap.injective hD fun v => hφ v (htype v)

end Completion

end Sides

end UniversalPairing
