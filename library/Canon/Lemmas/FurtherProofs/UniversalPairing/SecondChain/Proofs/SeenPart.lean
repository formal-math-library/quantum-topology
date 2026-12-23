/-
The part of a tree of tori without the pieces that are free from the boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.EnlargedPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FreeVertices

/-!
# The seen part of a tree of tori

A three-manifold with boundary is cut along a least family of tori.  A Seifert piece is free if no
power of its fibre is homotopic into the boundary.  The marks and pieces of the first chain do not
know the invariants of the free pieces, but the groups of all other vertices of the tree.

## Main definitions

* `UniversalPairing.IsTorusSide.seen`: the edges between vertices that are not free.

## Main results

* `UniversalPairing.IsTorusSide.exists_isPartFamily_seen`: the bands that bound the seen part.
* `UniversalPairing.IsTorusSide.exists_arcEquiv_seen`: two manifolds with common completions of
  marks and pieces have the same seen parts.
-/

noncomputable section

open Set MulAction FieldTheoryResults.UniversalPairing
open BordismB (SigmaManifold)
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness

namespace UniversalPairing.IsTorusSide

section Side

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {g : ∀ k : ConnectedComponents S.carrier,
    Path a (boundaryInclusion A (Quotient.out k))} (h : IsTorusSide C g)

/-- **The seen part** of the tree: the edges between vertices that are not free. -/
def seen : SimpleGraph (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) where
  Adj v w := h.tree.Adj v w ∧ v ∉ h.freeVertices ∧ w ∉ h.freeVertices
  symm := ⟨fun _ _ h1 => ⟨h1.1.symm, h1.2.2, h1.2.1⟩⟩
  loopless := ⟨fun _ h1 => h1.1.ne rfl⟩

theorem seen_le : h.seen ≤ h.tree := fun _ _ h1 => h1.1

variable [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}

theorem smul_mem_freeVertices (x : FundamentalGroup A.carrier a) (hv : v ∈ h.freeVertices) :
    x • v ∈ h.freeVertices := by
  obtain ⟨t, ht, hfree⟩ := hv
  refine ⟨_, ht.smul h.isTorusTree x, fun e he => hfree (x⁻¹ • e) ?_⟩
  rw [← PowerClass.meets_stabilizer_smul x, smul_inv_smul]
  exact he

theorem seen_smul (x : FundamentalGroup A.carrier a) {v w} (hvw : h.seen.Adj v w) :
    h.seen.Adj (x • v) (x • w) := by
  have key {v} (hv : v ∉ h.freeVertices) : x • v ∉ h.freeVertices := fun h1 => hv <| by
    simpa using h.smul_mem_freeVertices x⁻¹ h1
  exact ⟨h.isTorusTree.smul_adj x hvw.1, key hvw.2.1, key hvw.2.2⟩

theorem freeVertices_subset_inner : h.freeVertices ⊆ h.inner := fun _ ⟨_, ht, _⟩ => h.mem_inner ht

/-- What is seen from a vertex at the boundary is not free. -/
theorem notMem_freeVertices_of_reachable {k : ConnectedComponents S.carrier}
    (hv : h.seen.Reachable (h.vertex k) v) : v ∉ h.freeVertices := by
  obtain ⟨p⟩ := hv.symm
  cases p with
  | nil => exact fun h1 => (h.freeVertices_subset_inner h1).1 ⟨k, 1, one_smul _ _⟩
  | cons h1 _ => exact h1.2.1

omit [ConnectedSpace A.carrier] [Nonempty S.carrier] in
/-- The leaves are vertices at the boundary. -/
theorem inr_mem_boundaryVertices (b : Piece a (torusBoundary A.carrier)) :
    .inr b ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex := by
  obtain ⟨x, hx, γ, rfl⟩ := b.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨t, rfl⟩ := (range_boundaryMap A).superset hx.1
  have hs := torusBoundary_subset_compl h.range_subset_interior hx
  exact boundaryVertex_of_mem hs hx γ ▸ h.boundaryVertex_mem hs γ

/-- **The leaves and their neighbours are not free.** -/
theorem seen_adj_leaf (b : Piece a (torusBoundary A.carrier)) :
    h.seen.Adj (.inr b) (.inl (leafVertex a
      (torusBoundary_subset_compl h.range_subset_interior) b)) := by
  refine ⟨torusTree_adj_inr.2 rfl, fun h1 => (h.freeVertices_subset_inner h1).1
    (h.inr_mem_boundaryVertices b), fun ⟨t, ht, hfree⟩ => ?_⟩
  have hsub : torusBoundary A.carrier ⊆ range (boundaryInclusion A) := fun x hx =>
    (range_boundaryMap A).superset hx.1
  exact hfree (Piece.ofSubset hsub b) ⟨t, (Piece.ofSubset_smul hsub t b).symm.trans
    (congrArg _ (Sum.inr_injective (ht.smul_eq_of_adj (torusTree_adj_inr.2 rfl).symm))), rfl⟩

/-- **The seen part is bounded by bands.** -/
theorem exists_isPartFamily_seen [PathConnectedSpace A.carrier]
    [LocallyPathConnectedSpace A.carrier] : ∃ F : TopBandFamily A.carrier,
      IsPartFamily (torusBoundary_subset_compl h.range_subset_interior) h.seen F :=
  h.isLeastCut.exists_isPartFamily h.seen_le (fun x _ _ => h.seen_smul x) h.seen_adj_leaf

end Side

section Sides

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}
  {hA : IsTorusSide C g} {hB : IsTorusSide D d} [ConnectedSpace A.carrier]
  [ConnectedSpace B.carrier] [Nonempty S.carrier]
  {j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a)}
  {q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)}

section Matching

variable {W W' : Type} [MulAction (FundamentalGroup A.carrier a) W]
  {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {near : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}
  {ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W'}
  {near' : (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) ×
    (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) → W'}
  {β : ∀ k, W' → OrbitQuotient W (permKernel (FundamentalGroup A.carrier a) k)}
  (hq : hA.RespectsBoundary hB ν near ν' near' j q β)
include hq

/-- Matched vertices are both free or both not. -/
theorem RespectsBoundary.mem_freeVertices_iff_of_matches {v v' r}
    (hr : hA.Matches hB j q β ν ν' v v' r) : v ∈ hA.freeVertices ↔ v' ∈ hB.freeVertices := by
  obtain (h | ⟨k, x, y, hx, hy, -⟩) | h := hr
  · exact hq.mem_freeVertices_iff h.1 h.2.1 h.2.2
  · exact iff_of_false (fun h => (hA.freeVertices_subset_inner h).1 ⟨k, x, hx⟩)
      fun h => (hB.freeVertices_subset_inner h).1 ⟨k, y, hy⟩
  · exact iff_of_false (fun h1 => h.1 (.inl (hA.freeVertices_subset_inner h1)))
      fun h1 => h.2 (.inl (hB.freeVertices_subset_inner h1))

/-- Matched edges are both seen or both not. -/
theorem RespectsBoundary.seen_adj_iff {c c' r}
    (hr : MatchesDarts j hA.tree hB.tree (hA.Matches hB j q β ν ν') c c' r) :
    hA.seen.Adj c.1 c.2 ↔ hB.seen.Adj c'.1 c'.2 :=
  and_congr (iff_of_true hr.1 hr.2.1) <|
    and_congr (hq.mem_freeVertices_iff_of_matches hr.2.2.1).not
      (hq.mem_freeVertices_iff_of_matches hr.2.2.2.1).not

end Matching

variable {Λ : Type*} {Q P P' : Λ → Type} {W W' : Type} [MulAction (FundamentalGroup A.carrier a) W]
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
  [PathConnectedSpace A.carrier] [LocallyPathConnectedSpace A.carrier]
  [PathConnectedSpace B.carrier] [LocallyPathConnectedSpace B.carrier]
  {F : TopBandFamily A.carrier} {F' : TopBandFamily B.carrier}

/-- **The exchange of the seen parts.**  If two manifolds have common completions of their marks and
pieces, then the path classes of their seen parts correspond, with the groups of the frontiers and
the pieces at the boundary. -/
theorem exists_arcEquiv_seen [Finite (orbitRel.Quotient (FundamentalGroup A.carrier a) W)]
    [∀ l, Finite (orbitRel.Quotient (FundamentalGroup A.carrier a) (P l))]
    (hp : hA.IsMarked p K R r ν near torus) (hp' : hB.IsMarked p' K R r ν' near' torus')
    (h : ∀ {ι : Type} [Fintype ι] (k : ι → Λ), ∃ j q β, IsMarkedCompletion (p.comp k).total
      (fun k => peripheral (boundaryInclusion A) (g k)) (fun k z => .inl (m k z)) (p'.comp k).total
      (fun k => peripheral (boundaryInclusion B) (d k)) (fun k z => .inl (n k z)) j q β ∧
        hA.RespectsBoundary hB (fun v => .inl (ν v)) (fun v => .inl (near v))
          (fun v => .inl (ν' v)) (fun v => .inl (near' v)) j q β)
    (hF : IsPartFamily (torusBoundary_subset_compl hA.range_subset_interior) hA.seen F)
    (hF' : IsPartFamily (torusBoundary_subset_compl hB.range_subset_interior) hB.seen F') :
    ∃ φ : ArcEquiv (boundaryPartMap A F) (boundaryPartMap B F'),
      (∀ t D, D.map (φ.groupEquiv t).toMonoidHom ∈
          arcSubgroups (interMap F'.ends (boundaryPart B F')) (boundaryPartMap B F' t) ↔
        D ∈ arcSubgroups (interMap F.ends (boundaryPart A F)) (boundaryPartMap A F t)) ∧
      ∀ {E : TopBandFamily A.carrier} {E' : TopBandFamily B.carrier} (hE : IsOuterBands C E)
        (hE' : IsOuterBands D E') (φ₀ : ArcEquiv (boundaryPartMap A E) (boundaryPartMap B E')),
        ArcEquiv.Extends (σ := boundaryPartMap A E) (σ' := boundaryPartMap B E')
          (ε := .inclusion (hF.boundaryPart_subset hE))
          (ε' := .inclusion (hF'.boundaryPart_subset hE')) φ φ₀ := by
  have := hA.residuallyFinite
  have := hB.residuallyFinite
  obtain ⟨t₁, ht₁, h₁⟩ := hp.exists_finite
  obtain ⟨t₂, ht₂, h₂⟩ := hp'.exists_finite
  obtain ⟨l, k, -, hk⟩ := (ht₁.union ht₂).fin_param
  obtain ⟨j, q, β, hj, hq⟩ := h fun i : Option (Fin l) => i.elim κ k
  have := finite_orbits_sum (X := FundamentalGroup A.carrier a) (W := W)
    (P := fun i : Option (Fin l) => P (i.elim κ k))
  obtain ⟨hD, hφ⟩ := isDartMatching_of_isMarkedCompletion (h₁ k (hk ▸ subset_union_left))
    (h₂ k (hk ▸ subset_union_right)) hj (fun k v => hq.exists_right k) fun k v' => hq.exists_left k
  exact hD.exists_arcEquiv hA hB (fun k l hkl => ((Quotient.out_eq k).symm.trans
      (ConnectedComponents.coe_eq_coe'.2 hkl).symm).trans (Quotient.out_eq l)) hF hF'
    hq.seen_adj_iff hj.isCompletionMap.injective fun k v hv => hφ v fun v' r hin hr t ht hfr =>
      (hA.notMem_freeVertices_of_reachable hv
        ((hq.mem_freeVertices_iff_of_matches hr).2 ⟨t, ht, hfr⟩)).elim

end Sides

end UniversalPairing.IsTorusSide
