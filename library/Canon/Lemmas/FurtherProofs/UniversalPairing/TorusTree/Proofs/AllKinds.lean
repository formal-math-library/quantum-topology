/-
Recognition of a three-manifold over a surface by common completions with all kinds of pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.TypedKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.CommonPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.MarkedSides

/-!
# Recognition by all kinds of pieces

Two irreducible three-manifolds have the same incompressible boundary and are cut along tori.  They
have marks next to their tori and pieces of infinitely many kinds.  For every finite family of these
kinds there is a common profinite completion over the components of the boundary, which respects the
marks next to the tori at the boundary.  Each of the manifolds needs finitely many kinds only, so
they are equivalent relative to their boundary.

## Main definitions

* `UniversalPairing.IsTorusSide.freeVertices`: the Seifert vertices away from the boundary.
* `UniversalPairing.IsTorusSide.RespectsBoundary`: completions that respect the boundary.

## Main results

* `UniversalPairing.IsTorusSide.equiv_of_forall_isMarkedCompletion`: the equivalence.
-/

noncomputable section

open Set MulAction FieldTheoryResults.UniversalPairing
open BordismB (SigmaManifold)
open Canon (Piece TwoSidedCut)

namespace UniversalPairing.IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A B : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {D : TwoSidedCut B.carrier} {a : A.carrier} {b : B.carrier}
  {g : ∀ k : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out k))}
  {d : ∀ k : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out k))}

/-- **The free Seifert vertices** of the tree of a manifold that is cut along tori: no loop in the
boundary has a power in common with the fibre. -/
def freeVertices (hA : IsTorusSide C g) :
    Set (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :=
  {v | ∃ t : FundamentalGroup A.carrier a, IsSeifertVertex hA.tree v t ∧
    ∀ e : Piece a (range (boundaryInclusion A)),
      ¬ (PowerClass.mk t).Meets (stabilizer (FundamentalGroup A.carrier a) e)}

variable {W W' : Type} [MulAction (FundamentalGroup A.carrier a) W]
  [MulAction (FundamentalGroup B.carrier b) W']
  {ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W}
  {near torus : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
    (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W}
  {ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W'}
  {near' torus' : (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) ×
    (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) → W'}

/-- **A common completion respects the boundary** when the elements `q k` match the edges at the
boundary with the marks next to them, and when free Seifert vertices correspond to free ones. -/
structure RespectsBoundary (hA : IsTorusSide C g) (hB : IsTorusSide D d)
    (ν : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → W)
    (near : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
      (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) → W)
    (ν' : Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier) → W')
    (near' : (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) ×
      (Piece b D.surfaceᶜ ⊕ Piece b (torusBoundary B.carrier)) → W')
    (j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a))
    (q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a))
    (β : ∀ k, W' → OrbitQuotient W (permKernel (FundamentalGroup A.carrier a) k)) : Prop where
  exists_right k {v} : hA.tree.Adj (hA.vertex k) v → ∃ v', hB.tree.Adj (hB.vertex k) v' ∧
    Corresponds β (near' (hB.vertex k, v')) (near (hA.vertex k, v)) (q k) ∧
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k)
  exists_left k {v'} : hB.tree.Adj (hB.vertex k) v' → ∃ v, hA.tree.Adj (hA.vertex k) v ∧
    Corresponds β (near' (hB.vertex k, v')) (near (hA.vertex k, v)) (q k) ∧
      CarriesStabilizer (toPermLimit _) j (hA.vertex k, v) (hB.vertex k, v') (q k)
  mem_freeVertices_iff {v v' r} : v ∈ hA.inner → v' ∈ hB.inner → Corresponds β (ν' v') (ν v) r →
    (v ∈ hA.freeVertices ↔ v' ∈ hB.freeVertices)

variable {Λ : Type*} {Q P P' : Λ → Type} [∀ l, MulAction (FundamentalGroup A.carrier a) (P l)]
  [∀ l, MulAction (FundamentalGroup B.carrier b) (P' l)]
  {p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup A.carrier a) W P}
  {p' : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup B.carrier b) W' P'}
  {M : ConnectedComponents S.carrier → Type} {m : ∀ k, M k → W} {n : ∀ k, M k → W'} {K R : Set Λ}
  {κ : Λ} {r : Q κ} [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] [Nonempty S.carrier]

/-- **Recognition by common completions for all finite families of kinds.** -/
theorem equiv_of_forall_isMarkedCompletion
    [Finite (orbitRel.Quotient (FundamentalGroup A.carrier a) W)]
    [∀ l, Finite (orbitRel.Quotient (FundamentalGroup A.carrier a) (P l))]
    {hA : IsTorusSide C g} {hB : IsTorusSide D d} (hp : hA.IsMarked p K R r ν near torus)
    (hp' : hB.IsMarked p' K R r ν' near' torus')
    (h : ∀ {ι : Type} [Fintype ι] (k : ι → Λ), ∃ j q β, IsMarkedCompletion (p.comp k).total
      (fun k => peripheral (boundaryInclusion A) (g k)) (fun k z => .inl (m k z)) (p'.comp k).total
      (fun k => peripheral (boundaryInclusion B) (d k)) (fun k z => .inl (n k z)) j q β ∧
        hA.RespectsBoundary hB (fun v => .inl (ν v)) (fun v => .inl (near v))
          (fun v => .inl (ν' v)) (fun v => .inl (near' v)) j q β)
    (htype : ∀ v ∈ hB.freeVertices,
      HasTypedPiece p p' hA.tree hB.tree hA.freeVertices ν ν' v) : A.Equiv B := by
  have := hB.infinite
  have := secondCountableTopology_carrier B
  have := hB.isTorusTree.finite_orbits
  obtain ⟨t₁, ht₁, h₁⟩ := hp.exists_finite
  obtain ⟨t₂, ht₂, h₂⟩ := hp'.exists_finite
  obtain ⟨t₃, ht₃, h₃⟩ := HasTypedPiece.exists_finite (A := p) (B := p') (T := hA.tree)
    (R := hA.freeVertices) (ν := ν) (fun x _ _ => hB.isTorusTree.smul_adj x)
    hp'.isSeifertMarking.isVertexMark
  obtain ⟨l, k, -, hk⟩ := ((ht₁.union ht₂).union ht₃).fin_param
  obtain ⟨j, q, β, hj, hq⟩ := h fun i : Option (Fin l) => i.elim κ k
  have := finite_orbits_sum (X := FundamentalGroup A.carrier a) (W := W)
    (P := fun i : Option (Fin l) => P (i.elim κ k))
  refine equiv_of_isMarkedCompletion
    (h₁ k (hk ▸ subset_union_left.trans subset_union_left))
    (h₂ k (hk ▸ subset_union_right.trans subset_union_left)) hj (fun k v => hq.exists_right k)
    (fun k v' => hq.exists_left k) fun v v' r hv hvv t ht hf => ?_
  obtain ⟨hv', hr⟩ : v' ∈ hB.inner ∧ Corresponds β (.inl (ν' v')) (.inl (ν v)) r := by
    rcases hvv with (h | ⟨k, x, _, hx, -⟩) | h
    exacts [h.2, (hv.1 ⟨k, x, hx⟩).elim, (h.1 (.inl hv)).elim]
  refine (h₃ (fun i : Option (Fin l) => i.elim κ k) ((hk ▸ subset_union_right).trans ?_) v' hv'
    (htype v' ⟨t, ht, hf⟩)).mono
      (singleton_subset_iff.2 ((hq.mem_freeVertices_iff hv hv' hr).2 ⟨t, ht, hf⟩))
  rintro _ ⟨i, rfl⟩
  exact ⟨some i, rfl⟩

end UniversalPairing.IsTorusSide
