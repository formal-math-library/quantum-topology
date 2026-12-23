/-
Pieces with types at the free Seifert vertices of a manifold over a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.KindPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SidePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.SeenBands
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.TypedPieces

/-!
# Pieces with types at free Seifert vertices

Two three-manifolds have the same boundary `S` and are cut along tori.  A Seifert vertex is free
when no power of its fibre is freely homotopic to a loop in `S`.  On the other side of a torus of
such a vertex there is another mark.  So a solid piece with this torus or the torus between the two
fibre classes is a piece that sees the class of the vertex.  With the type of the class it knows the
invariants of all free vertices.

## Main results

* `UniversalPairing.UnionMarks.hasTypes`: the free pieces of the unions, sorted by their types.
* `UniversalPairing.IsTorusSide.hasTypedPiece`: pieces that know the free vertices.
* `UniversalPairing.IsTorusSide.hasTypedPiece_typedPieces`: such pieces in closed unions.
-/

noncomputable section

open Function MulAction Set BordismB FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

section Types

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}
  {M : ConnectedComponents S.carrier → Type} {R : Type} {s t : R → ConnectedComponents S.carrier}
  {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} {U : UnionMarks marks W} {y₀ : Bool → Bool}
  {a₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A (y₀ x)).carrier}
  {X₀ : Bool → ClosedOrientedManifold (m + 1)} {i₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  {j₀ : ∀ x, (A (y₀ x)).carrier → (X₀ x).carrier}
  {h₀ : ∀ x, (A x).IsUnionAlong (A (y₀ x)) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)}
  {F : ∀ (k : TypedKind) x, FreePieces (W x) Bool k.Index} {x y : Bool}
  {φ : (W x).Pt → FundamentalGroup (A x).carrier (W x).base → Prop}
  {φ' : (W y).Pt → FundamentalGroup (A y).carrier (W y).base → Prop}

/-- **The free pieces of a union have types.** -/
theorem UnionMarks.hasTypes (hF : ∀ k : TypedKind, k ≠ .all .fibre → ∀ x,
      F k x = U.freePieces k.pieces (h₀ x))
    (hφ : ∀ w z, (U.mark (isPart_left (h₀ x)) w).IsFibre
      (FundamentalGroup.map (unionLeft (h₀ x)) (W x).base z) → φ w z)
    (hφ' : ∀ w z, φ' w z → (U.mark (isPart_left (h₀ y)) w).IsFibre
      (FundamentalGroup.map (unionLeft (h₀ y)) (W y).base z)) {k : PieceKind} (hk : k ≠ .fibre) :
    HasTypes (FreePieces.marking fun k => F k x) (FreePieces.marking fun k => F k y)
      (FundamentalGroup.map (unionLeft (h₀ x)) (W x).base)
      (FundamentalGroup.map (unionLeft (h₀ y)) (W y).base) φ φ' (.all k) := by
  intro (T : SeifertType k.Index)
  have h1 := hF (.ofType k hk T) nofun
  have h2 := hF (.all k) fun e => hk (TypedKind.all.inj e)
  refine ⟨.ofType k hk T, id, ?_, ?_⟩
  · change ∀ p : (F (.ofType k hk T) x).Pt, φ ((F (.ofType k hk T) x).op T.mark p)
      ((F (.ofType k hk T) x).val T.fibre p) ∧ HasSeifertType T.orientable T.genus T.order T.slope
        (FundamentalGroup.map (unionLeft (h₀ x)) _ ((F (.ofType k hk T) x).val T.fibre p))
        (FundamentalGroup.map (unionLeft (h₀ x)) _ ((F (.ofType k hk T) x).val T.circle p))
    rw [h1]
    rintro ⟨⟨⟨q, hT, hT'⟩, w, v⟩, hw, hv, -⟩
    have hm : k.pieces.op T.mark q = U.mark (isPart_left (h₀ x)) (w T.mark) := hw T.mark
    have hf : k.pieces.val T.fibre q = FundamentalGroup.map (unionLeft (h₀ x)) _ (v T.fibre) :=
      hv T.fibre
    have hc : k.pieces.val T.circle q = FundamentalGroup.map (unionLeft (h₀ x)) _ (v T.circle) :=
      hv T.circle
    rw [hf, hm] at hT
    rw [hf, hc] at hT'
    exact ⟨hφ _ _ hT, hT'⟩
  · change ∀ p : (F (.all k) y).Pt, φ' ((F (.all k) y).op T.mark p) ((F (.all k) y).val T.fibre p) →
      HasSeifertType T.orientable T.genus T.order T.slope
        (FundamentalGroup.map (unionLeft (h₀ y)) _ ((F (.all k) y).val T.fibre p))
        (FundamentalGroup.map (unionLeft (h₀ y)) _ ((F (.all k) y).val T.circle p)) →
      ∃ p' : (F (.ofType k hk T) y).Pt,
        (∀ o, (F (.ofType k hk T) y).op o p' = (F (.all k) y).op o p) ∧
          ∀ q : k.Index, (F (.ofType k hk T) y).val q p' = (F (.all k) y).val q p
    rw [h1, h2]
    rintro ⟨⟨q, w, v⟩, hw, hv, hfree⟩ h3 h4
    have hm : k.pieces.op T.mark q = U.mark (isPart_left (h₀ y)) (w T.mark) := hw T.mark
    have hf : k.pieces.val T.fibre q = FundamentalGroup.map (unionLeft (h₀ y)) _ (v T.fibre) :=
      hv T.fibre
    have hc : k.pieces.val T.circle q = FundamentalGroup.map (unionLeft (h₀ y)) _ (v T.circle) :=
      hv T.circle
    refine ⟨⟨⟨⟨q, ?_, ?_⟩, w, v⟩, hw, hv, hfree⟩, fun _ => rfl, fun _ => rfl⟩
    · rw [hf, hm]
      exact hφ' _ _ h3
    · rw [hf, hc]
      exact h4

end Types

section Vertices

variable {S : BordismB.ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {x y : Bool}
  [ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x))
  {w : sideMarks a x} {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
  {t : FundamentalGroup (A x).carrier (a x)}

/-- The fibres of the mark of a Seifert vertex. -/
theorem IsTorusSide.isFibre_innerMark_iff (ht : IsSeifertVertex h.tree v t)
    {z : FundamentalGroup (A x).carrier (a x)} :
    (h.innerMark w v).1.IsFibre z ↔ PowerClass.mk z = .mk t := by
  rw [h.coe_innerMark w (h.mem_inner ht), h.pieceFootprint_of_isSeifertVertex ht]
  exact and_iff_right rfl

variable [ConnectedSpace (A y).carrier] {D : TwoSidedCut (A y).carrier} (h' : IsTorusSide D (g y))
  {w' : sideMarks a y} (hA : MarksAgree A)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)) {Λ : Type*}
  {Q P P' : Λ → Type} [∀ l, MulAction (FundamentalGroup (A x).carrier (a x)) (P l)]
  [∀ l, MulAction (FundamentalGroup (A y).carrier (a y)) (P' l)]
  {p : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup (A x).carrier (a x))
    (sideMarks a x) P}
  {p' : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) (FundamentalGroup (A y).carrier (a y))
    (sideMarks a y) P'} {Γ Γ' : Type} [Group Γ] [Group Γ']
  {f : FundamentalGroup (A x).carrier (a x) →* Γ} {f' : FundamentalGroup (A y).carrier (a y) →* Γ'}
  {K : Set Λ} {near torus : (Piece (a y) D.surfaceᶜ ⊕ Piece (a y) (torusBoundary (A y).carrier)) ×
    (Piece (a y) D.surfaceᶜ ⊕ Piece (a y) (torusBoundary (A y).carrier)) → sideMarks a y}

include hA hinj in
/-- **Pieces with types at free Seifert vertices.** -/
theorem IsTorusSide.hasTypedPiece (hf : Injective f) (hf' : Injective f')
    (hcl : ∀ {v t}, v ∈ h.freeVertices → IsSeifertVertex h.tree v t →
      IsClassVertex h.tree v f (.mk (f t)))
    (hcl' : ∀ {v t}, v ∈ h'.freeVertices → IsSeifertVertex h'.tree v t →
      IsClassVertex h'.tree v f' (.mk (f' t)))
    (hK : ∀ l ∈ K, HasTypes p p' f f' (fun w z => w.1.IsFibre z) (fun w z => w.1.IsFibre z) l)
    (hp : IsEdgeMarking p' K (h'.edgeMarks (h'.innerMark w') near torus))
    (hcol : ∀ w, p'.col w = w.1.colour)
    (hnear : ∀ k b, h'.tree.Adj (h'.vertex k) b → p'.col (near (h'.vertex k, b)) = 0 →
      ∃ (z : FundamentalGroup (A y).carrier (a y)) (l : _) (u : seamMarks g l),
        z • seamMark g hA hinj y l u = near (h'.vertex k, b))
    {v} (hv : v ∈ h'.freeVertices) :
    HasTypedPiece p p' h.tree h'.tree h.freeVertices (h.innerMark w) (h'.innerMark w') v := by
  obtain ⟨t, ht, hfree⟩ := id hv
  have hc := hcl' hv ht
  replace hv := h'.mem_inner ht
  obtain ⟨b, hb⟩ := h'.exists_adj hv
  have hs := h'.isSeparated (E := h'.edgeMarks (h'.innerMark w') near torus) rfl rfl rfl
    isCompletionMap_toPermLimit
  obtain ⟨e, he⟩ := hs.exists_opposite (d := (v, b)) ⟨hb, .inl hv⟩
  have hd : near (v, b) = h'.innerMark w' v := hp.near_eq (d := (v, b)) hb hv
  have hF : (h'.innerMark w' v).1.IsFibre t := (h'.isFibre_innerMark_iff ht).2 rfl
  have hd0 : p'.col (near (v, b)) = 0 := by rw [hd, hcol, hF.1]
  -- on the other side there is another mark
  have hne : near (v, b) ≠ near e := fun hn => by
    rcases he.mem_right with h1 | ⟨k, z, hz⟩
    · have h2 : near e = h'.innerMark w' e.1 := hp.near_eq he.adj_right h1
      exact he.ne ((h'.isVertexMark_innerMark w').injOn hv h1 (hd.symm.trans (hn.trans h2)))
    · have h1 : e = z • (h'.vertex k, z⁻¹ • e.2) := Prod.ext hz.symm (smul_inv_smul z e.2).symm
      have h2 : h'.tree.Adj (h'.vertex k) (z⁻¹ • e.2) := by
        have h3 := h'.isTorusTree.smul_adj z⁻¹ he.adj_right
        rwa [← hz, inv_smul_smul] at h3
      have h3 : near e = z • near (h'.vertex k, z⁻¹ • e.2) :=
        (congrArg near h1).trans (hp.near_smul z h2 (.inr ⟨k, 1, one_smul _ _⟩))
      obtain ⟨z', l, u, hu⟩ := hnear k _ h2 (by rw [← p'.col_smul z, ← h3, ← hn, hd0])
      obtain ⟨r, hr⟩ := (h'.exists_smul_seamMark_iff g hA hinj w' hv ht).1
        ⟨z * z', l, u, by rw [mul_smul, hu, ← h3, ← hn, hd]⟩
      exact hfree r hr
  have key : ∀ {l o} {q : P' l}, l ∈ K → p'.op l o q = near (v, b) →
      range (fun z => p'.val l z q) = stabilizer (FundamentalGroup (A y).carrier (a y)) (v, b) →
      HasTypedPiece p p' h.tree h'.tree h.freeVertices (h.innerMark w) (h'.innerMark w') v :=
    fun {l o q} hl ho hq => by
      refine (hK l hl).hasTypedPiece hf hf' (fun x _ _ => h.isTorusTree.smul_adj x)
        (fun x _ _ => h'.isTorusTree.smul_adj x) (fun v hv => ?_) ht hc hF hb (ho.trans hd)
        fun z hz hzb => hq.ge (show z • (v, b) = (v, b) from Prod.ext hz hzb)
      obtain ⟨t, ht, -⟩ := id hv
      exact ⟨t, ht, hcl hv ht, fun x => (h.isFibre_innerMark_iff ht).1⟩
  obtain h0 | h1 | h2 : p'.col (near e) = 0 ∨ p'.col (near e) = 1 ∨ p'.col (near e) = 2 := by
    generalize p'.col (near e) = c
    decide +revert
  · obtain ⟨l, hl, q, hq, ho | ho⟩ := hp.exists_torus he hd0 h0 hne
    exacts [key hl ho.1 hq, key hl ho.2 hq]
  · obtain ⟨l, hl, q, hq, -, ho⟩ := hp.exists_dart he.symm h1
    exact key hl (ho.trans (if_pos hd0)) (hq.trans (congrArg SetLike.coe (hs.stabilizer_eq he)))
  · exact absurd (hd0.symm.trans (hp.leaf he.symm h2).2.2) (by decide)

end Vertices

section Marking

variable {S : BordismB.ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)}
  (U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer))
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {X₀ : Bool → ClosedOrientedManifold 3} {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  (h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x))

variable [Nonempty S.carrier] {x y : Bool} [ConnectedSpace (A x).carrier]
  [ConnectedSpace (A y).carrier] {C : TwoSidedCut (A x).carrier} {D : TwoSidedCut (A y).carrier}
  {K : Set PieceKind}
  {near torus : (Piece (a y) D.surfaceᶜ ⊕ Piece (a y) (torusBoundary (A y).carrier)) ×
    (Piece (a y) D.surfaceᶜ ⊕ Piece (a y) (torusBoundary (A y).carrier)) → sideMarks a y}

/-- **Pieces with types at the free vertices** of two parts of closed unions. -/
theorem IsTorusSide.hasTypedPiece_typedPieces
    (h : IsTorusSide C (basedMarks g hA hinj hfin (s := s) (t := t) outer x).arc)
    (h' : IsTorusSide D (basedMarks g hA hinj hfin (s := s) (t := t) outer y).arc)
    (hirr : ∀ x, Manifold3.IsIrreducible (A x).carrier) (hX : ∀ x, IsToral (X₀ x))
    (hU : ∀ x (v : sideMarks a x), (U.mark (isPart_left (h₀ x)) v).footprint
      (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1) (hK : ∀ k ∈ K, k ≠ .fibre)
    (w : sideMarks a x) (w' : sideMarks a y)
    (hp : IsEdgeMarking (FreePieces.marking fun k => U.typedPieces h₀ k y) (.all '' K)
      (h'.edgeMarks (h'.innerMark (a := a) w') near torus))
    (hnear : ∀ k b, h'.tree.Adj (h'.vertex k) b → (near (h'.vertex k, b)).1.colour = 0 →
      ∃ (z : FundamentalGroup (A y).carrier (a y)) (l : _) (u : seamMarks g l),
        z • seamMark g hA hinj y l u = near (h'.vertex k, b))
    {v} (hv : v ∈ h'.freeVertices) :
    HasTypedPiece (FreePieces.marking fun k => U.typedPieces h₀ k x)
      (FreePieces.marking fun k => U.typedPieces h₀ k y) h.tree h'.tree h.freeVertices
      (h.innerMark (a := a) w) (h'.innerMark (a := a) w') v := by
  let _ (k : TypedKind) : MulAction (FundamentalGroup (A x).carrier (a x))
    (U.typedPieces h₀ k x).Pt := (U.typedPieces h₀ k x).action
  let _ (k : TypedKind) : MulAction (FundamentalGroup (A y).carrier (a y))
    (U.typedPieces h₀ k y).Pt := (U.typedPieces h₀ k y).action
  have hfib : ∀ x (v : sideMarks a x) (z : FundamentalGroup (A x).carrier (a x)),
      (U.mark (isPart_left (h₀ x)) v).IsFibre (FundamentalGroup.map (unionLeft (h₀ x)) (a x) z) ↔
        v.1.IsFibre z := fun x v z =>
    Mark.isFibre_footprint.symm.trans (iff_of_eq (congrArg (Footprint.IsFibre z) (hU x v)))
  exact IsTorusSide.hasTypedPiece (g := g) h h' hA hinj
    (p := FreePieces.marking fun k => U.typedPieces h₀ k x)
    (p' := FreePieces.marking fun k => U.typedPieces h₀ k y)
    (f := FundamentalGroup.map (unionLeft (h₀ x)) (a x))
    (f' := FundamentalGroup.map (unionLeft (h₀ y)) (a y))
    ((injective_map_union (h₀ x) (hinj _) (hinj _)).1 _)
    ((injective_map_union (h₀ y) (hinj _) (hinj _)).1 _)
    (fun hv => IsTorusSide.isClassVertex (g := g x) h (h₀ x) (hirr _) (hinj _) (hX _) hv)
    (fun hv => IsTorusSide.isClassVertex (g := g y) h' (h₀ y) (hirr _) (hinj _) (hX _) hv)
    (fun l hl => by
      obtain ⟨k, hk, rfl⟩ := hl
      exact U.hasTypes (fun k hk => U.typedPieces_eq h₀ hk) (fun w z => (hfib x w z).1)
        (fun w z => (hfib y w z).2) (hK k hk)) hp (fun _ => rfl) hnear hv

end Marking

end UniversalPairing
