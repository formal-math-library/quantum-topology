/-
The marks next to the tori of a part of a closed manifold, and the pieces at these tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeFields
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FibreEdges
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.KindPieces

/-!
# The marks next to the tori of a part

A manifold with boundary is cut along tori, and it is a part of a closed manifold.  The pieces of
the closed manifold next to the tori are seen in the part.

## Main results

* `UniversalPairing.IsTorusSide.isEndFootprint`: the pieces in the interior of the part.
* `UniversalPairing.IsTorusSide.isEdgeMarking`: the marks next to the tori.
-/

open Function MulAction BordismB FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

section Side

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g) [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {Γ U Q : Type} [Group Γ] [MulAction Γ U] [MulAction Γ Q] {f : FundamentalGroup A.carrier a →* Γ}
  {R : SimpleGraph U}
  {u : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) →
    Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → U}
  {r : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) → Q} {κ : U → Q}

include h in
/-- **The piece at an inner vertex** is next to its tori. -/
theorem IsTorusSide.isEndFootprint (hf : Injective f) (hs : IsSideMap f h.tree R u r κ)
    (hR : IsTorusTree Γ R)
    (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
    (hsolid : ∀ v ∈ h.inner, IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v →
      IsSolidPiece ((stabilizer (FundamentalGroup A.carrier a) v).map f))
    {d : (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) ×
      (Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier))} (hd : h.tree.Adj d.1 d.2)
    (hv : d.1 ∈ h.inner) : IsEndFootprint f R u d (pieceFootprint (stabilizer _ d.1)) := by
  obtain ⟨m, hm, h1⟩ := h.exists_footprint_eq hf hsolid hv
  refine ⟨h.isVisible_pieceFootprint hv, m, ?_, hm⟩
  rcases h1 with ⟨hK, rfl⟩ | ⟨t, ht, hc, rfl⟩
  · exact hs.stabilizer_eq_of_isSolidPiece h.isTorusTree hR hV hd hK
  · exact hs.exists_isSeifertVertex hR hf h.isTorusTree hV ht hd

end Side

section Marking

variable {G Γ V U Q : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {M : Set (Footprint G)} [MulAction G M] {E : EdgeMarks V M} {L : Set V}
  {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q} {Λ : Type*} {Q' P : Λ → Type*}
  [∀ l, MulAction G (P l)] {A : PieceMarking (fun _ : Λ => Bool) Q' (Fin 3) G M P} {K : Set Λ}

/-- **The marks next to the tori of a part** and the pieces at these tori. -/
theorem IsSideTree.isEdgeMarking (h : IsSideTree f E L R u r κ)
    (hM : ∀ m : Mark Γ, (m.footprint f).IsVisible → m.footprint f ∈ M)
    (hsmul : ∀ (x : G) (w : M), (x • w).1 = x • w.1) (hA : ∀ w, A.col w = w.1.colour) {w : M}
    (hnear : ∀ d, E.near d = nearMark f R u d w) (htorus : ∀ d, E.torus d = torusMark f R u d w)
    (hmem : ∀ (x : G) {v : V}, v ∈ E.inner ∪ E.outer → x • v ∈ E.inner ∪ E.outer)
    (hinner : ∀ {d : V × V}, E.tree.Adj d.1 d.2 → d.1 ∈ E.inner → E.near d = E.mark d.1)
    (hfibre : ∀ {d e : V × V}, E.IsOpposite d e → d.1 ∈ E.outer → A.col (E.near d) = 0 →
      E.near d = E.near e ∧ e.1 ∈ E.inner ∨
        ∀ x : G, x • E.near d = E.near d → stabilizer G (x • d) = stabilizer G d)
    (hdart : ∀ {d e : V × V}, E.IsOpposite d e → A.col (E.near d) = 1 → ∃ l ∈ K, ∃ w : P l,
      Set.range (fun q => A.val l q w) = stabilizer G d ∧ A.op l false w = E.near d ∧
        A.op l true w = E.far A.col d e)
    (htor : ∀ {d e : V × V}, E.IsOpposite d e → A.col (E.near d) = 0 → A.col (E.near e) = 0 →
      E.near d ≠ E.near e → ∃ l ∈ K, ∃ w : P l,
        Set.range (fun q => A.val l q w) = stabilizer G d ∧
          (A.op l false w = E.near d ∧ A.op l true w = E.near e ∨
            A.op l false w = E.near e ∧ A.op l true w = E.near d))
    (hedge : ∀ {l : Λ}, l ∈ K → ∀ w : P l, ∃ d e, E.IsOpposite d e ∧ E.near d ≠ E.near e ∧
      (A.col (E.near d) = 0 → A.col (E.near e) = 0) ∧
        Set.range (fun q => A.val l q w) = stabilizer G d ∧ A.op l false w = E.near d ∧
          A.op l true w = E.far A.col d e) : IsEdgeMarking A K E := by
  have hn : ∀ {d : V × V}, E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer →
      (E.near d).1 = nearFootprint f R u d := fun hd h1 => by
    rw [hnear, h.coe_nearMark hM w hd h1]
  have hc : ∀ {d : V × V}, E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer →
      A.col (E.near d) = (nearFootprint f R u d).colour := fun hd h1 => by rw [hA, hn hd h1]
  have hx : ∀ (x : G) {d : V × V}, E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer →
      (x • E.near d = E.near d ↔ x • nearFootprint f R u d = nearFootprint f R u d) :=
    fun x d hd h1 => by rw [Subtype.ext_iff, hsmul, hn hd h1]
  refine ⟨fun x d hd h1 => ?_, fun x d hd h1 => ?_, hinner, fun {d} hd h1 h2 => ?_, hfibre,
    fun {d e} hde h2 => ?_, fun {d e} hde hd he => ?_, hdart, htor, hedge⟩
  · rw [hnear, hnear, h.nearMark_smul hM w hsmul x hd h1 (hmem x h1)]
  · rw [htorus, htorus, h.torusMark_smul hM w hsmul x hd h1 (hmem x h1)]
  · simp only [hx _ hd h1]
    exact h.solid hd (hc hd h1 ▸ h2)
  · rw [hc hde.adj_left hde.mem_left] at h2
    obtain ⟨h3, h4, h5⟩ := h.leaf hde h2
    refine ⟨h.leaf_subset h3, ?_, (hc hde.adj_right hde.mem_right).trans h5⟩
    refine Subtype.ext ?_
    rw [hn hde.adj_left hde.mem_left, htorus, h.coe_torusMark hM w hde (h2 ▸ by decide)
      (h5 ▸ by decide), h4]
  · rw [hc hde.adj_left hde.mem_left] at hd
    rw [hc hde.adj_right hde.mem_right] at he
    have h1 := h.stabilizer_eq hde
    have h2 : (E.torus d).1 = torusFootprint d := by rw [htorus, h.coe_torusMark hM w hde hd he]
    have h3 : (E.torus e).1 = torusFootprint e := by
      rw [htorus, h.coe_torusMark hM w hde.symm he hd]
    refine ⟨Subtype.ext ?_, by rw [hA, h2]; rfl, fun x hx => ?_⟩
    · rw [h2, h3, torusFootprint, torusFootprint, h1]
    · have h4 := congrArg (fun t => t.1.keeper) hx
      simp only [hsmul, h2, ← torusFootprint_smul] at h4
      exact h4

end Marking

section Part

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {x y : Bool} [∀ x, ConnectedSpace (A x).carrier]
  {C : TwoSidedCut (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} (h : IsTorusSide C (g x))
  (hA : MarksAgree A) {α : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h₀ : (A x).IsUnionAlong (A y) α β X i j) {w : sideMarks a x}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  {U Q : Type} [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) U]
  [MulAction (FundamentalGroup X.carrier (unionLeft h₀ (a x))) Q] {R : SimpleGraph U}
  {L : Set (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}
  {u : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) →
    Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → U}
  {r : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → Q} {κ : U → Q}
  (hs : IsSideTree (FundamentalGroup.map (unionLeft h₀) (a x))
    (h.edgeMarks (h.innerMark w) near torus) L R u r κ)
  (hnear : ∀ d, near d = nearMark (FundamentalGroup.map (unionLeft h₀) (a x)) R u d w)
include hA hs hnear

/-- The mark next to a torus at an inner vertex is that of the vertex. -/
theorem IsTorusSide.near_eq
    {d : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
      (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}
    (hd : h.tree.Adj d.1 d.2) (hv : d.1 ∈ h.inner) : near d = h.innerMark w d.1 := by
  have hi := hA.injective_map (isPart_left h₀)
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨_, _, _, _, h₀⟩
  refine Subtype.ext ?_
  rw [hnear, hs.coe_nearMark (M := sideMarks a x)
    (fun m hm => ⟨hm, X, _, isPart_left h₀, m, rfl⟩) w hd (.inl hv), h.coe_innerMark w hv,
    (h.isEndFootprint (hi _) hs.isSideMap hs.isTorusTree hs.mem_or
      (fun v hv hl => h.isSolidPiece_map h₀ hi hv hl) hd hv).nearFootprint_eq]

variable (htorus : ∀ d, torus d = torusMark (FundamentalGroup.map (unionLeft h₀) (a x)) R u d w)
  {Λ : Type*} {Q' P : Λ → Type*} [∀ l, MulAction (FundamentalGroup (A x).carrier (a x)) (P l)]
  {p : PieceMarking (fun _ : Λ => Bool) Q' (Fin 3) (FundamentalGroup (A x).carrier (a x))
    (sideMarks a x) P} {K : Set Λ} (hp : ∀ w, p.col w = w.1.colour)
include htorus hp

/-- **The marks next to the tori of a part of a union** and the pieces at these tori. -/
theorem IsTorusSide.isEdgeMarking
    (hdart : ∀ {d e}, (h.edgeMarks (h.innerMark w) near torus).IsOpposite d e →
      p.col (near d) = 1 → ∃ l ∈ K, ∃ z : P l,
        Set.range (fun q => p.val l q z) = stabilizer (FundamentalGroup (A x).carrier (a x)) d ∧
          p.op l false z = near d ∧
            p.op l true z = (h.edgeMarks (h.innerMark w) near torus).far p.col d e)
    (htor : ∀ {d e}, (h.edgeMarks (h.innerMark w) near torus).IsOpposite d e →
      p.col (near d) = 0 → p.col (near e) = 0 → near d ≠ near e → ∃ l ∈ K, ∃ z : P l,
        Set.range (fun q => p.val l q z) = stabilizer (FundamentalGroup (A x).carrier (a x)) d ∧
          (p.op l false z = near d ∧ p.op l true z = near e ∨
            p.op l false z = near e ∧ p.op l true z = near d))
    (hedge : ∀ {l : Λ}, l ∈ K → ∀ z : P l, ∃ d e,
      (h.edgeMarks (h.innerMark w) near torus).IsOpposite d e ∧ near d ≠ near e ∧
        (p.col (near d) = 0 → p.col (near e) = 0) ∧
          Set.range (fun q => p.val l q z) = stabilizer (FundamentalGroup (A x).carrier (a x)) d ∧
            p.op l false z = near d ∧
              p.op l true z = (h.edgeMarks (h.innerMark w) near torus).far p.col d e) :
    IsEdgeMarking p K (h.edgeMarks (h.innerMark w) near torus) := by
  have hM : ∀ m : Mark (FundamentalGroup X.carrier (unionLeft h₀ (a x))),
      (m.footprint (FundamentalGroup.map (unionLeft h₀) (a x))).IsVisible →
        m.footprint (FundamentalGroup.map (unionLeft h₀) (a x)) ∈ sideMarks a x :=
    fun m hm => ⟨hm, X, _, isPart_left h₀, m, rfl⟩
  refine hs.isEdgeMarking (w := w) hM (fun _ _ => rfl) hp hnear htorus
    (fun y v hv => hv.imp (h.smul_mem_inner y) (smul_mem_boundaryVertices y))
    (h.near_eq hA h₀ hs hnear) (fun {d e} hde hd h0 => ?_) hdart htor hedge
  have h1 : (near d).1 = _ := (congrArg Subtype.val (hnear d)).trans
    (hs.coe_nearMark hM w hde.adj_left hde.mem_left)
  rw [hp] at h0
  obtain ⟨τ, hτ, hτ1, hm⟩ := hs.isSideMap.exists_mem_of_colour_eq_zero hde.adj_left
    ((congrArg Footprint.colour h1).symm.trans h0)
  exact h.near_eq_or_stabilizer_smul_eq hA hde hd (h.near_eq hA h₀ hs hnear hde.adj_right)
    ⟨τ, hτ, hτ1, h0, h1 ▸ hm⟩

end Part

end UniversalPairing
