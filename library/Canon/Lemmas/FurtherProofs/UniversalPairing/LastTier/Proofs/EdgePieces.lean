/-
The pieces at the tori of a part of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.BoundaryMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeMarking

/-!
# The pieces at the tori of a part

A manifold over a surface is cut along tori, and it is a part of its double.  Next to each torus
there are the marks of the pieces of the double on its two sides.  A solid piece sees the mark on
the other side or the torus itself, and two fibre classes see each other.  Of the marks at a torus
at the boundary only the one next to the torus is visible in the boundary.  So these pieces of the
double are free pieces of the part.

## Main results

* `UniversalPairing.IsTorusSide.exists_dart`: the dart of a solid piece next to a torus.
* `UniversalPairing.IsTorusSide.exists_torus`: the torus between two fibre classes.
-/

noncomputable section

open BordismB Function MulAction Set FieldTheoryResults.UniversalPairing
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

/-- The groups of the tori of a part are flats of the closed manifold. -/
theorem IsSideTree.isFlat {G Γ V U Q W : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U]
    [MulAction Γ Q] {f : G →* Γ} {E : EdgeMarks V W} {L : Set V} {R : SimpleGraph U} {u : V → V → U}
    {r : V → Q} {κ : U → Q} (h : IsSideTree f E L R u r κ) {d : V × V} (hd : E.tree.Adj d.1 d.2) :
    IsFlat ((stabilizer G d).map f) := by
  rw [← h.isSideMap.stabilizer_inf_eq hd]
  exact h.isTorusTree.isFlat h.mem_or h.not_isKleinVertex_of_adj (h.isSideMap.adj hd)

/-- The keepers of a mark of a part keep it. -/
theorem MarksAgree.smul_eq {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
    {a : ∀ x, (A x).carrier} {x : Bool} (hA : MarksAgree A) {w : sideMarks a x}
    {y : FundamentalGroup (A x).carrier (a x)} (hy : y ∈ w.1.keeper) : y • w = w := by
  obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  refine Subtype.ext ?_
  change y • w.1 = w.1
  rw [← footprint_sideMark hA (isPart_left h)] at hy ⊢
  exact Mark.smul_footprint_eq hy

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {X₀ : Bool → ClosedOrientedManifold 3}
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  {h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)} {x : Bool}
  [∀ x, ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x))
  {w : sideMarks a x}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  {V Q : Type}
  [MulAction (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x))) V]
  [MulAction (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x))) Q] {R : SimpleGraph V}
  {u : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) →
    Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → V}
  {r : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → Q} {κ : V → Q}
  (hs : IsSideTree (FundamentalGroup.map (unionLeft (h₀ x)) (a x))
    (h.edgeMarks (h.innerMark w) near torus) (range Sum.inr) R u r κ)
  (hnear : ∀ d, near d = nearMark (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d w)
  {d e : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}
include h hs hnear

/-- The marks next to tori have the footprints next to them. -/
theorem IsTorusSide.coe_near (hd : h.tree.Adj d.1 d.2)
    (h1 : d.1 ∈ h.inner ∪ boundaryVertices (FundamentalGroup (A x).carrier (a x)) h.vertex) :
    (near d).1 = nearFootprint (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d := by
  rw [hnear]
  exact hs.coe_nearMark (M := sideMarks a x)
    (fun m hm => ⟨hm, _, _, isPart_left (h₀ x), m, rfl⟩) w hd h1

variable (hde : (h.edgeMarks (h.innerMark w) near torus).IsOpposite d e)
include hde

/-- What keeps a fibre class next to a torus keeps the vertex, or its square keeps the torus. -/
theorem IsTorusSide.smul_eq_or_of_mem_keeper (hA : MarksAgree A) (h0 : (near d).1.colour = 0)
    (hne : near d ≠ near e) :
    (∀ y ∈ (near d).1.keeper, y • d.1 = d.1) ∨ ∀ y ∈ (near d).1.keeper, (y * y) • d = d := by
  have hd := h.coe_near hs hnear hde.adj_left hde.mem_left
  rcases hde.mem_left with h1 | h1
  · left
    rw [h.near_eq hA (h₀ x) hs hnear hde.adj_left h1, h.coe_innerMark w h1, keeper_pieceFootprint]
    exact fun _ hy => hy
  · obtain ⟨y, hy, hy1, hy'⟩ := hs.isSideMap.exists_mem_of_colour_eq_zero hde.adj_left (hd ▸ h0)
    refine .inr fun z hz => h.mul_self_smul_eq hde ?_
    exact (h.near_eq_or_stabilizer_smul_eq hA hde h1 (h.near_eq hA (h₀ x) hs hnear hde.adj_right)
      ⟨y, hy, hy1, h0, hd ▸ hy'⟩).resolve_left (fun h2 => hne h2.1) z (hA.smul_eq hz)

variable {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {J : Type} {s t : J → ConnectedComponents S.carrier}
  {outer : ∀ x, J → FundamentalGroup (A x).carrier (a x)}
  {U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer)}
  (hX : IsToral (X₀ x))
  (hU : ∀ v : sideMarks a x, (U.mark (isPart_left (h₀ x)) v).footprint
    (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1)
  {τ : Piece (a x) (range (boundaryInclusion (A x))) →
    Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}
  (hS : IsSeamMap (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) h.tree r
    (seamGraph (range (unionLeft (h₀ x))) (range (unionRight (h₀ x))) (unionLeft (h₀ x) (a x)))
    (leftVertex (h₀ x) (a x)) (edgeLeft (h₀ x) (.refl _)) τ)
  (hτ : ∀ {y} (hy : y ∈ range (boundaryInclusion (A x))) (γ : Path (a x) y),
    τ (Piece.of hy (qmk γ)) = boundaryVertex (h.range_subset_compl hy) γ)

include hX hU hS hτ

/-- **The dart of a solid piece next to a torus** is a free piece. -/
theorem IsTorusSide.exists_dart
    (htorus : ∀ d, torus d = torusMark (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d w)
    (h1 : (near d).1.colour = 1) : ∃ l ∈ edgeKinds, ∃ p : (U.kindPieces h₀ l x).Pt,
      range (fun q => (U.kindPieces h₀ l x).val q p) =
          (stabilizer (FundamentalGroup (A x).carrier (a x)) d :
            Set (FundamentalGroup (A x).carrier (a x))) ∧
        (U.kindPieces h₀ l x).op false p = near d ∧ (U.kindPieces h₀ l x).op true p =
          (h.edgeMarks (h.innerMark w) near torus).far (fun w => w.1.colour) d e := by
  have hM : ∀ m : Mark (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x))),
      (m.footprint (FundamentalGroup.map (unionLeft (h₀ x)) (a x))).IsVisible →
        m.footprint (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) ∈ sideMarks a x :=
    fun m hm => ⟨hm, _, _, isPart_left (h₀ x), m, rfl⟩
  have hd := h.coe_near hs hnear hde.adj_left hde.mem_left
  have he := h.coe_near hs hnear hde.adj_right hde.mem_right
  set v := (h.edgeMarks (h.innerMark w) near torus).far (fun w => w.1.colour) d e with hv
  have hv' : (∃ y ∈ stabilizer (FundamentalGroup (A x).carrier (a x)) d, v.1.IsFibre y) ∨
      v.1 = torusFootprint d := by
    by_cases h0 : (near e).1.colour = 0
    · obtain ⟨y, hy, -, hy'⟩ := hs.isSideMap.exists_mem_of_colour_eq_zero hde.adj_right (he ▸ h0)
      refine .inl ⟨y, hs.stabilizer_eq hde ▸ hy, ?_⟩
      rw [hv, EdgeMarks.far, if_pos h0]
      exact ⟨h0, he ▸ hy'⟩
    · right
      rw [hv, EdgeMarks.far, if_neg h0]
      exact (congrArg Subtype.val (htorus d)).trans
        (hs.coe_torusMark hM w hde (by rw [← hd, h1]; decide) (he ▸ h0))
  have hc : v.1.colour ≠ 1 := by
    obtain ⟨y, -, hy⟩ | hv' := hv'
    · rw [hy.1]
      decide
    · rw [hv']
      exact (by decide : (2 : Fin 3) ≠ 1)
  have hkeep : ∀ y ∈ (near d).1.keeper, y • d.1 = d.1 := fun y hy =>
    (hs.solid hde.adj_left (hd ▸ h1)).1 y (hd ▸ congrArg Subtype.val (hA.smul_eq hy))
  have : ConnectedSpace (X₀ x).carrier := connectedSpace_union ⟨_, _, _, _, h₀ x⟩
  have hfree : (basedMarks g hA hinj hfin (s := s) (t := t) outer x).IsFree
      fun o => bif o then v else near d :=
    h.isFree_of_solid (hA := hA) (hinj := hinj) (w := fun o => bif o then v else near d) h1 hkeep
      fun k c z hk hz => hc (((hnear d).trans (h.nearMark_eq_of_isFibre hA hinj hs hS hτ w z hk
        hde.adj_left hv' hz)) ▸ h1)
  have hstab : ∀ y ∈ stabilizer (FundamentalGroup (A x).carrier (a x)) d, y • near d = near d :=
    fun y hy => by
      have h2 := congrArg Prod.fst (mem_stabilizer_iff.1 hy)
      have h3 := hs.nearMark_smul hM w (fun _ _ => rfl) y hde.adj_left hde.mem_left
        ((congrArg (· ∈ _) h2).mpr hde.mem_left)
      rw [mem_stabilizer_iff.1 hy] at h3
      rw [hnear, ← h3]
  obtain ⟨l, hl, p, hp, hop⟩ := exists_dart_kindPieces hX hU (hs.isFlat hde.adj_left) hfree h1
    hstab hv'
  exact ⟨l, hl, p, hp, hop false, hop true⟩

/-- **The torus between two fibre classes** is a free piece. -/
theorem IsTorusSide.exists_torus (h0 : (near d).1.colour = 0) (h0' : (near e).1.colour = 0)
    (hne : near d ≠ near e) : ∃ l ∈ edgeKinds, ∃ p : (U.kindPieces h₀ l x).Pt,
      range (fun q => (U.kindPieces h₀ l x).val q p) =
          (stabilizer (FundamentalGroup (A x).carrier (a x)) d :
            Set (FundamentalGroup (A x).carrier (a x))) ∧
        (U.kindPieces h₀ l x).op false p = near d ∧ (U.kindPieces h₀ l x).op true p = near e := by
  have hd := h.coe_near hs hnear hde.adj_left hde.mem_left
  have he := h.coe_near hs hnear hde.adj_right hde.mem_right
  obtain ⟨y, hy, -, hyd⟩ := hs.isSideMap.exists_mem_of_colour_eq_zero hde.adj_left (hd ▸ h0)
  obtain ⟨z, hz, -, hze⟩ := hs.isSideMap.exists_mem_of_colour_eq_zero hde.adj_right (he ▸ h0')
  have hE := hs.stabilizer_eq hde
  have h1 : (near d).1.IsFibre y := ⟨h0, hd ▸ hyd⟩
  have h2 : (near e).1.IsFibre z := ⟨h0', he ▸ hze⟩
  have : ConnectedSpace (X₀ x).carrier := connectedSpace_union ⟨_, _, _, _, h₀ x⟩
  have hfree : (basedMarks g hA hinj hfin (s := s) (t := t) outer x).IsFree
      fun o => bif o then near e else near d := by
    refine h.isFree_of_fibre (hA := hA) (hinj := hinj) (w := fun o => bif o then near e else near d)
      hde hne (y := fun o => bif o then z else y) (Bool.forall_bool.2 ⟨h1, h2⟩)
      (Bool.forall_bool.2 ⟨hy, hE.le hz⟩) (h.smul_eq_or_of_mem_keeper hs hnear hde hA h0 hne)
      (h.smul_eq_or_of_mem_keeper hs hnear hde.symm hA h0' hne.symm)
      (fun k c v hk hv => hne ((hnear d).trans (h.nearMark_eq_of_isFibre hA hinj hs hS hτ w v hk
        hde.adj_left (.inl ⟨z, hE.le hz, h2⟩) hv)))
      fun k c v hk hv => hne.symm ((hnear e).trans (h.nearMark_eq_of_isFibre hA hinj hs hS hτ w v
        hk hde.adj_right (.inl ⟨y, hE.ge hy, h1⟩) hv))
  obtain ⟨b⟩ := h.isTorusTree.edge hde.adj_left
  obtain ⟨l, hl, p, hp, hop⟩ := exists_torus_kindPieces hX hU (hs.isFlat hde.adj_left) hfree
    ((MulEquiv.subgroupCongr (stabilizer_prod d)).trans b) hne
    (Bool.forall_bool.2 ⟨⟨y, hy, h1⟩, z, hE.le hz, h2⟩)
  exact ⟨l, hl, p, hp, hop false, hop true⟩

end UniversalPairing
