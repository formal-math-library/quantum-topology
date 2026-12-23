/-
The two sides of the torus of a framed piece.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeFields
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FreeTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceEdges

/-!
# The sides of the torus of a framed piece

The free pieces of a part of a closed three-manifold carry the groups of tori of the part.  They see
two marks: a solid piece and what is at the torus, or two fibre classes.  These are the marks next
to the torus.

## Main results

* `UniversalPairing.IsSideTree.exists_isOpposite_near_eq`: two marks at a torus.
* `UniversalPairing.IsSideTree.exists_edge`: the free pieces at the tori.
-/

open Function MulAction Set BordismB FieldTheoryResults.UniversalPairing Canon.TreeSplitting
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

section Marks

variable {G Γ V U Q : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {M : Set (Footprint G)} {E : EdgeMarks V M} {L : Set V} {R : SimpleGraph U}
  {u : V → V → U} {r : V → Q} {κ : U → Q}

/-- **The marks at a torus are those next to it.**  Two different marks are next to the torus, or
one is next to it and the other is the torus itself.  Then they are what is seen at the torus from
one of its sides. -/
theorem IsSideTree.exists_isOpposite_near_eq (h : IsSideTree f E L R u r κ)
    (hM : ∀ m : Mark Γ, (m.footprint f).IsVisible → m.footprint f ∈ M) {w₀ : M}
    (hnear : ∀ d, E.near d = nearMark f R u d w₀) (htorus : ∀ d, E.torus d = torusMark f R u d w₀)
    {c : M → Fin 3} (hc : ∀ w, c w = w.1.colour) {d e : V × V} (hde : E.IsOpposite d e)
    {m m' : Mark Γ} {w w' : M} (hm : m.footprint f = w.1) (hm' : m'.footprint f = w'.1)
    (hw : w.1.IsVisible) (hw' : w'.1.IsVisible) (h1 : m.IsNextTo ((stabilizer G d).map f))
    (h2 : m'.IsAt ((stabilizer G d).map f)) (hne : m ≠ m') (h0 : m.colour = 0 → m'.colour = 0) :
    ∃ d' e', E.IsOpposite d' e' ∧ stabilizer G d' = stabilizer G d ∧ E.near d' ≠ E.near e' ∧
      (c (E.near d') = 0 → c (E.near e') = 0) ∧ w = E.near d' ∧ w' = E.far c d' e' := by
  -- the marks of the ends
  have hend : ∀ {d : V × V}, E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer → ∀ {m : Mark Γ} {w : M},
      m.footprint f = w.1 → w.1.IsVisible → m.IsAtVertex R (u d.1 d.2) → E.near d = w :=
    fun {d} hd hd' {m w} hm hw hat => Subtype.ext (by
      have h3 : IsEndFootprint f R u d w.1 := ⟨hw, m, hat, hm⟩
      rw [hnear, h.coe_nearMark hM w₀ hd hd', h3.nearFootprint_eq])
  have key : ∀ {d e}, E.IsOpposite d e → m.IsAtVertex R (u d.1 d.2) →
      m'.IsAt ((stabilizer G d).map f) → E.near d ≠ E.near e ∧
        (c (E.near d) = 0 → c (E.near e) = 0) ∧ w = E.near d ∧ w' = E.far c d e := by
    intro d e hde hat h2
    have hnd := hend hde.adj_left hde.mem_left hm hw hat
    cases m' with
    | fibre b hb =>
      have hat' := (h.isAtVertex_or hde (m := .fibre b hb) h2).resolve_left fun h3 =>
        hne (hat.eq h3)
      have hne' := hend hde.adj_right hde.mem_right hm' hw' hat'
      have h3 : c w' = 0 := by
        rw [hc, ← hm']
        rfl
      refine ⟨fun e1 => hne ?_, fun _ => hne' ▸ h3, hnd.symm, ?_⟩
      · rw [hnd, hne'] at e1
        exact h.eq_of_footprint_eq (hm' ▸ hw') (by rw [hm, hm', e1])
      · rw [EdgeMarks.far, hne', if_pos h3]
    | rigid => exact h2.elim
    | torus T hT =>
      obtain rfl : T = (stabilizer G d).map f := h2
      have hn : ∀ {d}, E.tree.Adj d.1 d.2 → d.1 ∈ E.inner ∪ E.outer →
          (E.near d).1 = nearFootprint f R u d := fun {d} hd hd' => by
        rw [hnear, h.coe_nearMark hM w₀ hd hd']
      have hd1 : (nearFootprint f R u d).colour = 1 := by
        rw [← hn hde.adj_left hde.mem_left, hnd, ← hm]
        cases m with
        | fibre b hb => exact absurd (show (2 : Fin 3) = 0 from h0 rfl) (by decide)
        | rigid => rfl
        | torus => exact hat.elim
      have he0 : (nearFootprint f R u e).colour ≠ 0 := fun h4 => by
        obtain ⟨x, hx, -, hxm⟩ := h.isSideMap.exists_mem_of_colour_eq_zero hde.adj_right h4
        obtain ⟨m, -, e1⟩ := h.exists_footprint_eq hde.adj_right hde.mem_right
        rw [← e1] at h4 hxm
        cases m with
        | fibre b hb => exact hT.not_meets b hb ⟨f x, ⟨x, h.stabilizer_eq hde ▸ hx, rfl⟩, hxm⟩
        | rigid => exact absurd (show (1 : Fin 3) = 0 from h4) (by decide)
        | torus => exact absurd (show (2 : Fin 3) = 0 from h4) (by decide)
      have hcd : c (E.near d) = 1 := by rw [hc, hn hde.adj_left hde.mem_left, hd1]
      have hce : c (E.near e) ≠ 0 := by rwa [hc, hn hde.adj_right hde.mem_right]
      refine ⟨fun e1 => ?_, fun h3 => absurd (hcd.symm.trans h3) (by decide), hnd.symm,
        Subtype.ext ?_⟩
      · have he1 : nearFootprint f R u e = nearFootprint f R u d := by
          rw [← hn hde.adj_right hde.mem_right, ← e1, hn hde.adj_left hde.mem_left]
        obtain ⟨h3, x, y, hx, hy, hxy⟩ := h.solid hde.adj_left hd1
        have h4 := (h.solid hde.adj_right (he1 ▸ hd1)).1
        rw [he1] at h4
        have hT' := h.isTorusTree_part
        exact hxy (commute_of_fix_two hT'.isTree (fun g _ _ h => hT'.smul_adj g h)
          hT'.isCommutativeTree.commute hde.ne (h3 x hx) (h4 x hx) (h3 y hy) (h4 y hy))
      · have e2 : ((stabilizer G d).map f).comap f = stabilizer G d :=
          Subgroup.comap_map_eq_self_of_injective h.injective _
        rw [EdgeMarks.far, if_neg hce, htorus, h.coe_torusMark hM w₀ hde (hd1 ▸ by decide) he0,
          ← hm']
        exact Footprint.ext rfl (congrArg SetLike.coe e2) e2
  rcases h.isAtVertex_or hde h1 with hat | hat
  · exact ⟨d, e, hde, rfl, key hde hat h2⟩
  · have h3 := h.stabilizer_eq hde
    exact ⟨e, d, hde.symm, h3, key hde.symm hat (h3 ▸ h2)⟩

end Marks

section Pieces

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {J : Type} {s t : J → ConnectedComponents S.carrier}
  {outer : ∀ x, J → FundamentalGroup (A x).carrier (a x)}
  {U : UnionMarks marks (basedMarks g hA hinj hfin (s := s) (t := t) outer)}
  {X₀ : Bool → ClosedOrientedManifold 3}
  {a₀ b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {i₀ j₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
  {h₀ : ∀ x, (A x).IsUnionAlong (A x) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)} {x : Bool}
  [Nonempty S.carrier] [ConnectedSpace (A x).carrier] [ConnectedSpace (X₀ x).carrier]
  (hX : IsToral (X₀ x)) (hU : ∀ v : sideMarks a x, (U.mark (isPart_left (h₀ x)) v).footprint
    (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = v.1)
  {C : TwoSidedCut (A x).carrier} {h : IsTorusSide C (g x)}
  {ν : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → sideMarks a x}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  {L : Set (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))} {V Q : Type}
  [MulAction (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x))) V]
  [MulAction (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x))) Q]
  {R : SimpleGraph V}
  {u : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) →
    Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → V}
  {r : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier) → Q} {κ : V → Q}
  (hs : IsSideTree (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) (h.edgeMarks ν near torus) L R
    u r κ) {w₀ : sideMarks a x}
  (hnear : ∀ d, near d = nearMark (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d w₀)
  (htorus : ∀ d, torus d = torusMark (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) R u d w₀)
include hX hU hs hnear htorus

/-- **The free pieces at the tori** of a part see the marks next to these tori. -/
theorem IsSideTree.exists_edge {l : PieceKind} (hl : l ∈ edgeKinds)
    (p : (U.kindPieces h₀ l x).Pt) : ∃ d e, (h.edgeMarks ν near torus).IsOpposite d e ∧
      near d ≠ near e ∧ ((near d).1.colour = 0 → (near e).1.colour = 0) ∧
      range (fun q => (U.kindPieces h₀ l x).val q p) =
        (stabilizer (FundamentalGroup (A x).carrier (a x)) d :
          Set (FundamentalGroup (A x).carrier (a x))) ∧
      (U.kindPieces h₀ l x).op false p = near d ∧
      (U.kindPieces h₀ l x).op true p =
        (h.edgeMarks ν near torus).far (fun w => w.1.colour) d e := by
  have key : ∀ {P : Type} {y : P → FundamentalGroup (A x).carrier (a x)}
      {T : Subgroup (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x)))},
      (∃ v b, h.tree.Adj v b ∧ range y = (stabilizer (FundamentalGroup (A x).carrier (a x)) (v, b) :
        Set (FundamentalGroup (A x).carrier (a x)))) →
      range (fun q => FundamentalGroup.map (unionLeft (h₀ x)) (a x) (y q)) = T →
      ∀ {m : Bool → Mark (FundamentalGroup (X₀ x).carrier (unionLeft (h₀ x) (a x)))}
      {w : Bool → sideMarks a x}, (∀ o, m o = U.mark (isPart_left (h₀ x)) (w o)) →
      (m false).IsNextTo T → (m true).IsAt T → m false ≠ m true →
      ((m false).colour = 0 → (m true).colour = 0) →
      ∃ d e, (h.edgeMarks ν near torus).IsOpposite d e ∧ near d ≠ near e ∧
        ((near d).1.colour = 0 → (near e).1.colour = 0) ∧
        range y = (stabilizer (FundamentalGroup (A x).carrier (a x)) d :
          Set (FundamentalGroup (A x).carrier (a x))) ∧ w false = near d ∧
        w true = (h.edgeMarks ν near torus).far (fun w => w.1.colour) d e := by
    rintro P y T ⟨v, b, hvb, hy⟩ hT m w hm h1 h2 hne h0
    obtain ⟨d, hd, hd'⟩ : ∃ d, (h.edgeMarks ν near torus).IsSide d ∧
        stabilizer (FundamentalGroup (A x).carrier (a x)) d =
          stabilizer (FundamentalGroup (A x).carrier (a x)) (v, b) := by
      rcases h.mem_or_mem hvb with h3 | h3
      · exact ⟨(v, b), ⟨hvb, h3⟩, rfl⟩
      · exact ⟨(b, v), ⟨hvb.symm, h3⟩, by rw [stabilizer_prod, stabilizer_prod, inf_comm]⟩
    obtain ⟨e, hde⟩ := (h.isSeparated (E := h.edgeMarks ν near torus) rfl rfl rfl
      isCompletionMap_toPermLimit).exists_opposite hd
    rw [← hd'] at hy
    obtain rfl : (stabilizer (FundamentalGroup (A x).carrier (a x)) d).map
        (FundamentalGroup.map (unionLeft (h₀ x)) (a x)) = T :=
      SetLike.coe_injective (by rw [Subgroup.coe_map, ← hy, ← range_comp, ← hT]; rfl)
    obtain ⟨d', e', h3, h4, h5⟩ := hs.exists_isOpposite_near_eq
      (fun m hm => ⟨hm, _, _, isPart_left (h₀ x), m, rfl⟩) hnear htorus (fun _ => rfl) hde
      (hm false ▸ hU _) (hm true ▸ hU _) (w false).2.1 (w true).2.1 h1 h2 hne h0
    exact ⟨d', e', h3, h5.1, h5.2.1, h4 ▸ hy, h5.2.2⟩
  rcases hl with ⟨P, _, hP, T₀, hT₀, rfl⟩ | ⟨m, n, rfl⟩
  · have hp := IsTorusSide.exists_adj_of_framedDarts (h₀ := h₀ x) (U := U) h (hinj x) hX hT₀
      (fun w => (hU w).symm ▸ w.2.1) p
    obtain ⟨⟨⟨⟨θ, f⟩, ⟨hθ, hK, e1⟩, h2⟩, w, y⟩, hw, hy, hf⟩ := p
    replace hy : ∀ q : T₀, θ q = FundamentalGroup.map (unionLeft (h₀ x)) (a x) (y q) := hy
    replace e1 : f false = .rigid θ.range hK := e1
    replace h2 : (f true).IsAt (T₀.map θ) := h2
    refine key (y := y) hp (T := T₀.map θ) ?_ (m := f) hw ?_ h2 (fun h3 => ?_) fun h3 => ?_
    · exact (congrArg range (funext fun q => (hy q).symm)).trans (image_eq_range θ T₀).symm
    · rw [e1]
      exact Subgroup.map_le_range θ T₀
    · rw [← h3, e1] at h2
      exact h2
    · rw [e1] at h3
      exact absurd (show (1 : Fin 3) = 0 from h3) (by decide)
  · have hp := IsTorusSide.exists_adj_of_framedTori (h₀ := h₀ x) (U := U) h (hinj x) p
    obtain ⟨⟨⟨⟨τ, f⟩, hτ, ⟨h1, e1⟩, h2, e2⟩, w, y⟩, hw, hy, hf⟩ := p
    replace hτ : IsTorusMarking {c | IsFibreClass c} τ m n := hτ
    replace hy : ∀ q, τ q = FundamentalGroup.map (unionLeft (h₀ x)) (a x) (y q) := hy
    replace e1 : f false = .fibre (.mk (τ (.ofAdd (1, 0)))) h1 := e1
    replace e2 : f true = .fibre (.mk (τ (.ofAdd (m, n)))) h2 := e2
    refine key (y := y) hp (T := τ.range) ?_ (m := f) hw ?_ ?_ (fun h3 => hτ.ne
      (Mark.fibre.inj (e1.symm.trans (h3.trans e2)))) fun _ => ?_
    · exact congrArg range (funext fun q => (hy q).symm)
    · rw [e1]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rw [e2]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rw [e2]
      rfl

end Pieces

end UniversalPairing
