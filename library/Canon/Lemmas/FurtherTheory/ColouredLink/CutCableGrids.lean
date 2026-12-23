/-
A cut cable as the cable of a diagram with a box on each component.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Khovanov.ColouredTangle.GridArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CutCableArcs
import Canon.Lemmas.FurtherTheory.ColouredLink.FilledHoles

/-!
# Cut cables and grids

In a cut cable with `m` strands on every component the crossings form one grid for each crossing of
the diagram.  So the cut cable arises from the cable, as an arc diagram, of the diagram with one box
on each component when the grids are put into the disks of its crossings.

## Main results

* `FurtherTheory.ColouredLink.cutCable_pair_gridEnd`: the arcs between the grids and the boxes.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_cableBoxComplex`: the complexes.
* `FurtherTheory.ColouredLink.card_filter_cableTriple`: the numbers of crossings.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

variable {P : PD} {m : ℕ} (c : P.Crossing)

/-- The dart of a cable with `m` copies of every component at a point of the grid of a crossing. -/
def gridDart (g : Fin m ×ₗ Fin m) (d : Fin 4) : (P.Crossing × ℕ × ℕ) × ZMod 4 :=
  ((c, (ofLex g).2, (ofLex g).1), d)

/-- At a side of the grid it is the dart of the cable at this place. -/
theorem gridDart_side {s : Fin 4} {p : Fin m} {g : Fin m ×ₗ Fin m} {d : Fin 4}
    (h : (gridArcs m).pair (gridSide s p) = Sum.inr ⟨g, d⟩) :
    gridDart c g d = P.cableEntry (fun _ => m) (c, s) p := by
  have h' := (gridPair_gridSide s p).symm.trans h
  have := p.isLt
  have e : m - (p + 1 : ℕ) = m - 1 - p := by omega
  fin_cases s <;> obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (Sum.inr_injective h')
  · rfl
  · rfl
  · exact Prod.ext (Prod.ext rfl (Prod.ext rfl e)) rfl
  · exact Prod.ext (Prod.ext rfl (Prod.ext e rfl)) rfl

/-- Inside the grid the arcs are those of the cable. -/
theorem cableEdge_gridDart {g g' : Fin m ×ₗ Fin m} {d d' : Fin 4}
    (h : (gridArcs m).pair (Sum.inr ⟨g, d⟩) = Sum.inr ⟨g', d'⟩) :
    P.cableEdge (fun _ => m) (gridDart c g d) = gridDart c g' d' := by
  obtain ⟨a, b⟩ := g
  have h' := (gridPair_gridHole a b d).symm.trans h
  fin_cases d <;> simp only [gridPairHole] at h' <;> dsimp at h' <;> split_ifs at h' with h₀ <;>
    first
    | exact absurd h' Sum.inl_ne_inr
    | obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (Sum.inr_injective h')
  · exact if_pos h₀
  · exact if_pos h₀
  · exact if_pos h₀
  · exact if_pos h₀

/-- Different points are different darts. -/
theorem gridDart_inj {c' : P.Crossing} {g g' : Fin m ×ₗ Fin m} {d d' : Fin 4}
    (h : gridDart c g d = gridDart c' g' d') : g = g' ∧ d = d' :=
  ⟨ofLex.injective (Prod.ext (Fin.ext (congrArg (fun x => x.1.2.2) h))
    (Fin.ext (congrArg (fun x => x.1.2.1) h))), congrArg Prod.snd h⟩

/-- A side of the disk of a grid is joined to small holes. -/
theorem exists_gridArcs_pair (q : Fin (4 * m)) : ∃ y : (Fin m ×ₗ Fin m) × Fin 4,
    (gridArcs m).pair (Sum.inl q) = Sum.inr ⟨y.1, y.2⟩ := by
  obtain ⟨⟨s, p⟩, rfl⟩ := finProdFinEquiv.surjective q
  have h := gridPair_gridSide s p
  fin_cases s <;> exact ⟨⟨_, _⟩, h⟩

/-- A point of a small hole joined to another one lies on no side of a grid. -/
theorem gridDart_ne_cableEntry {g g' : Fin m ×ₗ Fin m} {d d' : Fin 4}
    (h : (gridArcs m).pair (Sum.inr ⟨g, d⟩) = Sum.inr ⟨g', d'⟩) (x : P.Dart) {p : ℕ}
    (hp : p < m) : gridDart c g d ≠ P.cableEntry (fun _ => m) x p := by
  intro e
  obtain ⟨y, hy⟩ := exists_gridArcs_pair (finProdFinEquiv ((x.2 : Fin 4), (⟨p, hp⟩ : Fin m)))
  obtain ⟨rfl, rfl⟩ := gridDart_inj c (e.trans (gridDart_side x.1 (s := x.2) hy).symm)
  rw [← hy, ArcDiagram.pair_pair] at h
  exact Sum.inl_ne_inr h

variable {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (hm : 0 < m) (cut : P.CutPoints o)

/-- The crossings of the cable, in the grids of the crossings. -/
def gridCrossing : P.Crossing × (Fin m ×ₗ Fin m) ≃
    Fin (P.cable (colourMult e fun _ => m)).numCrossings :=
  ((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight fun _ => ofLex.trans (Equiv.prodComm _ _))).trans
      (P.cableCode (colourMult e fun _ => m)).symm

/-- Each crossing is replaced by `m * m` crossings. -/
theorem card_filter_cableTriple (p : P.Crossing → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : (P.cable (colourMult e fun _ => m)).Crossing =>
      p (P.cableTriple (colourMult e fun _ => m) x).1).card =
        m * m * (Finset.univ.filter p).card := by
  have h : (Finset.univ.filter fun x : (P.cable (colourMult e fun _ => m)).Crossing =>
      p (P.cableTriple (colourMult e fun _ => m) x).1) =
        (Finset.univ.filter p ×ˢ (Finset.univ : Finset (Fin m ×ₗ Fin m))).map
          (gridCrossing e).toEmbedding := by
    ext x
    obtain ⟨⟨c, g⟩, rfl⟩ := (gridCrossing (m := m) e).surjective x
    have hc : (P.cableTriple (colourMult e fun _ => m) (gridCrossing e (c, g))).1 = c :=
      congrArg Sigma.fst ((P.cableCode (colourMult e fun _ => m)).apply_symm_apply _)
    simp [hc]
  rw [h, Finset.card_map, Finset.card_product, mul_comm, Finset.card_univ,
    show Fintype.card (Fin m ×ₗ Fin m) = m * m from (Fintype.card_prod _ _).trans (by simp)]

variable {κ : Type} (τ : κ ≃ Fin k)
  {A : ArcDiagram (Fin P.numCrossings) (fun _ => 4) 0}
  (hA : ∀ d : P.Dart, A.pair (dartEnd d) = dartEnd (P.edge d))
  {b : κ → Option (Fin 1 → ArcEnd (Fin P.numCrossings) (fun _ => 4) 0)}
  (hsome : ∀ x q, e.symm (τ x) = Sum.inl q → b x = some fun _ => dartEnd (cut.dart q))
  (hnone : ∀ x l, e.symm (τ x) = Sum.inr l → b x = none)
  {pin : Fin (4 * m) → (Fin m ×ₗ Fin m) × Fin 4}
  (hpin : ∀ p, (gridArcs m).pair (Sum.inl p) = Sum.inr ⟨(pin p).1, (pin p).2⟩)

/-- Where a marked point of the cable is led to in the cut cable. -/
abbrev gridEnd (pin : Fin (4 * m) → (Fin m ×ₗ Fin m) × Fin 4) :=
  filledEnd (m := m) (gridCrossing e) τ (Nat.zero_mul m) pin

/-- The marked points of the cable of a diagram with boxes on its arcs. -/
abbrev boxedEnd (x : BoxedEnd (Fin P.numCrossings) κ (fun _ => 4) 0) (t : Fin m) :
    ArcEnd (Fin P.numCrossings ⊕ₗ κ) (cutSizes (fun _ => 4 * m) fun _ => m) (0 * m) :=
  cableEnd m (boxedCable_sizes fun _ => rfl) (x, t)

include hpin in
/-- The points at a crossing are led to the side of its grid. -/
theorem gridEnd_dart (d : P.Dart) (t : Fin m) :
    gridEnd e τ pin (boxedEnd (oldEnd (dartEnd d)) t) =
      PD.cableEnd e (fun _ => m) (P.cableEntry (fun _ => m) d t)
        (P.cableEntry_valid _ d t ⟨hm, hm⟩ t.isLt) :=
  PD.cableEnd_congr (hx := ⟨Fin.isLt _, Fin.isLt _⟩) (gridDart_side d.1 (s := d.2) (hpin _))

/-- The points at the bottom of a box stay. -/
theorem gridEnd_bottom (j : κ) (t : Fin m) :
    gridEnd e τ pin (boxedEnd (cutBox (fun _ => 1) _ _ j (boxBottom 0)) t) =
      cutBox (fun _ => m) _ _ (τ j) (boxBottom t.rev) := by
  refine (congrArg _ (cableEnd_botEnd (fun _ => rfl) j t)).trans ?_
  rw [boxBottom, Fin.rev_rev]
  rfl

/-- The points at the top of a box stay. -/
theorem gridEnd_top (j : κ) (t : Fin m) :
    gridEnd e τ pin (boxedEnd (cutBox (fun _ => 1) _ _ j (boxTop 0)) t) =
      cutBox (fun _ => m) _ _ (τ j) (boxTop t) :=
  congrArg _ (cableEnd_topEnd (fun _ => rfl) j t)

/-- On a closed arc the bottom of a box is joined to its top. -/
theorem rev_boxBottom {a : ℕ} (t : Fin a) : (boxBottom t).rev = boxTop t :=
  Fin.ext (by simp [boxBottom, boxTop, Fin.val_rev]; omega)

variable [Fintype κ]

include hA hsome hnone hpin in
/-- **The arcs of a cut cable** are those of the cable of the diagram with a box on each component
and the grids of the crossings. -/
theorem cutCable_pair_gridEnd (hb : IsCut (n := fun _ : κ => 1) A b)
    (y : ArcEnd (Fin P.numCrossings ⊕ₗ κ) (cutSizes (fun _ => 4 * m) fun _ => m) (0 * m)) :
    (cutCable e (fun _ => m) (fun _ => hm) cut).pair (gridEnd e τ pin y) =
      gridEnd e τ pin ((boxedCable (fun _ => rfl) (cutBands A b hb)).pair y) := by
  -- the two ends of an arc
  have swap : ∀ x t, (cutCable e (fun _ => m) (fun _ => hm) cut).pair
      (gridEnd e τ pin (boxedEnd x t)) =
        gridEnd e τ pin (boxedEnd ((cutBands A b hb).pair x) t.rev) →
      (cutCable e (fun _ => m) (fun _ => hm) cut).pair
        (gridEnd e τ pin (boxedEnd ((cutBands A b hb).pair x) t.rev)) =
          gridEnd e τ pin (boxedEnd x t) := fun x t h => by
    rw [← h, ArcDiagram.pair_pair]
  have dart : ∀ u : ArcEnd (Fin P.numCrossings) (fun _ => 4) 0, ∃ d : P.Dart, u = dartEnd d := by
    rintro (q | ⟨c, i⟩)
    · exact q.elim0
    · exact ⟨(c, i), rfl⟩
  have exit : ∀ (d : P.Dart) (t : Fin m), P.cableEdge (fun _ => m)
      (P.cableEntry (fun _ => m) d t) = P.cableEntry (fun _ => m) (P.edge d) (t.rev : Fin m) :=
    fun d t => by
      refine (P.cableEdge_cableEntry (fun _ => m) d t ⟨hm, hm⟩ t.isLt).trans
        ((cableExit_colourMult (e := e) (n := fun _ => m) (hn := fun _ => hm) d t).trans ?_)
      rw [Fin.val_rev, add_comm, Nat.sub_add_eq]
      rfl
  have key : ∀ x t, (cutCable e (fun _ => m) (fun _ => hm) cut).pair
      (gridEnd e τ pin (boxedEnd x t)) =
        gridEnd e τ pin (boxedEnd ((cutBands A b hb).pair x) t.rev) := by
    have box : ∀ j q t, (cutCable e (fun _ => m) (fun _ => hm) cut).pair
        (gridEnd e τ pin (boxedEnd (cutBox (fun _ => 1) _ _ j q) t)) =
          gridEnd e τ pin (boxedEnd ((cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j q))
            t.rev) := by
      intro j q t
      rcases hj : e.symm (τ j) with c | l
      · rcases boxBottom_or_boxTop (a := 1) q with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
          obtain rfl : r = 0 := Subsingleton.elim _ _
        · rw [gridEnd_bottom, show (cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j
            (boxBottom 0)) = oldEnd (dartEnd (cut.dart c)) from
              cutPair_boxBottom hb (hsome j c hj) 0, gridEnd_dart e hm τ hpin]
          exact cutCable_pair_boxBottom (n := fun _ => m) hj t.rev
        · rw [gridEnd_top, show (cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j
            (boxTop 0)) = oldEnd (dartEnd (P.edge (cut.dart c))) from
              (cutPair_boxTop hb (hsome j c hj) 0).trans (congrArg _ (hA _)),
            gridEnd_dart e hm τ hpin]
          exact (cutCable_pair_boxTop (n := fun _ => m) hj t).trans
            (cableEnd_congr (n := fun _ => m) (exit _ _))
      · have hn := hnone j l hj
        rcases boxBottom_or_boxTop (a := 1) q with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
          obtain rfl : r = 0 := Subsingleton.elim _ _
        · rw [gridEnd_bottom, show (cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j
            (boxBottom 0)) = cutBox (fun _ => 1) _ _ j (boxTop 0) from
              cutPair_cutBox_none hb hn _, gridEnd_top]
          refine (cutCable_pair_box_none (n := fun _ => m) hj _).trans (congrArg _ ?_)
          exact rev_boxBottom _
        · rw [gridEnd_top, show (cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j
            (boxTop 0)) = cutBox (fun _ => 1) _ _ j (boxBottom 0) from
              cutPair_cutBox_none hb hn _, gridEnd_bottom]
          refine (cutCable_pair_box_none (n := fun _ => m) hj _).trans (congrArg _ ?_)
          rw [← rev_boxBottom, Fin.rev_rev, Fin.rev_rev]
    intro x t
    induction x using cut_cases with
    | box j q => exact box j q t
    | old u =>
      rcases given_or_pair_given_or_not_cut (A := A) b u with
        ⟨j, f, hf, r, rfl⟩ | ⟨j, f, hf, r, rfl⟩ | ⟨h₁, h₂⟩
      · have h := swap _ _ (box j (boxBottom r) t.rev)
        rw [Fin.rev_rev] at h
        rw [show (cutBands A b hb).pair (oldEnd (f r)) =
          cutBox (fun _ => 1) _ _ j (boxBottom r) from cutPair_of_given hb hf r]
        rwa [show (cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j (boxBottom r)) =
          oldEnd (f r) from cutPair_boxBottom hb hf r] at h
      · have h := swap _ _ (box j (boxTop r) t.rev)
        rw [Fin.rev_rev] at h
        rw [show (cutBands A b hb).pair (oldEnd (A.pair (f r))) =
          cutBox (fun _ => 1) _ _ j (boxTop r) from cutPair_of_pair_given hb hf r]
        rwa [show (cutBands A b hb).pair (cutBox (fun _ => 1) _ _ j (boxTop r)) =
          oldEnd (A.pair (f r)) from cutPair_boxTop hb hf r] at h
      · obtain ⟨d, rfl⟩ := dart u
        have hd : ∀ q, cutPoint b ⟨τ.symm (e (Sum.inl q)), (0 : Fin 1)⟩ =
            some (dartEnd (cut.dart q)) := fun q =>
          cutPoint_of_eq_some (n := fun _ : κ => 1) (hsome _ q
            ((congrArg e.symm (τ.apply_symm_apply _)).trans (e.symm_apply_apply _))) 0
        rw [show (cutBands A b hb).pair (oldEnd (dartEnd d)) = oldEnd (dartEnd (P.edge d)) from
          (cutPair_of_not_cut hb h₁ h₂).trans (congrArg _ (hA d)), gridEnd_dart e hm τ hpin,
          gridEnd_dart e hm τ hpin]
        refine (cutCable_pair_cableEnd (n := fun _ => m) _ fun q p hp => ⟨fun he => ?_,
          fun he => ?_⟩).trans (cableEnd_congr (n := fun _ => m) (exit _ _))
        · obtain ⟨rfl, -⟩ := cableEntry_inj (m := fun _ => m) t.isLt hp he
          exact h₁ _ (hd q)
        · obtain ⟨h, -⟩ := cableEntry_inj (m := fun _ => m) t.rev.isLt hp
            ((exit d t).symm.trans he)
          refine h₂ _ ((hd q).trans ?_)
          rw [hA, h]
  obtain ⟨⟨x, t⟩, rfl⟩ := (cableEnd m (boxedCable_sizes fun _ => rfl)).surjective y
  rw [cable_pair_cableEnd]
  exact key x t

/-- The arcs inside the grids. -/
theorem cutCable_pair_gridCrossing (c : P.Crossing) {g g' : Fin m ×ₗ Fin m} {d d' : Fin 4}
    (h : (gridArcs m).pair (Sum.inr ⟨g, d⟩) = Sum.inr ⟨g', d'⟩) :
    (cutCable e (fun _ => m) (fun _ => hm) cut).pair
        (cutOld (fun _ => m) (Sum.inr ⟨gridCrossing e (c, g), d⟩)) =
      cutOld (fun _ => m) (Sum.inr ⟨gridCrossing e (c, g'), d'⟩) := by
  have h' : (gridArcs m).pair (Sum.inr ⟨g', d'⟩) = Sum.inr ⟨g, d⟩ := by
    rw [← h, ArcDiagram.pair_pair]
  refine (cutCable_pair_cableEnd (e := e) (n := fun _ => m) (x := gridDart c g d)
    ⟨Fin.isLt _, Fin.isLt _⟩ fun q p hp => ⟨gridDart_ne_cableEntry c h _ hp, ?_⟩).trans
      (cableEnd_congr (n := fun _ => m) (hy := ⟨Fin.isLt _, Fin.isLt _⟩) (cableEdge_gridDart c h))
  exact (cableEdge_gridDart c h).trans_ne (gridDart_ne_cableEntry c h' _ hp)

variable [LinearOrder κ] {R : Type} [CommRing R] {sh : ComplexShape ℤ} (hc : StepsByOne sh)

include hA hsome hnone in
/-- **The complex of a cut cable** is that of the cable of the diagram with a box on each component,
the grids of the crossings being put into the holes. -/
theorem nonempty_homotopyEquiv_cableBoxComplex (hb : IsCut (n := fun _ : κ => 1) A b)
    (hD : (boxedCable (m := m) (ksm := fun _ => 4 * m) (fun _ => rfl)
      (cutBands A b hb)).IsDrawable) {d : ℤ} (hd : sh.Rel 0 d)
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) (hC : boundedAbove C) :
    Nonempty (HomotopyEquiv
      (cableBoxComplex e (fun _ => m) (fun _ => hm) cut hc hd (fun _ => C) fun _ => hC)
      (Nat.zero_mul m ▸ (boxedCable (fun _ => rfl) (cutBands A b hb)).aboveComplexOp hD hc
        (boxFill (fun c => (gridArcs m).aboveComplexOp (isDrawable_gridArcs m) hc
          (fun _ => crossingHole R hd (P.oddOver c)) fun _ => boundedAbove_crossingHole R hd _) C)
        (boundedAbove_boxFill (fun _ => boundedAbove_aboveComplexOp _ _ hc _) hC) :
          HomologicalComplex (Mat_ (ShiftedDotted R 0)) sh)) := by
  choose pin hpin using exists_gridArcs_pair (m := m)
  exact nonempty_homotopyEquiv_fill (gridCrossing e) τ (Nat.zero_mul m) pin _ hD (gridArcs m)
    (isDrawable_gridArcs m) hpin _ (isDrawable_cutCable e (fun _ => m) (fun _ => hm) cut)
    (cutCable_pair_gridEnd e hm cut τ hA hsome hnone hpin hb)
    (fun c g p g' p' => cutCable_pair_gridCrossing e hm cut c) rfl (Nat.mul_zero m) rfl hc
    (fun c => crossingHole R hd (P.oddOver c)) (fun c => boundedAbove_crossingHole R hd _) C hC
    (cableHoles R _ (fun _ => m) hd fun _ => C) (boundedAbove_cableHoles R _ _ hd fun _ => hC)
    (fun c g => congrArg (fun c => crossingHole R hd (P.oddOver c)) (congrArg Sigma.fst
      ((P.cableCode (colourMult e fun _ => m)).apply_symm_apply _))) fun _ => rfl

end ColouredLink

end FurtherTheory
