import Canon.Lemmas.Links2.Proofs.Diagram.Removal
import Canon.Lemmas.Links2.Proofs.LinkHomology.FirstMove

/-!
# Second Reidemeister moves with ordered crossings

The proofs about Khovanov homology describe a second Reidemeister move between oriented diagrams by
the data `Canon.LinkHomology.ReidemeisterTwoData D D'`: the crossings of `D'` are those of `D`, in
their order and with their signs, followed by the two corners of a removable bigon.  Officially the
move is one of the four oriented second moves of `Diagram.PD.IsOrientedReidemeisterMove`, whatever
the numbering of the crossings.  The data exist, after a renumbering of the larger diagram, exactly
when the two diagrams differ by such a move.

## Main results

* `Published2.Links.SecondMove.exists_data_iff`: the data and the official move that adds a bigon.
* `Published2.Links.SecondMove.isOrientedReidemeisterMove_iff`: the data, in either direction, and
  the official second moves.
-/

namespace Published2.Links.SecondMove

open _root_.Diagram PD
open Published2.Links.Diagram
open Published2.Links.FirstMove (exists_eq_renumber eq_zero_of_out_eq)
open Canon (LinkDiagram UnorientedDiagram)
open Canon.LinkHomology (ReidemeisterTwoData exists_reidemeisterTwoData)

/-- A planar oriented diagram of the proofs as an official oriented code. -/
def orientedCode (D : LinkDiagram) (hD : D.IsPlanar) : Σ P : PD, P.Orientation :=
  ⟨ofUnoriented D.toUnorientedDiagram hD, ofLinkOrientation D hD⟩

variable {D D' : LinkDiagram}

/-- Erasing two crossings so that the directions are kept is erasing them so that the signs are
kept, the slots being matched without a turn. -/
theorem erasesCarrying_iff (hD : D.IsPlanar) (hD' : D'.IsPlanar) {cs : List (Fin D'.numCrossings)}
    (hcs : cs.Nodup) :
    (ofUnoriented D'.toUnorientedDiagram hD').ErasesCarrying cs
        (ofUnoriented D.toUnorientedDiagram hD) (ofLinkOrientation D' hD').out
        (ofLinkOrientation D hD).out ↔
      ∃ f : Fin D.numCrossings → Fin D'.numCrossings,
        D'.IsErasure cs.toFinset D.toUnorientedDiagram f ∧
          ∀ x, D.isPositive x = D'.isPositive (f x) := by
  constructor
  · rintro ⟨f, r, he, hout⟩
    have hr : ∀ x, r x = 0 ∧ D.isPositive x = D'.isPositive (f x) := fun x =>
      eq_zero_of_out_eq _ _ _ (hout x) fun i => by
        have h := he.2.2.2.2 x i
        rwa [isOver_ofUnoriented, isOver_ofUnoriented] at h
    obtain rfl : r = fun _ => 0 := funext fun x => (hr x).1
    exact ⟨f, (erasesVia_zero_iff hD' hD hcs).1 he, fun x => (hr x).2⟩
  · rintro ⟨f, he, hs⟩
    refine ⟨f, fun _ => 0, (erasesVia_zero_iff hD' hD hcs).2 he, fun x i => ?_⟩
    rw [add_zero]
    exact congrArg (fun p => (![false, p, true, !p] : Fin 4 → Bool) i) (hs x).symm

/-- A bigon may be taken out of a renumbered diagram. -/
theorem isReidemeisterTwo_of_isIso {E : LinkDiagram} (h : E.IsIso D') (hE : E.IsReidemeisterTwo D) :
    D'.IsReidemeisterTwo D := by
  obtain ⟨n, σ, rfl⟩ := exists_eq_renumber h
  obtain ⟨c, d, s, t, e, ⟨hne, h₁, h₂, ho⟩, he, hs⟩ := hE
  have hm : ({c, d} : Finset _).map σ.toEmbedding = {σ c, σ d} := by
    rw [Finset.map_insert, Finset.map_singleton]
    rfl
  refine ⟨σ c, σ d, s, t, σ ∘ e, ⟨σ.injective.ne hne, ?_, ?_, ho⟩,
    hm ▸ LinkDiagram.isErasure_renumber σ he, fun x => ?_⟩
  · exact (LinkDiagram.renumber_edge σ (c, s)).trans (by rw [h₁]; rfl)
  · exact (LinkDiagram.renumber_edge σ (c, s + 3)).trans (by rw [h₂]; rfl)
  · exact (hs x).trans (congrArg E.isPositive (σ.symm_apply_apply (e x)).symm)

/-- **The second move of oriented diagrams.**  One planar oriented diagram is officially another one
with a bigon added, in one of the four oriented forms, exactly when taking a removable bigon out of
it gives the other one. -/
theorem exists_addsOrientedBigon_iff (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (∃ parallel firstPositive, AddsOrientedBigon parallel firstPositive (orientedCode D hD)
      (orientedCode D' hD')) ↔ D'.IsReidemeisterTwo D := by
  have hpar : ∀ i j : Fin 4, i + 1 + 3 = i ∧ i + 3 + 1 = i ∧
      ((i : ℕ) % 2 = 1 → (j : ℕ) % 2 = 0 → ((i + 1 : Fin 4) : ℕ) % 2 = (j : ℕ) % 2) ∧
      ((i : ℕ) % 2 = 0 → ((i + 3 : Fin 4) : ℕ) % 2 = 1) ∧
      ((i : ℕ) % 2 = 1 → ((i + 3 : Fin 4) : ℕ) % 2 = 0) := by
    decide
  have hnodup : ∀ {c d : Fin D'.numCrossings}, c ≠ d → [c, d].Nodup := fun h => by simpa using h
  have hfin : ∀ c d : Fin D'.numCrossings, [c, d].toFinset = {c, d} := fun c d => by simp
  constructor
  · rintro ⟨_, _, ⟨c, s⟩, ⟨d, t⟩, hne, hcd, hdc, hs, ht, -, -, he⟩
    obtain ⟨f, he, hsign⟩ := (erasesCarrying_iff hD hD' (hnodup hne)).1 he
    let i : Fin 4 := s
    refine ⟨c, d, i + 1, t, f, ⟨hne, hcd, ?_, (hpar s t).2.2.1
      ((isOver_eq_iff_mod_two hD' (c, s) _).1 hs) ((isOver_eq_iff_mod_two hD' (d, t) _).1 ht)⟩,
      hfin c d ▸ he, hsign⟩
    exact (congrArg (fun i : Fin 4 => D'.edge (c, i)) (hpar s t).1).trans
      ((congrArg D'.edge hdc.symm).trans (D'.edge_edge _))
  · -- one of the two sides of the bigon is over at both ends
    have key : ∀ (c d : Fin D'.numCrossings) (s t : Fin 4)
        (f : Fin D.numCrossings → Fin D'.numCrossings), D'.IsBigon c d s t → (s : ℕ) % 2 = 0 →
        D'.IsErasure {c, d} D.toUnorientedDiagram f → (∀ x, D.isPositive x = D'.isPositive (f x)) →
        ∃ parallel firstPositive, AddsOrientedBigon parallel firstPositive (orientedCode D hD)
          (orientedCode D' hD') := by
      rintro c d s t f ⟨hne, hcd, hdc, ho⟩ hs he hsign
      let x : Fin D'.numCrossings × Fin 4 := (c, s + 3)
      let y : Fin D'.numCrossings × Fin 4 := (d, t)
      have hs' : s + 3 + 1 = s := (hpar s t).2.1
      refine ⟨_, _, x, y, hne, (congrArg (fun i => D'.edge (c, i)) hs').trans hcd,
        (congrArg D'.edge hdc.symm).trans (D'.edge_edge _),
        (isOver_eq_iff_mod_two hD' x true).2 ((hpar s t).2.2.2.1 hs),
        (isOver_eq_iff_mod_two hD' y false).2 (ho.symm.trans hs),
        decide_eq_true_iff, decide_eq_true_iff,
        (erasesCarrying_iff hD hD' (hnodup hne)).2 ⟨f, (hfin c d).symm ▸ he, hsign⟩⟩
    rintro ⟨c, d, s, t, f, hb, he, hsign⟩
    rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
    · exact key c d s t f hb hs he hsign
    · obtain ⟨hne, hcd, hdc, ho⟩ := hb
      have ht : ((t + 1 : Fin 4) : ℕ) % 2 = 0 := (hpar t (s + 3)).2.2.1 (ho.symm.trans hs)
        ((hpar s t).2.2.2.2 hs) |>.trans ((hpar s t).2.2.2.2 hs)
      refine key d c (t + 1) (s + 3) f ⟨hne.symm, ?_, ?_, ht.trans ((hpar s t).2.2.2.2 hs).symm⟩ ht
        (Finset.pair_comm c d ▸ he) hsign
      · rw [← hdc, D'.edge_edge]
      · rw [(hpar t s).1, (hpar s t).2.1, ← hcd, D'.edge_edge]

/-- **Second moves with ordered crossings.**  For planar oriented diagrams, `D'` has a renumbering
with the data of a second move from `D` exactly when `D'` is officially `D` with a bigon added, in
one of the four oriented forms. -/
theorem exists_data_iff (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (∃ E' : LinkDiagram, E'.IsIso D' ∧ Nonempty (ReidemeisterTwoData D E')) ↔
      ∃ parallel firstPositive, AddsOrientedBigon parallel firstPositive (orientedCode D hD)
        (orientedCode D' hD') := by
  rw [exists_addsOrientedBigon_iff hD hD']
  constructor
  · rintro ⟨E', hE', ⟨M⟩⟩
    exact isReidemeisterTwo_of_isIso hE' M.isReidemeisterTwo
  · intro h
    obtain ⟨E', hE', hM⟩ := exists_reidemeisterTwoData h
    exact ⟨E', hE'.symm, hM⟩

/-- The circles without crossings of a diagram stay when a bigon is taken out of it. -/
theorem loopsAmong_of_addsOrientedBigon (hD : D.IsPlanar) (hD' : D'.IsPlanar) {p q : Bool}
    (h : AddsOrientedBigon p q (orientedCode D hD) (orientedCode D' hD')) :
    LoopsAmong (orientedCode D' hD') (orientedCode D hD) := by
  obtain ⟨_, _, -, -, -, -, -, -, -, _, _, ⟨hl, -⟩, -⟩ := h
  intro b
  cases b
  · exact (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => by cases h)).trans_le
      (Nat.zero_le _)
  · have hcard : ∀ {E : LinkDiagram} (hE : E.IsPlanar), (Finset.univ.filter fun i =>
        (orientedCode E hE).2.loopDir i = true).card = (orientedCode E hE).1.loops := fun hE => by
      refine (congrArg Finset.card (Finset.filter_true_of_mem fun _ _ => rfl)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hcard, hcard, hl]
    exact Nat.le_add_right _ _

/-- **The official second moves are the second moves with ordered crossings.**  Two planar oriented
diagrams differ by one of the four oriented second moves exactly when, after a renumbering of one of
them, there are data of a second move that leads from the other diagram to it. -/
theorem isOrientedReidemeisterMove_iff (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (∃ parallel firstPositive, IsOrientedReidemeisterMove (.inr (.inl (parallel, firstPositive)))
      (orientedCode D hD) (orientedCode D' hD')) ↔
      (∃ E' : LinkDiagram, E'.IsIso D' ∧ Nonempty (ReidemeisterTwoData D E')) ∨
        ∃ E : LinkDiagram, E.IsIso D ∧ Nonempty (ReidemeisterTwoData D' E) := by
  rw [exists_data_iff hD hD', exists_data_iff hD' hD]
  constructor
  · rintro ⟨p, q, ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩⟩
    · exact Or.inl ⟨p, q, h⟩
    · exact Or.inr ⟨p, q, h⟩
  · rintro (⟨p, q, h⟩ | ⟨p, q, h⟩)
    · exact ⟨p, q, Or.inl ⟨⟨h, sameGenus _ _⟩, loopsAmong_of_addsOrientedBigon hD hD' h⟩⟩
    · exact ⟨p, q, Or.inr ⟨⟨h, sameGenus _ _⟩, loopsAmong_of_addsOrientedBigon hD' hD h⟩⟩

end Published2.Links.SecondMove
