import Canon.Lemmas.LinkPoly.SkeinVanishing
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoveCodes
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Triangle
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleCircles
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps

/-!
# Reidemeister moves with ordered crossings

The maps of Reidemeister moves on Khovanov complexes are given for moves in a standard form, in
which the crossings of the move come last and a third move, or the move between the mirror images,
has a given configuration. Up to renumbering the crossings these are exactly the official moves of
codes.

## Main results

* `Published3.Links.OrderedMoves.exists_isOrientedMove_iff`: the moves of oriented codes.
* `Published3.Links.OrderedMoves.isReidemeisterMove_iff`: the moves of unoriented codes.
* `Published3.Links.OrderedMoves.isOmega3_iff`: the third moves among them.
-/

namespace Published3.Links.OrderedMoves

open Diagram Diagram.PD Canon.LinkHomology
open Canon (LinkDiagram)

variable {D D' : LinkDiagram}

/-! ### Moves in standard form -/

/-- A third move in the second configuration is a third move. -/
theorem isReidemeisterThree_of_mirror (M : ReidemeisterThreeData D.mirror D'.mirror) :
    D.IsReidemeisterThree D' := by
  obtain ⟨a, d, c, s, t, u, htri, -, -, hslide⟩ :=
    KhovanovRozansky.exists_triangle_mirrorThree M
  exact ⟨M.numFreeCircles_eq.symm, a, d, c, s, t, u,
    (Equiv.swap (M.crossingA : Fin D.numCrossings) M.crossingB).trans (finCongr M.numCrossings_eq),
    htri, fun x => Bool.not_inj (M.isPositive_eq x),
    KhovanovRozansky.edge_slide_mirror M hslide⟩

/-- A first move is in standard form when its crossing is numbered last. -/
theorem exists_renumber_of_isKink {c : Fin D'.numCrossings} {s : Fin 4}
    {e : Fin D.numCrossings → Fin D'.numCrossings} (hk : D'.IsKink c s)
    (he : D'.IsErasure {c} D.toUnorientedDiagram e)
    (hp : ∀ x, D.isPositive x = D'.isPositive (e x)) :
    ∃ (σ : Fin D'.numCrossings ≃ Fin (D.numCrossings + 1))
      (M : ReidemeisterOneData D (D'.renumber σ)), M.s = s ∧ σ c = M.crossing := by
  have hcard : D.numCrossings + 1 = D'.numCrossings := by simpa using he.numCrossings_add
  have hsurj : Function.Surjective (Fin.snoc e c : Fin (D.numCrossings + 1) → _) := fun x => by
    by_cases hx : x = c
    · exact ⟨Fin.last _, by simp [hx]⟩
    · obtain ⟨y, rfl⟩ := (he.mem_range x).2 (by simpa using hx)
      exact ⟨y.castSucc, by simp⟩
  let σ : Fin D'.numCrossings ≃ Fin (D.numCrossings + 1) := (Equiv.ofBijective _
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hcard]⟩)).symm
  have hc : σ c = Fin.last _ := σ.symm.injective (by simp [σ])
  have hold : σ ∘ e = Fin.castSucc := funext fun y => σ.symm.injective (by simp [σ])
  have hS : ({c} : Finset _).map σ.toEmbedding = {Fin.last D.numCrossings} :=
    (Finset.map_singleton _ _).trans (congrArg _ hc)
  exact ⟨σ, {
    numCrossings_eq := rfl
    s := s
    isKink := by
      show (D'.renumber σ).edge (Fin.last D.numCrossings, s) = (Fin.last D.numCrossings, s + 1)
      rw [← hc]
      exact (LinkDiagram.renumber_edge σ (c, s)).trans (congrArg (Prod.map σ id) hk)
    isErasure := hold ▸ hS ▸ LinkDiagram.isErasure_renumber σ he
    isPositive_eq := fun x => (hp x).trans
      ((congrArg D'.isPositive (σ.symm_apply_apply _)).symm.trans
        (congrArg (fun y => D'.isPositive (σ.symm y)) (congrFun hold x))) }, rfl, hc⟩

/-- A first move is in standard form up to the numbering of the crossings. -/
theorem exists_reidemeisterOneData (h : D'.IsReidemeisterOne D) :
    ∃ E, D'.IsIso E ∧ Nonempty (ReidemeisterOneData D E) := by
  obtain ⟨c, s, e, hk, he, hp⟩ := h
  obtain ⟨σ, M, -⟩ := exists_renumber_of_isKink hk he hp
  exact ⟨_, LinkDiagram.isIso_renumber σ, ⟨M⟩⟩

/-- A second move with the side from the first new crossing starting on the lower strand is in
normal form when the two new crossings are numbered last. -/
theorem exists_renumber_of_isBigon {E D : LinkDiagram}
    {c d : Fin E.numCrossings} {s t : Fin 4} {e : Fin D.numCrossings → Fin E.numCrossings}
    (hb : E.IsBigon c d s t) (he : E.IsErasure {c, d} D.toUnorientedDiagram e)
    (hsign : ∀ x, D.isPositive x = E.isPositive (e x)) (hs : (s : ℕ) % 2 = 0) :
    ∃ (σ : Fin E.numCrossings ≃ Fin (D.numCrossings + 2))
      (M : ReidemeisterTwoData D (E.renumber σ)), M.s = s ∧ M.t = t ∧ σ c = M.crossingA ∧
        σ d = M.crossingB := by
  classical
  have hcard : D.numCrossings + 2 = E.numCrossings := by
    simpa [Finset.card_pair hb.1] using he.numCrossings_add
  have hsurj : Function.Surjective (Fin.append e ![c, d]) := by
    intro x
    by_cases hx : x ∈ ({c, d} : Finset _)
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨Fin.natAdd _ 0, by simp⟩
      · exact ⟨Fin.natAdd _ 1, by simp [Finset.mem_singleton.1 hx]⟩
    · obtain ⟨y, rfl⟩ := (he.mem_range x).2 hx
      exact ⟨y.castAdd 2, by simp⟩
  let σ : Fin E.numCrossings ≃ Fin (D.numCrossings + 2) := (Equiv.ofBijective _
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hcard]⟩)).symm
  have hold : ∀ y, σ (e y) = oldCrossing rfl y := fun y =>
    σ.symm.injective (by simp [σ, oldCrossing])
  have hnew : σ c = newCrossing rfl 0 ∧ σ d = newCrossing rfl 1 :=
    ⟨σ.symm.injective (by simp [σ, newCrossing]), σ.symm.injective (by simp [σ, newCrossing])⟩
  let D' := E.renumber σ
  have key : ∀ (a b : Fin D'.numCrossings) (f : Fin D.numCrossings → Fin D'.numCrossings),
      σ c = a → σ d = b → σ ∘ e = f →
      D'.IsBigon a b s t ∧ D'.IsErasure {a, b} D.toUnorientedDiagram f := by
    rintro _ _ _ rfl rfl rfl
    obtain ⟨hcd, h₁, h₂, hpar⟩ := hb
    refine ⟨⟨σ.injective.ne hcd, (LinkDiagram.renumber_edge σ (c, s)).trans (by rw [h₁]; rfl),
      (LinkDiagram.renumber_edge σ (c, s + 3)).trans (by rw [h₂]; rfl), hpar⟩, ?_⟩
    have := LinkDiagram.isErasure_renumber σ he
    have hm : ({c, d} : Finset _).map σ.toEmbedding = {σ c, σ d} := by
      rw [Finset.map_insert, Finset.map_singleton]
      rfl
    exact hm ▸ this
  obtain ⟨hb', he'⟩ := key (newCrossing rfl 0) (newCrossing rfl 1) (oldCrossing rfl) hnew.1 hnew.2
    (funext hold)
  have hcount := hb'.card_circle_avoiding hs he'
  let φ := (Finite.equivFinOfCardEq hcount).symm
  choose p hp using fun k => markedCircle_surjective (D := D'.toUnorientedDiagram) _ (φ k).1
  refine ⟨σ, {
    numCrossings_eq := rfl
    s := s
    t := t
    s_even := hs
    isBigon := hb'
    isErasure := he'
    isPositive_eq := fun y => by
      show D.isPositive y = E.isPositive (σ.symm (oldCrossing rfl y))
      rw [← hold, σ.symm_apply_apply]
      exact hsign y
    freeCircle := p
    freeCircle_injective := fun k k' h => by
      simp only [hp] at h
      exact φ.injective (Subtype.ext h)
    freeCircle_range := fun C => ⟨?_, fun hC => ⟨φ.symm ⟨C, hC⟩, by rw [hp, φ.apply_symm_apply]⟩⟩
  }, rfl, rfl, hnew⟩
  rintro ⟨k, rfl⟩
  rw [hp]
  exact (φ k).2

/-- **Moves in standard form**: up to the numbering of the crossings, a move in standard form leads
from one code to another exactly when the second is the first with a kink or a bigon added, or with
a triangle slid. -/
theorem exists_reidemeisterMove_iff :
    (∃ E E' : LinkDiagram, D.IsIso E ∧ D'.IsIso E' ∧ Nonempty (ReidemeisterMove E E')) ↔
      D'.IsReidemeisterOne D ∨ D'.IsReidemeisterTwo D ∨ D.IsReidemeisterThree D' := by
  constructor
  · rintro ⟨E, E', h, h', ⟨M | M | M | M⟩⟩
    · exact .inl (OrientedMoveCodes.isReidemeisterOne_congr h'.symm h.symm
        ⟨_, _, _, M.isKink, M.isErasure, M.isPositive_eq⟩)
    · exact .inr (.inl (OrientedMoveCodes.isReidemeisterTwo_congr h'.symm h.symm
        ⟨_, _, _, _, _, M.isBigon, M.isErasure, M.isPositive_eq⟩))
    · exact .inr (.inr (OrientedMoveCodes.isReidemeisterThree_congr h.symm h'.symm
        M.isReidemeisterThree))
    · exact .inr (.inr (OrientedMoveCodes.isReidemeisterThree_congr h.symm h'.symm
        (isReidemeisterThree_of_mirror M)))
  · rintro (h | h | h)
    · obtain ⟨E, hE, ⟨M⟩⟩ := exists_reidemeisterOneData h
      exact ⟨D, E, D.isIso_refl, hE, ⟨.one M⟩⟩
    · obtain ⟨E, hE, ⟨M⟩⟩ := exists_reidemeisterTwoData h
      exact ⟨D, E, D.isIso_refl, hE, ⟨.two M⟩⟩
    · obtain ⟨E, E', hE, hE', ⟨⟨M⟩⟩ | ⟨⟨M⟩⟩⟩ := exists_standard_of_isReidemeisterThree h
      exacts [⟨E, E', hE, hE', ⟨.three M⟩⟩, ⟨E, E', hE, hE', ⟨.mirrorThree M⟩⟩]

/-- Third moves in standard form are the third moves, up to the numbering of the crossings. -/
theorem exists_reidemeisterThreeData_iff :
    (∃ E E' : LinkDiagram, D.IsIso E ∧ D'.IsIso E' ∧ (Nonempty (ReidemeisterThreeData E E') ∨
      Nonempty (ReidemeisterThreeData E.mirror E'.mirror))) ↔ D.IsReidemeisterThree D' := by
  refine ⟨?_, exists_standard_of_isReidemeisterThree⟩
  rintro ⟨E, E', h, h', ⟨⟨M⟩⟩ | ⟨⟨M⟩⟩⟩
  exacts [OrientedMoveCodes.isReidemeisterThree_congr h.symm h'.symm M.isReidemeisterThree,
    OrientedMoveCodes.isReidemeisterThree_congr h.symm h'.symm (isReidemeisterThree_of_mirror M)]

/-! ### The moves of official codes -/

/-- **Moves of oriented codes.** One oriented official code is another one with a curl or a bigon
added, or with a strand moved across a crossing, exactly when the translated codes differ by a move
in standard form, up to the numbering of the crossings. -/
theorem exists_isOrientedMove_iff {X Y : Σ D : PD, D.Orientation} :
    (∃ τ, IsOrientedMove τ X Y) ↔ ∃ E E' : LinkDiagram, (X.1.toLinkDiagram X.2).IsIso E ∧
      (Y.1.toLinkDiagram Y.2).IsIso E' ∧ Nonempty (ReidemeisterMove E E') := by
  rw [exists_reidemeisterMove_iff, ← OrientedMoveCodes.exists_addsOrientedCurl_iff,
    ← OrientedMoveCodes.exists_addsOrientedBigon_iff,
    ← OrientedMoveCodes.exists_flipsOrientedTriangle_iff]
  constructor
  · rintro ⟨⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩, h⟩
    exacts [.inl ⟨_, _, h⟩, .inr (.inl ⟨_, _, h.1⟩), .inr (.inr ⟨_, _, _, h⟩)]
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩)
    exacts [⟨.inl (_, _), h⟩, ⟨.inr (.inl (_, _)), h, sameGenus _ _⟩, ⟨.inr (.inr (_, _, _)), h⟩]

variable {P Q : PD}

/-- For any orientation of the larger of two official codes that differ by a bigon there is one of
the smaller such that the translated codes differ by a second move. -/
theorem exists_isReidemeisterTwo_of_addsBigon (h : P.AddsBigon Q) (q : Q.Orientation) :
    ∃ p : P.Orientation, (Q.toLinkDiagram q).IsReidemeisterTwo (P.toLinkDiagram p) := by
  obtain ⟨a, b, hab, h₁, h₂, hover, he⟩ := h
  obtain ⟨p, f, r, hf, hout⟩ := he.exists_erasesCarrying q
  obtain ⟨⟨c, s⟩, rfl⟩ := (Q.slotAt (Q.underInPos q)).surjective a
  obtain ⟨⟨d, t⟩, rfl⟩ := (Q.slotAt (Q.underInPos q)).surjective b
  have hS : ([c, d] : List Q.Crossing).toFinset = {c, d} := by simp
  exact ⟨p, c, d, s + 1, t, f, (UnorientedMoves.isBigon_slotCode_iff
    OrientedMoveCodes.isOver_one_add_underInPos c d s t).2 ⟨hab, h₁, h₂, hover⟩,
    hS ▸ OrientedMoves.isErasure_of_erasesVia (by simpa using hab) hf hout,
    OrientedMoves.isPositiveAt_relabel hf.2.2.2.2 hout⟩

/-- Codes that differ by adding a curl or a bigon, or by a strand moved across a crossing, can be
oriented so that they differ by an oriented move. -/
theorem exists_isOrientedMove
    (h : (∃ positive, P.AddsCurl positive Q) ∨ P.AddsBigon Q ∨ P.FlipsTriangle Q) :
    ∃ (p : P.Orientation) (q : Q.Orientation), ∃ τ, IsOrientedMove τ ⟨P, p⟩ ⟨Q, q⟩ := by
  rcases h with ⟨_, d, hd, -, he⟩ | h | h
  · obtain ⟨q⟩ := Q.nonempty_orientation
    obtain ⟨p, τ, h⟩ := he.exists_isOrientedMove_curl hd q
    exact ⟨p, q, τ, h⟩
  · obtain ⟨q⟩ := Q.nonempty_orientation
    obtain ⟨p, h⟩ := exists_isReidemeisterTwo_of_addsBigon h q
    obtain ⟨_, _, h⟩ := (OrientedMoveCodes.exists_addsOrientedBigon_iff
      (X := ⟨P, p⟩) (Y := ⟨Q, q⟩)).2 h
    exact ⟨p, q, .inr (.inl (_, _)), h, sameGenus P Q⟩
  · obtain ⟨p⟩ := P.nonempty_orientation
    obtain ⟨q, h⟩ := OrientedMoveCodes.exists_isReidemeisterThree_of_flipsTriangle h p
    obtain ⟨_, _, _, h⟩ := (OrientedMoveCodes.exists_flipsOrientedTriangle_iff
      (X := ⟨P, p⟩) (Y := ⟨Q, q⟩)).2 h
    exact ⟨p, q, .inr (.inr (_, _, _)), h⟩

/-- **Moves of unoriented codes.** Two official codes differ by a Reidemeister move exactly when,
for some orientations, the translated codes differ by a move in standard form in one of the two
directions, up to the numbering of the crossings. -/
theorem isReidemeisterMove_iff : P.IsReidemeisterMove Q ↔
    ∃ (p : P.Orientation) (q : Q.Orientation) (E E' : LinkDiagram),
      (P.toLinkDiagram p).IsIso E ∧ (Q.toLinkDiagram q).IsIso E' ∧
        (Nonempty (ReidemeisterMove E E') ∨ Nonempty (ReidemeisterMove E' E)) := by
  have iff : ∀ {P Q : PD} (p : P.Orientation) (q : Q.Orientation),
      (∃ τ, IsOrientedMove τ ⟨P, p⟩ ⟨Q, q⟩) ↔ ∃ E E' : LinkDiagram, (P.toLinkDiagram p).IsIso E ∧
        (Q.toLinkDiagram q).IsIso E' ∧ Nonempty (ReidemeisterMove E E') :=
    fun {P Q} p q => exists_isOrientedMove_iff (X := ⟨P, p⟩) (Y := ⟨Q, q⟩)
  constructor
  · have key : ((∃ positive, P.AddsCurl positive Q) ∨ P.AddsBigon Q ∨ P.FlipsTriangle Q) ∨
        (∃ positive, Q.AddsCurl positive P) ∨ Q.AddsBigon P ∨ Q.FlipsTriangle P →
        ∃ (p : P.Orientation) (q : Q.Orientation) (E E' : LinkDiagram),
          (P.toLinkDiagram p).IsIso E ∧ (Q.toLinkDiagram q).IsIso E' ∧
            (Nonempty (ReidemeisterMove E E') ∨ Nonempty (ReidemeisterMove E' E)) := by
      rintro (h | h)
      · obtain ⟨p, q, h⟩ := exists_isOrientedMove h
        obtain ⟨E, E', hE, hE', M⟩ := (iff p q).1 h
        exact ⟨p, q, E, E', hE, hE', .inl M⟩
      · obtain ⟨q, p, h⟩ := exists_isOrientedMove h
        obtain ⟨E', E, hE', hE, M⟩ := (iff q p).1 h
        exact ⟨p, q, E, E', hE, hE', .inr M⟩
    rintro ((h | h) | ⟨h | h, -⟩ | (h | h))
    exacts [key (.inl (.inl h)), key (.inr (.inl h)), key (.inl (.inr (.inl h))),
      key (.inr (.inr (.inl h))), key (.inl (.inr (.inr h))), key (.inr (.inr (.inr h)))]
  · rintro ⟨p, q, E, E', hE, hE', M | M⟩
    · obtain ⟨τ, h⟩ := (iff p q).2 ⟨E, E', hE, hE', M⟩
      exact h.isReidemeisterMove
    · obtain ⟨τ, h⟩ := (iff q p).2 ⟨E', E, hE', hE, M⟩
      exact h.isReidemeisterMove.symm

/-- **Third moves.** Two official codes differ by a third move exactly when, for some orientations,
the translated codes or their mirror images differ by a third move in standard form, up to the
numbering of the crossings. -/
theorem isOmega3_iff : P.IsOmega3 Q ↔
    ∃ (p : P.Orientation) (q : Q.Orientation) (E E' : LinkDiagram),
      (P.toLinkDiagram p).IsIso E ∧ (Q.toLinkDiagram q).IsIso E' ∧
        (Nonempty (ReidemeisterThreeData E E') ∨
          Nonempty (ReidemeisterThreeData E.mirror E'.mirror)) :=
  OrientedMoveCodes.isOmega3_iff.trans (exists_congr fun _ => exists_congr fun _ =>
    exists_reidemeisterThreeData_iff.symm)

end Published3.Links.OrderedMoves
