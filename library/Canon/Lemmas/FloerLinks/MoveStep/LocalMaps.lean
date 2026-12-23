/-
Maps of moves in every surrounding, from one pair of tangles.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Models
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# Maps of moves from one pair of tangles

What the map of a move is asked of depends only on what is in the disc.  So pieces of two model
tangles that have the entries of a move and give inverse equivalences give maps of the move in all
pairs of diagrams that contain these tangles, in both directions.

* `FoamCat.sameInside_trans`: agreeing inside is transitive.
* `FoamCat.isMoveShape_of_sameInside`: the shape of a move is seen inside.
* `FoamCat.liesInLayers_of_sameInside`, `FoamCat.runsParallel_of_sameInside`,
  `FoamCat.isInternalCrossing_of_sameInside`, `FoamCat.meetsLater_of_sameInside`: so are the
  conditions on second and third moves.
* `FoamCat.IsMoveMatrix.of_sameInside`: **so are the entries of a move.**
* `FoamCat.isReidemeisterMap_of_isMoveMatrix`: a map made of such pieces is the map of a move.
* `FloerLinks.MovePlacement.hasLocalMaps_of_isMoveMatrix`: there are such maps in both
  directions.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D E F : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' m'' : ℕ}

/-- Agreeing inside is transitive. -/
theorem sameInside_trans (h : SameInside D E U m m') (h' : SameInside E F U m' m'') :
    SameInside D F U m m'' := by
  refine ⟨h.1.trans h'.1, by have := h.2.1; have := h'.2.1; omega, fun c d hc hcd => ?_⟩
  obtain ⟨c', hc', he, a, b, x, y⟩ := exists_crossing_of_sameInside h hc
  obtain ⟨a', b', x', y'⟩ := h'.2.2 c' d hc' (by omega)
  exact ⟨a.trans a', b.trans b', x.trans x', y.trans y'⟩

/-- Neighbours in the disc are neighbours in an agreeing diagram. -/
theorem sameArc_of_sameInside (h : SameInside D E U m m') {x y : Fin D.numEdges}
    (hxy : SameArc D U x y) :
    ∀ {x' y' : Fin E.numEdges}, D.tail x = E.tail x' → D.tail y = E.tail y' →
      SameArc E U x' y' := by
  induction hxy with
  | refl =>
    intro x' y' hx hy
    obtain rfl := E.tail_injective (hx.symm.trans hy)
    exact .refl
  | @tail b c _ hbc ih =>
    intro x' y' hx hy
    obtain ⟨hb, hc, hh⟩ := hbc
    obtain ⟨b', hb', tb, eb⟩ := exists_inDisc_of_sameInside h hb
    obtain ⟨c', hc', tc, ec⟩ := exists_inDisc_of_sameInside h hc
    obtain rfl := E.tail_injective (tc.symm.trans hy)
    rw [tb, eb, tc, ec] at hh
    exact (ih hx tb).tail ⟨hb', hc', hh⟩

/-- Where an arc enters the disc, one of an agreeing diagram does. -/
theorem entry_of_sameInside (h : SameInside D E U m m') {e : Fin D.numEdges} {e' : Fin E.numEdges}
    (he' : InDisc E U e') (ht : D.tail e = E.tail e')
    (he : InDisc D U e ∧ ∀ x, D.head x = D.tail e → ¬InDisc D U x) :
    InDisc E U e' ∧ ∀ x, E.head x = E.tail e' → ¬InDisc E U x := by
  refine ⟨he', fun x hx hin => ?_⟩
  obtain ⟨y, hy, -, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm h) hin
  exact he.2 y (by rw [← hh, hx, ht]) hy

/-- **The shape of a move depends only on what is inside.** -/
theorem isMoveShape_of_sameInside {a k : ℕ} (h : SameInside D E U m m')
    (hs : IsMoveShape D U m a k) : IsMoveShape E U m' a k := by
  obtain ⟨hk, hcard, hreach, hself, hthree⟩ := hs
  have h' := sameInside_symm h
  refine ⟨by have := h.2.1; omega, ?_, fun e' he' => ?_, fun ha c' hc' hs' => ?_,
    fun ha c₁ c₂ h₁ h₂ hs' => ?_⟩
  · rw [← hcard]
    refine Set.ncard_congr (fun e' he' => (exists_inDisc_of_sameInside h' he'.1).choose)
      (fun e' he' => ?_) (fun e₁ e₂ he₁ he₂ he => ?_) fun e he => ?_
    · obtain ⟨hin, ht, -⟩ := (exists_inDisc_of_sameInside h' he'.1).choose_spec
      exact entry_of_sameInside h' hin ht he'
    · obtain ⟨-, t₁, -⟩ := (exists_inDisc_of_sameInside h' he₁.1).choose_spec
      obtain ⟨-, t₂, -⟩ := (exists_inDisc_of_sameInside h' he₂.1).choose_spec
      exact E.tail_injective (by rw [t₁, t₂, he])
    · obtain ⟨e', hin, ht, -⟩ := exists_inDisc_of_sameInside h he.1
      refine ⟨e', entry_of_sameInside h hin ht he, D.tail_injective ?_⟩
      obtain ⟨-, t, -⟩ := (exists_inDisc_of_sameInside h' hin).choose_spec
      rw [← t, ht]
  · obtain ⟨e, he, ht, -⟩ := exists_inDisc_of_sameInside h' he'
    obtain ⟨x, hx, hxe⟩ := hreach e he
    obtain ⟨x', hx', htx, -⟩ := exists_inDisc_of_sameInside h hx.1
    exact ⟨x', entry_of_sameInside h hx' htx hx, sameArc_of_sameInside h hxe htx ht.symm⟩
  · obtain ⟨c, hc, -, q₁, -, q₃, -⟩ := exists_crossing_of_sameInside h' hc'
    exact hself ha c hc (sameArc_of_sameInside h' hs' q₁ q₃)
  · obtain ⟨d₁, hd₁, e₁, q₁, -, q₁', -⟩ := exists_crossing_of_sameInside h' h₁
    obtain ⟨d₂, hd₂, e₂, q₂, -, q₂', -⟩ := exists_crossing_of_sameInside h' h₂
    have := congrArg Fin.val (hthree ha d₁ d₂ hd₁ hd₂ (hs'.imp
      (And.imp (fun s => sameArc_of_sameInside h' s q₁ q₂)
        fun s => sameArc_of_sameInside h' s q₁' q₂')
      (And.imp (fun s => sameArc_of_sameInside h' s q₁ q₂')
        fun s => sameArc_of_sameInside h' s q₁' q₂)))
    exact Fin.ext (by omega)

/-- A crossing whose upper or lower segment is in the disc corresponds to one of the other
diagram. -/
theorem exists_crossing_of_inDisc (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (h : SameInside D E U m m') (hD : FitsDisc D U m) {c : Fin D.numCrossings}
    (hc : InDisc D U (D.overEdge c) ∨ InDisc D U (D.underEdge c)) :
    ∃ c' : Fin E.numCrossings, (c : ℕ) + m' = c' + m ∧
      D.tail (D.overEdge c) = E.tail (E.overEdge c') ∧
      D.head (D.overEdge c) = E.head (E.overEdge c') ∧
      D.tail (D.underEdge c) = E.tail (E.underEdge c') ∧
      D.head (D.underEdge c) = E.head (E.underEdge c') := by
  have hm : m ≤ (c : ℕ) := not_lt.1 fun hlt =>
    have ⟨ho, hu⟩ := not_inDisc_of_outer hU hint hD hlt
    hc.elim ho hu
  exact (exists_crossing_of_sameInside h hm).imp fun _ => And.right

/-- The layers of the strands are seen inside. -/
theorem liesInLayers_of_sameInside (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (h : SameInside D E U m m') (hE : FitsDisc E U m') {g : ℝ × ℝ → ℤ}
    (hl : LiesInLayers D U g) : LiesInLayers E U g := by
  have h' := sameInside_symm h
  refine ⟨fun e' he' => ?_, fun c' hc' => ?_⟩
  · obtain ⟨e, he, te, ee⟩ := exists_inDisc_of_sameInside h' he'
    rw [te, ee]
    exact hl.1 e he
  · obtain ⟨c, -, q₁, q₂, q₃, -⟩ := exists_crossing_of_inDisc hU hint h' hE (.inl hc')
    rw [q₁, q₃]
    exact hl.2 c (by rwa [InDisc, ← q₁, ← q₂])

/-- What comes after what on a strand is seen inside. -/
theorem leadsOn_of_sameInside (h : SameInside D E U m m') {e e' : Fin D.numEdges}
    (hl : LeadsOn D U e e') : ∀ {x x' : Fin E.numEdges}, D.tail e = E.tail x →
      D.tail e' = E.tail x' → LeadsOn E U x x' := by
  have step : ∀ {e e' : Fin D.numEdges}, InDisc D U e ∧ InDisc D U e' ∧ D.tail e' = D.head e →
      ∀ {x x' : Fin E.numEdges}, D.tail e = E.tail x → D.tail e' = E.tail x' →
        InDisc E U x ∧ InDisc E U x' ∧ E.tail x' = E.head x := by
    rintro e e' ⟨he, he', hh⟩ x x' hx hx'
    obtain ⟨y, hy, ty, ey⟩ := exists_inDisc_of_sameInside h he
    obtain ⟨y', hy', ty', -⟩ := exists_inDisc_of_sameInside h he'
    obtain rfl := E.tail_injective (ty.symm.trans hx)
    obtain rfl := E.tail_injective (ty'.symm.trans hx')
    exact ⟨hy, hy', by rw [← ty', hh, ey]⟩
  induction hl with
  | single hs => exact fun hx hx' => .single (step hs hx hx')
  | tail _ hs ih =>
    intro x x' hx hx'
    obtain ⟨y, -, ty, -⟩ := exists_inDisc_of_sameInside h hs.1
    exact (ih hx ty).tail (step hs ty hx')

/-- Only a segment in the disc leads on. -/
theorem LeadsOn.inDisc {e e' : Fin D.numEdges} (h : LeadsOn D U e e') :
    InDisc D U e ∧ InDisc D U e' := by
  induction h with
  | single h => exact ⟨h.1, h.2.1⟩
  | tail _ h ih => exact ⟨ih.1, h.2.1⟩

/-- Whether two strands run the same way is seen inside. -/
theorem runsParallel_of_sameInside (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (h : SameInside D E U m m') (hD : FitsDisc D U m) (hp : RunsParallel D U) :
    RunsParallel E U := by
  obtain ⟨c, c', ho, hu⟩ := hp
  obtain ⟨d, -, q₁, -, q₂, -⟩ := exists_crossing_of_inDisc hU hint h hD (.inl ho.inDisc.1)
  obtain ⟨d', -, q₁', -, q₂', -⟩ := exists_crossing_of_inDisc hU hint h hD (.inl ho.inDisc.2)
  exact ⟨d, d', leadsOn_of_sameInside h ho q₁ q₁', leadsOn_of_sameInside h hu q₂ q₂'⟩

/-- Which crossing the moving strand passes is seen inside. -/
theorem isInternalCrossing_of_sameInside (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (h : SameInside D E U m m') (hE : FitsDisc E U m') {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hcc : (c : ℕ) + m' = c' + m) (hm : m ≤ (c : ℕ))
    (hc : IsInternalCrossing D U c) : IsInternalCrossing E U c' := by
  have h' := sameInside_symm h
  obtain ⟨hin, hc⟩ := hc
  have left : ∀ {b : Fin E.numCrossings} {d : Fin D.numCrossings},
      E.tail (E.overEdge b) = D.tail (D.overEdge d) →
      E.head (E.overEdge b) = D.head (D.overEdge d) →
      E.tail (E.underEdge b) = D.tail (D.underEdge d) →
      E.head (E.underEdge b) = D.head (D.underEdge d) →
        (E.IsPositive b ↔ D.IsPositive d) ∧ D.tail (D.leftStrand d) = E.tail (E.leftStrand b) := by
    intro b d q₁ q₂ q₃ q₄
    have hp := (node_congr q₁ q₂ q₃ q₄).2
    refine ⟨hp, ?_⟩
    unfold DrawnDiagram.leftStrand
    by_cases hb : E.IsPositive b
    · rw [if_pos hb, if_pos (hp.1 hb), q₁]
    · rw [if_neg hb, if_neg fun q => hb (hp.2 q), q₃]
  refine ⟨?_, fun b b' hb hb' hne hne' => ?_⟩
  · obtain ⟨q₁, q₂, -⟩ := h.2.2 c c' hm hcc
    rwa [InDisc, ← q₁, ← q₂]
  · obtain ⟨d, e, q₁, q₂, q₃, q₄⟩ := exists_crossing_of_inDisc hU hint h' hE (.inl hb)
    obtain ⟨d', e', p₁, p₂, p₃, p₄⟩ := exists_crossing_of_inDisc hU hint h' hE (.inl hb')
    obtain ⟨s, l⟩ := left q₁ q₂ q₃ q₄
    obtain ⟨s', l'⟩ := left p₁ p₂ p₃ p₄
    obtain ⟨ha, hp⟩ := hc d d' (by rwa [InDisc, ← q₁, ← q₂]) (by rwa [InDisc, ← p₁, ← p₂])
      (fun q => hne (Fin.ext (by rw [q] at e; omega)))
      fun q => hne' (Fin.ext (by rw [q] at e'; omega))
    exact ⟨sameArc_of_sameInside h ha l l', s.trans (hp.trans s'.symm)⟩

/-- Whether its over strand meets another one after a crossing is seen inside. -/
theorem meetsLater_of_sameInside (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (h : SameInside D E U m m') (hD : FitsDisc D U m) {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hcc : (c : ℕ) + m' = c' + m) (hm : m ≤ (c : ℕ))
    (hc : MeetsLater D U c) : MeetsLater E U c' := by
  obtain ⟨b, hl⟩ := hc
  obtain ⟨q, -⟩ := h.2.2 c c' hm hcc
  obtain ⟨d, -, q₁, -, q₂, -⟩ := exists_crossing_of_inDisc hU hint h hD
    (hl.imp (fun hl => hl.inDisc.2) fun hl => hl.inDisc.2)
  exact ⟨d, hl.imp (fun hl => leadsOn_of_sameInside h hl q q₁)
    fun hl => leadsOn_of_sameInside h hl q q₂⟩

/-- The sign of a crossing is seen inside. -/
theorem isPositive_of_sameInside (h : SameInside D E U m m') {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hcc : (c : ℕ) + m' = c' + m) (hm : m ≤ (c : ℕ)) :
    D.IsPositive c ↔ E.IsPositive c' :=
  have ⟨q₁, q₂, q₃, q₄⟩ := h.2.2 c c' hm hcc
  (node_congr q₁ q₂ q₃ q₄).2

/-- The sign of a crossing as a number is seen inside. -/
theorem crossingSign_of_sameInside (h : SameInside D E U m m') {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hcc : (c : ℕ) + m' = c' + m) (hm : m ≤ (c : ℕ)) :
    D.crossingSign c = E.crossingSign c' := by
  unfold DrawnDiagram.crossingSign
  congr 1
  exact propext (isPositive_of_sameInside h hcc hm)

section Matrix

variable {N : ℕ} {D' E' : DrawnDiagram} {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- First moves are seen inside. -/
theorem IsFirstMove.of_sameInside (h : SameInside D E U m m') (h' : SameInside D' E' U m m')
    (hm : IsFirstMove D D' U m) : IsFirstMove E E' U m' :=
  ⟨isMoveShape_of_sameInside h hm.1, isMoveShape_of_sameInside h' hm.2⟩

/-- The entries of a first move are seen inside. -/
theorem HasFirstEntries.of_sameInside (h' : SameInside D' E' U m m')
    (he : HasFirstEntries D' m tf tg) : HasFirstEntries E' m' tf tg := by
  refine ⟨fun c hc => ?_, he.2⟩
  obtain ⟨d, -, e, -⟩ := exists_crossing_of_sameInside (sameInside_symm h') hc.ge
  rw [isPositive_of_sameInside (sameInside_symm h') e hc.ge]
  exact he.1 d (by omega)

variable (hU : Convex ℝ U) (hint : (interior U).Nonempty) (h : SameInside D E U m m')
  (h' : SameInside D' E' U m m')
include hU hint h h'

/-- Layers of both diagrams are seen inside. -/
theorem lieInSameLayers_of_sameInside (hE : FitsDisc E U m') (hE' : FitsDisc E' U m')
    (hl : LieInSameLayers D D' U) : LieInSameLayers E E' U :=
  have ⟨l, l', hl, hl', he⟩ := hl
  ⟨l, l', liesInLayers_of_sameInside hU hint h hE hl, liesInLayers_of_sameInside hU hint h' hE' hl',
    he⟩

/-- Second moves are seen inside. -/
theorem IsSecondMove.of_sameInside (hE : FitsDisc E U m') (hE' : FitsDisc E' U m')
    (hm : IsSecondMove D D' U m) : IsSecondMove E E' U m' :=
  ⟨isMoveShape_of_sameInside h hm.1, isMoveShape_of_sameInside h' hm.2.1,
    lieInSameLayers_of_sameInside hU hint h h' hE hE' hm.2.2⟩

omit h in
/-- The entries of a second move are seen inside. -/
theorem HasSecondEntries.of_sameInside (hD' : FitsDisc D' U m) (hE' : FitsDisc E' U m')
    (he : HasSecondEntries D' U m tf tg) : HasSecondEntries E' U m' tf tg := by
  have par : RunsParallel D' U ↔ RunsParallel E' U :=
    ⟨runsParallel_of_sameInside hU hint h' hD',
      runsParallel_of_sameInside hU hint (sameInside_symm h') hE'⟩
  refine ⟨fun q => he.1 (par.2 q), fun q => he.2.1 (mt par.1 q), fun c hc => ?_, he.2.2.2⟩
  obtain ⟨d, -, e, -⟩ := exists_crossing_of_sameInside (sameInside_symm h') hc.ge
  rw [crossingSign_of_sameInside (sameInside_symm h') e hc.ge]
  exact he.2.2.1 d (by omega)

/-- Third moves and their entries are seen inside. -/
theorem IsThirdMove.of_sameInside (hD : FitsDisc D U m) (hD' : FitsDisc D' U m)
    (hE : FitsDisc E U m') (hE' : FitsDisc E' U m') {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (hm : IsThirdMove D D' U m c c')
    (he : HasThirdEntries m c c' tf tg) :
    ∃ d d', IsThirdMove E E' U m' d d' ∧ HasThirdEntries m' d d' tf tg := by
  obtain ⟨hs, hs', hl, hc, hc', hlater⟩ := hm
  obtain ⟨hf, hg, hcf, hcg⟩ := he
  have hm : m ≤ (c : ℕ) := not_lt.1 fun hlt => (not_inDisc_of_outer hU hint hD hlt).1 hc.1
  have hm' : m ≤ (c' : ℕ) := not_lt.1 fun hlt => (not_inDisc_of_outer hU hint hD' hlt).1 hc'.1
  obtain ⟨d, hd, e, -⟩ := exists_crossing_of_sameInside h hm
  obtain ⟨d', hd', e', -⟩ := exists_crossing_of_sameInside h' hm'
  have later : MeetsLater D U c ↔ MeetsLater E U d :=
    ⟨meetsLater_of_sameInside hU hint h hD e hm,
      meetsLater_of_sameInside hU hint (sameInside_symm h) hE e.symm hd⟩
  have later' : MeetsLater D' U c' ↔ MeetsLater E' U d' :=
    ⟨meetsLater_of_sameInside hU hint h' hD' e' hm',
      meetsLater_of_sameInside hU hint (sameInside_symm h') hE' e'.symm hd'⟩
  have k : (c : ℕ) - m = d - m' := by omega
  have k' : (c' : ℕ) - m = d' - m' := by omega
  unfold IsFilteredAt at hcf hcg
  rw [k, k', crossingSign_of_sameInside h e hm, crossingSign_of_sameInside h' e' hm'] at hcf hcg
  exact ⟨d, d', ⟨isMoveShape_of_sameInside h hs, isMoveShape_of_sameInside h' hs',
    lieInSameLayers_of_sameInside hU hint h h' hE hE' hl,
    isInternalCrossing_of_sameInside hU hint h hE e hm hc,
    isInternalCrossing_of_sameInside hU hint h' hE' e' hm' hc', by rwa [← later, ← later']⟩,
    hf, hg, hcf, hcg⟩

/-- **The entries of a move are seen inside.** -/
theorem IsMoveMatrix.of_sameInside (hD : FitsDisc D U m) (hD' : FitsDisc D' U m)
    (hE : FitsDisc E U m') (hE' : FitsDisc E' U m') (hm : IsMoveMatrix D D' U m tf tg) :
    IsMoveMatrix E E' U m' tf tg := by
  rcases hm with ⟨hm, he⟩ | ⟨hm, he⟩ | ⟨hm, he⟩ | ⟨hm, he⟩ | ⟨c, c', hm, he⟩
  exacts [.inl ⟨hm.of_sameInside h h', he.of_sameInside h'⟩,
    .inr (.inl ⟨hm.of_sameInside h' h, he.of_sameInside h⟩),
    .inr (.inr (.inl ⟨hm.of_sameInside hU hint h h' hE hE', he.of_sameInside hU hint h' hD' hE'⟩)),
    .inr (.inr (.inr (.inl ⟨hm.of_sameInside hU hint h' h hE' hE,
      he.of_sameInside hU hint h hD hE⟩))),
    .inr (.inr (.inr (.inr (hm.of_sameInside hU hint h h' hD hD' hE hE' he))))]

omit hU hint in
/-- **A map made of the pieces of a move is the map of the move**, whatever lies outside. -/
theorem isReidemeisterMap_of_isMoveMatrix (hA : AgreeOutside D D' U m)
    (ht : IsTangleEquivalence D D' U m tf tg) (hm : IsMoveMatrix D D' U m tf tg)
    (hE : AgreeOutside E E' U m') {f : GradedChainMap N E E' 0} (hf : IsLocalMapWith U m' tf f) :
    IsReidemeisterMap U f :=
  ⟨m', tf, tg, hE, hf,
    fun F F' n hF hn hn' => ht F F' n hF (sameInside_trans h hn) (sameInside_trans h' hn'),
    hm.of_sameInside hA.1.convex hA.2.2.1 h h' hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1 hE.2.2.2.2.2.1
      hE.2.2.2.2.2.2.1⟩

end Matrix

end FoamCat

namespace FloerLinks.MovePlacement

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Maps of a move in both directions**, in every surrounding, from the pieces of one. -/
theorem hasLocalMaps_of_isMoveMatrix {N : ℕ} {S S' : DrawnDiagram} {U : Set (ℝ × ℝ)}
    {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hA : AgreeOutside S S' U 0)
    (ht : IsTangleEquivalence S S' U 0 tf tg) (hm : IsMoveMatrix S S' U 0 tf tg) :
    HasLocalMaps N S S' U ∧ HasLocalMaps N S' S U :=
  ⟨fun E E' m hE hs hs' =>
      have ⟨f, _, hf, _⟩ := ht E E' m hE hs hs'
      ⟨f, isReidemeisterMap_of_isMoveMatrix hs hs' hA ht hm hE hf⟩,
    fun E' E m hE hs' hs =>
      have ⟨_, g, _, hg, _⟩ := ht E E' m hE.symm hs hs'
      ⟨g, isReidemeisterMap_of_isMoveMatrix hs' hs hA.symm ht.symm hm.symm hE hg⟩⟩

end FloerLinks.MovePlacement
