/-
Isotopic oriented tangle diagrams are the diagrams of isotopic tangles in space.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.VerticalEnds
import Canon.Lemmas.Links2.Proofs.SlicedTangle.CurlRemoval
import Canon.Lemmas.Tangle.EraseArc
import Canon.Lemmas.Tangle.FramedEndSets
import Canon.Lemmas.Tangle.Straighten
import Canon.Lemmas.Tangle.TransversalSingle

/-!
# Oriented tangle diagrams and oriented tangles in space

Cautis and Kamnitzer take a tangle to be a proper embedding of arcs and circles into
`ℝ² × [0, 1]` with standard end points, and read its diagram from the bottom up as caps, cups and
crossings. Here tangles are the parametrised tangles `TangleB a c` in a box. Every oriented tangle
has a diagram, every diagram is a diagram of a tangle, and two diagrams are isotopic, that is,
related by planar isotopy and the moves of Reidemeister, exactly when their tangles are isotopic.

## Main definitions

* `CautisKamnitzer.TangleDiagram.Draws`: a diagram is a diagram of a given tangle.

## Main results

* `CautisKamnitzer.TangleDiagram.exists_draws`, `CautisKamnitzer.exists_draws_of_tangle`: existence.
* `CautisKamnitzer.TangleDiagram.isotopic_iff_freeEndIsotopic`: the theorem of Reidemeister.
* `CautisKamnitzer.TangleDiagram.isotopic_iff_fixedEndIsotopic`: the same for tangles with the same
  end points and isotopies that fix them.
-/

open Diagram.Layered TangleB TangleB.LayeredDiagram Published2.Links.LayeredIsotopy
open Autonomous.WordCat (Slab)

noncomputable section

namespace CautisKamnitzer

variable {u v w : List Bool} {D D' M M' : List StrandLayer}

/-! ### Directions -/

/-- A piece whose strands all run the other way. -/
def turnPiece : Piece Bool PEmpty.{1} → Piece Bool PEmpty.{1}
  | .inl e => e.elim
  | .inr (.inl x) => .cap (!x)
  | .inr (.inr (.inl x)) => .cup (!x)
  | .inr (.inr (.inr (x, y, o))) => .cross (!x) (!y) o

/-- A layer whose strands all run the other way. -/
def turn (l : StrandLayer) : StrandLayer :=
  (l.1.map not, turnPiece l.2.1, l.2.2.map not)

theorem dom_turnPiece (g : Piece Bool PEmpty.{1}) :
    (turnPiece g).dom not PEmpty.elim = (g.dom not PEmpty.elim).map not := by
  rcases g with e | x | x | ⟨x, y, o⟩
  exacts [e.elim, rfl, rfl, rfl]

theorem cod_turnPiece (g : Piece Bool PEmpty.{1}) :
    (turnPiece g).cod not PEmpty.elim = (g.cod not PEmpty.elim).map not := by
  rcases g with e | x | x | ⟨x, y, o⟩
  exacts [e.elim, rfl, rfl, rfl]

theorem turn_turn (l : StrandLayer) : turn (turn l) = l := by
  obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact e.elim
  all_goals simp [turn, turnPiece, Piece.cap, Piece.cup, Piece.cross, Function.comp_def]

theorem map_turn_map_turn (D : List StrandLayer) : (D.map turn).map turn = D := by
  simp [Function.comp_def, turn_turn]

theorem map_not_map_not (l : List Bool) : (l.map not).map not = l := by
  simp [Function.comp_def]

/-- A diagram in which all strands run the other way. -/
theorem isDiagram_map_turn (h : IsDiagram u D w) :
    IsDiagram (u.map not) (D.map turn) (w.map not) := by
  induction D generalizing u with
  | nil => exact congrArg (List.map not) h
  | cons l D ih =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, ?_⟩
    · simp [Layer.dom, turn, dom_turnPiece]
    · have := ih h
      simpa [Layer.cod, turn, cod_turnPiece] using this

/-- The moves of isotopy do not depend on the directions. -/
theorem IsotopyRelation.map_turn (h : IsotopyRelation M M') :
    IsotopyRelation (M.map turn) (M'.map turn) := by
  rcases h with (⟨g, k, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨_, f, _⟩) |
    ⟨⟨x, o, rfl | rfl⟩, rfl⟩
  · exact .inl (.inl ⟨turnPiece g, turnPiece k, m.map not, by simp [turn, dom_turnPiece,
      cod_turnPiece], by simp [turn, dom_turnPiece, cod_turnPiece]⟩)
  · exact .inl (.inr (.inl ⟨!x, rfl, rfl⟩))
  · exact .inl (.inr (.inr (.inl ⟨!x, rfl, rfl⟩)))
  · exact .inl (.inr (.inr (.inr (.inl ⟨!z, !x, o, rfl, rfl⟩))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨!z, !x, o, rfl, rfl⟩)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨!x, !y, o, rfl, rfl⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨!x, !y, !z, o, rfl, rfl⟩)))))))
  · exact f.elim
  · exact .inr ⟨⟨!x, o, .inl rfl⟩, rfl⟩
  · exact .inr ⟨⟨!x, o, .inr rfl⟩, rfl⟩

/-- Isotopic diagrams stay isotopic when all strands run the other way. -/
theorem Joined.map_turn (h : Joined u w D D') :
    Joined (u.map not) (w.map not) (D.map turn) (D'.map turn) := by
  obtain ⟨hD, hD', h⟩ := h
  refine ⟨isDiagram_map_turn hD, isDiagram_map_turn hD', ?_⟩
  suffices ∀ D D' : {D : List StrandLayer // IsDiagram u D w}, Relation.EqvGen _ D D' →
      Relation.EqvGen (fun E E' : {D : List StrandLayer // IsDiagram (u.map not) D (w.map not)} =>
        Replaces IsotopyRelation E.1 E'.1) ⟨_, isDiagram_map_turn D.2⟩ ⟨_, isDiagram_map_turn D'.2⟩
    from this _ _ h
  intro D D' h
  induction h with
  | rel D D' h =>
    obtain ⟨B, C, M, M', p, q, hR, e, e'⟩ := h
    refine .rel _ _ ⟨B.map turn, C.map turn, _, _, p.map not, q.map not, hR.map_turn, ?_, ?_⟩
    · simp [e, turn, Layer.whisker, Function.comp_def]
    · simp [e', turn, Layer.whisker, Function.comp_def]
  | refl D => exact .refl _
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-! ### The tangles of a diagram -/

variable {a c : ℕ}

theorem exists_pos_forall_lt : ∀ zs : List ℝ, (∀ z ∈ zs, 0 < z) → ∃ lo > 0, ∀ z ∈ zs, lo < z
  | [], _ => ⟨1, one_pos, by simp⟩
  | z :: zs, h => by
    obtain ⟨lo, hlo, h'⟩ := exists_pos_forall_lt zs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hz := h z List.mem_cons_self
    refine ⟨min lo (z / 2), lt_min hlo (half_pos hz), fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [(min_le_right _ _).trans_lt (half_lt_self hz), (min_le_left _ _).trans_lt (h' y hy)]

/-- A tangle whose diagram reads as a word has nothing to read near its two faces. -/
theorem exists_collars {S : TangleB a c} {W : List (Slab RibbonCat.sig)} (hW : S.IsMorseWord W) :
    ∃ lo hi : ℝ, 0 < lo ∧ hi < S.height ∧ S.IsWordIn 0 S.width 0 lo [] [] ∧
      S.IsWordIn 0 S.width hi S.height [] [] := by
  obtain ⟨zs, ws, -, hmem, -, -, hreg⟩ := hW
  obtain ⟨lo, hlo, hlt⟩ := exists_pos_forall_lt (S.height :: zs)
    (List.forall_mem_cons.2 ⟨S.height_pos, fun z hz => (hmem z hz).1⟩)
  obtain ⟨l, hl, hgt⟩ := exists_pos_forall_lt ((0 :: zs).map fun z => S.height - z)
    (List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨by simpa using S.height_pos,
      fun z hz => sub_pos.2 (hmem z hz).2⟩))
  rw [List.forall_mem_cons] at hlt
  simp only [List.map_cons, List.forall_mem_cons, List.forall_mem_map, sub_zero] at hgt
  refine ⟨lo, S.height - l, hlo, by linarith, ?_, ?_⟩
  · exact ⟨[], [], .nil, by simp, .nil, rfl, fun z hz _ => hreg z ⟨hz.1, hz.2.trans hlt.1.le⟩
      fun h => (hlt.2 z h).not_ge hz.2⟩
  · exact ⟨[], [], .nil, by simp, .nil, rfl, fun z hz _ => hreg z ⟨by linarith [hz.1, hgt.1], hz.2⟩
      fun h => by linarith [hgt.2 z h, hz.1]⟩

/-- A blackboard framing of a tangle whose diagram reads as a word. -/
theorem exists_isBlackboard_of_isMorseWord {S : TangleB a c} {W : List (Slab RibbonCat.sig)}
    (hW : S.IsMorseWord W) : ∃ T : FramedTangleB a c, T.toTangleB = S ∧ T.IsBlackboard := by
  have key : ∀ {v : ℝ × ℝ × ℝ}, proj v ≠ 0 → v.1 ≠ 0 ∨ v.2.2 ≠ 0 := fun {v} hv => by
    by_contra hc
    push Not at hc
    exact hv (Prod.ext hc.1 hc.2)
  have h := hW.hasGenericProjection.1
  exact ⟨.blackboard S (fun i t ht => key (h _ (Or.inl ⟨i, t, ht, rfl⟩)))
    (fun j t => key (h _ (Or.inr ⟨j, t, rfl⟩))), rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A tangle whose diagram reads as a word is, up to isotopy, the underlying tangle of a framed
tangle in the class of this word. -/
theorem exists_isClassOf_wordClass {S : TangleB a c} {W : List (Slab RibbonCat.sig)}
    (hW : S.IsMorseWord W) (hp : Autonomous.WordCat.IsPath u W w) (hb : S.botWord = u) :
    ∃ T : FramedTangleB a c, (FramedHom.stacking.wordClass W hp).IsClassOf T ∧
      S.FreeEndIsotopic T.toTangleB := by
  obtain ⟨T, rfl, hT⟩ := exists_isBlackboard_of_isMorseWord hW
  obtain ⟨lo, hi, hlo, hhi, h₀, h₁⟩ := exists_collars hW
  obtain ⟨T', hb', hv, hiso, hkeep⟩ := FiniteTypeFoundations.exists_verticalEnds hT hlo hhi h₀ h₁
  have h := hiso 0 T T' ⟨rfl, by simp, by simp⟩ ⟨rfl, by simp, by simp⟩
  exact ⟨T', FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T' hb' hv
    (hkeep [] W (by simp) hW) hp (h.botWord_eq.symm.trans hb), h.toTangleB⟩

/-- The crossing, cap or cup that a layer of an oriented tangle diagram shows.  In the words of
tangles in space `true` stands for a strand that runs down. -/
def slab (l : TangleLayer) : Slab RibbonCat.sig :=
  layerSlab (turn l)

/-- `D` is a **diagram of the oriented tangle** `S` in space: an isotopy takes `S` to a tangle
whose projection shows, from the bottom up, the caps, the cups and the crossings of `D`. -/
def TangleDiagram.Draws (D : TangleDiagram u v) (S : TangleB a c) : Prop :=
  ∃ S' : TangleB a c, S.FreeEndIsotopic S' ∧ S'.botWord = u.map not ∧
    S'.IsMorseWord (D.1.map slab)

theorem isPath_map_slab (D : TangleDiagram u v) :
    Autonomous.WordCat.IsPath (u.map not) (D.1.map slab) (v.map not) := by
  have h := isPath_map_layerSlab (isDiagram_map_turn D.2)
  rwa [List.map_map] at h

/-- The class of framed tangles of a diagram. -/
def TangleDiagram.framed (D : TangleDiagram u v) : FramedHom (u.map not) (v.map not) :=
  drawn (D.1.map turn) (isDiagram_map_turn D.2)

theorem TangleDiagram.framed_eq (D : TangleDiagram u v) :
    D.framed = FramedHom.stacking.wordClass (D.1.map slab) (isPath_map_slab D) := by
  rw [← FramedHom.stacking.real_ofWord]
  exact congrArg FT.classFunctor.map (RibbonCat.ofWord_congr (List.map_map ..) _ _)

theorem TangleDiagram.Draws.exists_isClassOf {D : TangleDiagram u v} {S : TangleB a c}
    (h : D.Draws S) :
    ∃ T : FramedTangleB a c, D.framed.IsClassOf T ∧ S.FreeEndIsotopic T.toTangleB := by
  obtain ⟨S', hS, hb, hW⟩ := h
  obtain ⟨T, hT, h⟩ := exists_isClassOf_wordClass hW (isPath_map_slab D) hb
  exact ⟨T, D.framed_eq ▸ hT, hS.trans h⟩

theorem TangleDiagram.isotopic_iff_joined (D D' : TangleDiagram u v) :
    D.Isotopic D' ↔ Joined (u.map not) (v.map not) (D.1.map turn) (D'.1.map turn) := by
  refine isotopic_iff_generated.trans ⟨Joined.map_turn, fun h => ?_⟩
  have h := h.map_turn
  rwa [map_turn_map_turn, map_turn_map_turn, map_not_map_not, map_not_map_not] at h

/-- **The theorem of Reidemeister for oriented tangles.**  Two diagrams of oriented tangles are
isotopic exactly when the tangles are isotopic. -/
theorem TangleDiagram.isotopic_iff_freeEndIsotopic {D D' : TangleDiagram u v} {S S' : TangleB a c}
    (h : D.Draws S) (h' : D'.Draws S') : D.Isotopic D' ↔ S.FreeEndIsotopic S' := by
  obtain ⟨T, hT, i⟩ := h.exists_isClassOf
  obtain ⟨T', hT', i'⟩ := h'.exists_isClassOf
  rw [isotopic_iff_joined]
  refine ⟨fun hD => ?_, fun hS => joined_of_freeEndIsotopic hT hT' ((i.symm.trans hS).trans i')⟩
  obtain ⟨_, _, U, U', hU, hU', k⟩ := hD.sameTangle
  obtain ⟨rfl, rfl⟩ := hU.components hT
  exact (i.trans (hT.freeEndIsotopic hU).toTangleB).trans
    ((k.trans (hU'.freeEndIsotopic hT').toTangleB).trans i'.symm)

/-- Every diagram is a diagram of a tangle. -/
theorem TangleDiagram.exists_draws (D : TangleDiagram u v) :
    ∃ (a c : ℕ) (S : TangleB a c), D.Draws S := by
  obtain ⟨a, c, T, -, -, hT, hW⟩ := exists_isMorseWord_of_isPath _ (isPath_map_slab D)
  exact ⟨a, c, T.toTangleB, T.toTangleB, .refl _, hT.1, hW⟩

/-- Every tangle is isotopic with fixed ends to one with vertical ends whose diagram reads as a
word. -/
theorem exists_fixedEndIsotopic_isMorseWord (S : TangleB a c) :
    ∃ S' : TangleB a c, S.FixedEndIsotopic S' ∧ S'.HasVerticalEnds ∧ ∃ W, S'.IsMorseWord W := by
  obtain ⟨S₁, h₁, -, -, -, ht₁⟩ := S.exists_fixedEndIsotopic_transversal
  obtain ⟨S₂, h₂, hs, -, hv⟩ := TangleB.exists_fixedEndIsotopic_hasStraightEnds S₁ ht₁
  have hvert : S₂.HasVerticalEnds := by
    intro i
    obtain ⟨⟨ε, hε, h⟩, -⟩ := hs i
    have hd : ∀ (v : ℝ × ℝ × ℝ) (t₀ t : ℝ), |t - t₀| < ε → (∀ s, |s - t₀| < ε →
        S₂.arc i s = S₂.arc i t₀ + (s - t₀) • v) → deriv (S₂.arc i) t = v := by
      intro v t₀ t ht h
      have hN : ∀ᶠ s in nhds t, |s - t₀| < ε :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt_const
          ht
      have h' : HasDerivAt (fun s : ℝ => S₂.arc i t₀ + (s - t₀) • v) v t := by
        simpa using (((hasDerivAt_id t).sub_const t₀).smul_const v).const_add (S₂.arc i t₀)
      exact (h'.congr_of_eventuallyEq (hN.mono h)).deriv
    refine ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
    rcases ht with ht | ht
    · rw [hd (deriv (S₂.arc i) 0) 0 t (by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
        fun s hs => by simpa using (h s (by simpa using hs)).1]
      exact (hv i).1
    · rw [hd (deriv (S₂.arc i) 1) 1 t (by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1])
        fun s hs => by simpa using (h (s - 1) hs).2]
      exact (hv i).2
  obtain ⟨S₃, h₃, hM, hv₃⟩ := exists_fixedEndIsotopic_isMorseAt S₂ hvert
  exact ⟨S₃, (h₁.trans h₂).trans h₃, hv₃,
    TangleB.IsMorseAt.exists_isMorseWord (G := fun _ => S₃) (u := 0) hM hv₃⟩

/-- Every oriented tangle has a diagram. -/
theorem exists_draws_of_tangle (S : TangleB a c) (hb : S.botWord = u.map not)
    (ht : S.topWord = v.map not) : ∃ D : TangleDiagram u v, D.Draws S := by
  obtain ⟨S', h', -, W, hW⟩ := exists_fixedEndIsotopic_isMorseWord S
  have h : S.FreeEndIsotopic S' := h'.isotopic.freeEndIsotopic
  have hp := isDiagram_map_turn (isDiagram_map_slabLayer.2 hW.isPath_botWord_topWord)
  rw [← h.botWord_eq, ← h.topWord_eq, hb, ht, map_not_map_not, map_not_map_not] at hp
  refine ⟨⟨_, hp⟩, S', h, h.botWord_eq.symm.trans hb, ?_⟩
  have e : ((W.map slabLayer).map turn).map slab = W := by
    refine Eq.trans ?_ (map_layerSlab_map_slabLayer W)
    simp [slab, Function.comp_def, turn_turn]
  rwa [e]

/-- Tangles in one box with the same end points are isotopic exactly when they are isotopic with
fixed end points. -/
theorem freeEndIsotopic_iff_fixedEndIsotopic {S S' : TangleB a c} (hw : S.width = S'.width)
    (hh : S.height = S'.height) (he : Set.range S.endPoint = Set.range S'.endPoint) :
    S.FreeEndIsotopic S' ↔ S.FixedEndIsotopic S' := by
  refine ⟨fun h => ?_, fun h => h.isotopic.freeEndIsotopic⟩
  obtain ⟨R, hR, hv, W, hW⟩ := exists_fixedEndIsotopic_isMorseWord S
  obtain ⟨R', hR', hv', -⟩ := exists_fixedEndIsotopic_isMorseWord S'
  obtain ⟨T, rfl, -⟩ := exists_isBlackboard_of_isMorseWord hW
  obtain ⟨T', rfl, hT⟩ := MixedLemmas.exists_freeEndIsotopic_of_toTangleB
    ((hR.isotopic.freeEndIsotopic.symm.trans h).trans hR'.isotopic.freeEndIsotopic) hv hv'
  exact (hR.trans (hT.fixedEndIsotopic_of_endPoints_eq
    (hR.width_eq.symm.trans (hw.trans hR'.width_eq))
    (hR.height_eq.symm.trans (hh.trans hR'.height_eq))
    (hR.range_endPoint_eq.symm.trans (he.trans hR'.range_endPoint_eq))).toTangleB).trans hR'.symm

/-- **The theorem of Reidemeister for the tangles of the source.**  For tangles with the same end
points, such as the standard ones, isotopy of their diagrams is isotopy that fixes the end
points. -/
theorem TangleDiagram.isotopic_iff_fixedEndIsotopic {D D' : TangleDiagram u v} {S S' : TangleB a c}
    (h : D.Draws S) (h' : D'.Draws S') (hw : S.width = S'.width) (hh : S.height = S'.height)
    (he : Set.range S.endPoint = Set.range S'.endPoint) :
    D.Isotopic D' ↔ S.FixedEndIsotopic S' :=
  (isotopic_iff_freeEndIsotopic h h').trans (freeEndIsotopic_iff_fixedEndIsotopic hw hh he)

end CautisKamnitzer

end
