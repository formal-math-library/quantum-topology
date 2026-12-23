/-
A stage of one crossing reads as the crossing among strands.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageParts
import Canon.Lemmas.FoamCategories.Comparison.StrandWebs

/-!
# A stage of one crossing among strands

The segments of the pieces of a stage go to the glued web.  When the stage is one crossing they
are all of its segments, so the glued web at a state reads as the resolution of that state among
the strands of the tokens that stay, the same strands and corners at every state.

* `FoamCat.IsGluing.bijective_glueSegment`: without inner marks they are all segments, once.
* `FoamCat.bijective_layerStrand`, `FoamCat.vertex_layer`: a stage of one layer is its middle
  and an arc for every token that stays.
* `FoamCat.stageStrandReading`: **one crossing among strands**.
-/

noncomputable section

namespace FoamCat

open Diagram.Layered

/-- **Without inner marks the segments of the pieces are the segments of the glued web.** -/
theorem IsGluing.bijective_glueSegment {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ}
    {B : Fin m → Type} {col : ∀ i, B i → ℕ} {W : ∀ i, MarkedWeb (B i) (col i)}
    {φ : ∀ i, B i → E ⊕ I} [IsEmpty I] (h : IsGluing colE colI W φ) :
    Function.Bijective fun x : Σ i, B i ⊕ (W i).Inner => glueSegment W φ x.1 x.2 := by
  have hmem : ∀ x : Σ i, B i, x ∈ leavingEnds W ↔ x ∉ enteringEnds W :=
    fun x => (W x.1).boundary_mem x.2
  have hinj : Function.Injective fun x : Σ i, B i => φ x.1 x.2 := fun x y e => by
    rcases he : φ x.1 x.2 with a | a
    · have he' : φ y.1 y.2 = Sum.inl a := (show φ x.1 x.2 = φ y.1 y.2 from e).symm.trans he
      by_cases hx : x ∈ leavingEnds W <;> by_cases hy : y ∈ leavingEnds W
      · exact h.leave hx hy e
      · exact absurd ⟨y, by_contra fun hy' => hy ((hmem y).2 hy'), he'⟩
          ((h.ends a).1 ⟨x, hx, he⟩)
      · exact absurd ⟨x, by_contra fun hx' => hx ((hmem x).2 hx'), he⟩
          ((h.ends a).1 ⟨y, hy, he'⟩)
      · exact h.enter (by_contra fun hx' => hx ((hmem x).2 hx'))
          (by_contra fun hy' => hy ((hmem y).2 hy')) e
    · exact isEmptyElim a
  refine ⟨?_, ?_⟩
  · have := glueSegment_injOn (W := W) (φ := φ) (T := Set.univ) hinj.injOn
      fun _ _ _ => Set.mem_univ _
    exact Set.injOn_univ.1 this
  · rintro (a | a | ⟨i, s⟩)
    · obtain ⟨⟨i, b⟩, e⟩ : ∃ x : Σ i, B i, φ x.1 x.2 = Sum.inl a := by
        by_cases hl : ∃ x ∈ leavingEnds W, φ x.1 x.2 = Sum.inl a
        · obtain ⟨x, -, e⟩ := hl
          exact ⟨x, e⟩
        · obtain ⟨x, -, e⟩ := not_not.1 fun hn => hl ((h.ends a).2 hn)
          exact ⟨x, e⟩
      exact ⟨⟨i, Sum.inl b⟩, by simp [glueSegment, show φ i b = _ from e]⟩
    · exact isEmptyElim a
    · exact ⟨⟨i, Sum.inr s⟩, rfl⟩

/-- The colours of the strands: the labels of the tokens that stay. -/
def strandColour {n : ℕ} (p q : List (Option (Strand n))) : Fin p.length ⊕ Fin q.length → ℕ :=
  Sum.elim (fun i => tokenLabel p[i]) fun i => tokenLabel q[i]

variable {n : ℕ} {u v : List (Option (Strand n))}

section Pieces

variable {ls : List (TokenLayer n)} (h : IsTokenPath u ls v) (hL : 0 < ls.length)
  (τ : StageStates ls)
  (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- It keeps colours. -/
theorem colour_pieceSegment (x : StagePieceIndex ls)
    (s : Fin (TokenLayer.pieceEnds _ x.2) ⊕ (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner) :
    (isGluing_stagePieces h hL τ hτ).web.colour (pieceSegment h hL τ hτ x s) =
      (TokenLayer.pieceWeb _ (τ x.1) x.2).colour s := by
  obtain ⟨j, rfl⟩ := (stagePieceEquiv ls).surjective x
  rw [pieceSegment_stagePieceEquiv]
  exact (isGluing_stagePieces h hL τ hτ).colour_glueSegment j s

/-- With no mark between two layers every segment is that of a piece, once. -/
theorem bijective_pieceSegment [IsEmpty (InnerMark u ls)] :
    Function.Bijective fun z : Σ j : StagePieceIndex ls,
        Fin (TokenLayer.pieceEnds _ j.2) ⊕ (TokenLayer.pieceWeb _ (τ j.1) j.2).Inner =>
      pieceSegment h hL τ hτ z.1 z.2 := by
  have hb := (isGluing_stagePieces h hL τ hτ).bijective_glueSegment
  refine ⟨?_, fun s => ?_⟩
  · rintro ⟨j, s⟩ ⟨j', s'⟩ e
    obtain ⟨i, rfl⟩ := (stagePieceEquiv _).surjective j
    obtain ⟨i', rfl⟩ := (stagePieceEquiv _).surjective j'
    simp only [pieceSegment_stagePieceEquiv] at e
    cases hb.1 (a₁ := ⟨i, s⟩) (a₂ := ⟨i', s'⟩) e
    rfl
  · obtain ⟨⟨i, z⟩, e⟩ := hb.2 s
    exact ⟨⟨stagePieceEquiv _ i, z⟩, (congrFun (pieceSegment_stagePieceEquiv h _ τ hτ i) z).trans e⟩

/-- The end of a place of a layer in a stage with no mark between two layers. -/
def borderEnd [IsEmpty (InnerMark u ls)] (i : Fin ls.length)
    (e : TokenLayer.End ls[(i : ℕ)]) : StageEnd u v :=
  Sum.elim id isEmptyElim (markEquiv h hL (layerMark h i e))

/-- Its segment is that of the mark. -/
theorem inl_borderEnd [IsEmpty (InnerMark u ls)] (i : Fin ls.length)
    (e : TokenLayer.End ls[(i : ℕ)]) :
    Sum.inl (borderEnd h hL i e) = markSegment h hL τ hτ (layerMark h i e) := by
  rcases he : markEquiv h hL (layerMark h i e) with a | a
  · rw [borderEnd, markSegment, he]
    rfl
  · exact isEmptyElim a

end Pieces

/-- **A web of a resolution and arcs reads as the resolution among strands**: its segments are
those of the resolution and the two ends of every arc, and its vertices are theirs. -/
def StrandReading.ofArcs {B : Type} {col : B → ℕ} {G : MarkedWeb B col} {a b : ℕ}
    {t : CrossingState a b} {S : Type} {cS : S → ℕ} {corner : Fin 4 → B} {top bottom : S → B}
    (core : Fin 4 ⊕ (crossingWeb a b t).Inner → B ⊕ G.Inner)
    (hcol : ∀ s, G.colour (core s) = (crossingWeb a b t).colour s)
    (hcore : ∀ c, core (Sum.inl c) = Sum.inl (corner c))
    (htop : ∀ i, col (top i) = cS i) (hbottom : ∀ i, col (bottom i) = cS i)
    (hbij : Function.Bijective
      (Sum.elim core (Sum.elim (fun i => Sum.inl (top i)) fun i => Sum.inl (bottom i))))
    (hvertex : ∀ w, (∃ v₀, G.outs w = ((crossingWeb a b t).outs v₀).map core ∧
        G.ins w = ((crossingWeb a b t).ins v₀).map core) ∨
      ∃ i, G.outs w = [Sum.inl (top i)] ∧ G.ins w = [Sum.inl (bottom i)])
    (hvertex_core : ∀ v₀, ∃ w, G.outs w = ((crossingWeb a b t).outs v₀).map core ∧
      G.ins w = ((crossingWeb a b t).ins v₀).map core)
    (hvertex_arc : ∀ i, ∃ w, G.outs w = [Sum.inl (top i)] ∧ G.ins w = [Sum.inl (bottom i)]) :
    StrandReading G t cS corner bottom :=
  let ε := Equiv.ofBijective _ hbij
  let part := fun s => Sum.map id (Sum.elim id id) (ε.symm s)
  have hpart : ∀ z, part (ε z) = Sum.map id (Sum.elim id id) z := fun z =>
    congrArg _ (ε.symm_apply_apply z)
  { core := core
    colour_core := hcol
    core_inl := hcore
    colour_rep := hbottom
    part := part
    part_core := fun s => hpart (Sum.inl s)
    part_rep := fun i => hpart (Sum.inr (Sum.inr i))
    colour_part := fun s => by
      obtain ⟨z, rfl⟩ := ε.surjective s
      rw [hpart]
      rcases z with z | i | i
      · exact (hcol z).symm
      · exact (htop i).symm
      · exact (hbottom i).symm
    joined := fun s hs => by
      obtain ⟨z, rfl⟩ := ε.surjective s
      rw [hpart]
      rcases z with z | i | i
      · exact .refl _
      · obtain ⟨w, ho, hi⟩ := hvertex_arc i
        have hb : col (bottom i) ≠ 0 := fun h0 => hs ((htop i).trans ((hbottom i).symm.trans h0))
        refine .rel _ _ ⟨w, ?_, ?_⟩
        · rw [ho]
          exact MarkedWeb.live_singleton hs
        · rw [hi]
          exact MarkedWeb.live_singleton hb
      · exact .refl _
    vertex := fun w => by
      rcases hvertex w with h | ⟨i, ho, hi⟩
      · exact Or.inl h
      · refine Or.inr ?_
        rw [ho, hi]
        by_cases h0 : cS i = 0
        · have hb : G.colour (Sum.inl (bottom i)) = 0 := (hbottom i).trans h0
          have ht : G.colour (Sum.inl (top i)) = 0 := (htop i).trans h0
          rw [MarkedWeb.live_singleton_zero ht, MarkedWeb.live_singleton_zero hb]
        · have hb : G.colour (Sum.inl (bottom i)) ≠ 0 := fun e => h0 ((hbottom i).symm.trans e)
          have ht : G.colour (Sum.inl (top i)) ≠ 0 := fun e => h0 ((htop i).symm.trans e)
          rw [MarkedWeb.live_singleton ht, MarkedWeb.live_singleton hb]
          exact (List.Perm.of_eq (congrArg (fun r => [r])
            ((hpart (Sum.inr (Sum.inl i))).trans (hpart (Sum.inr (Sum.inr i))).symm)))
    vertex_core := hvertex_core }

/-- With one layer no mark lies between two layers. -/
instance (u : List (Option (Strand n))) (l : TokenLayer n) : IsEmpty (InnerMark u [l]) :=
  ⟨fun s => s.1.elim0⟩

section OneLayer

variable {l : TokenLayer n} (h : IsTokenPath u [l] v)

/-- The end of a place of the only layer. -/
def layerEnd (e : TokenLayer.End l) : StageEnd u v :=
  borderEnd h Nat.one_pos (⟨0, Nat.one_pos⟩ : Fin 1) e

/-- The two places of a token that stays, the top first. -/
def arcEnd (l : TokenLayer n) : Fin l.1.length ⊕ Fin l.2.2.length → Fin 2 → TokenLayer.End l
  | .inl i => TokenLayer.pieceEnd l (.inl i)
  | .inr i => TokenLayer.pieceEnd l (.inr (.inl i))

variable (τ : StageStates [l]) (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- The segments of a piece of the only layer. -/
def soleSegment (j : TokenLayer.Index l)
    (s : Fin (TokenLayer.pieceEnds l j) ⊕
      (TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) j).Inner) :
    StageEnd u v ⊕ (stageWeb h Nat.one_pos τ hτ).Inner :=
  pieceSegment h Nat.one_pos τ hτ ⟨(⟨0, Nat.one_pos⟩ : Fin 1), j⟩ s

/-- At the border of a piece it is at the end of the place. -/
theorem soleSegment_inl (j : TokenLayer.Index l) (c : Fin (TokenLayer.pieceEnds l j)) :
    soleSegment h τ hτ j (Sum.inl c) = Sum.inl (layerEnd h (TokenLayer.pieceEnd l j c)) :=
  (inl_borderEnd h Nat.one_pos τ hτ (⟨0, Nat.one_pos⟩ : Fin 1) _).symm

/-- It keeps colours. -/
theorem colour_soleSegment (j : TokenLayer.Index l)
    (s : Fin (TokenLayer.pieceEnds l j) ⊕
      (TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) j).Inner) :
    (stageWeb h Nat.one_pos τ hτ).colour (soleSegment h τ hτ j s) =
      (TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) j).colour s :=
  colour_pieceSegment h Nat.one_pos τ hτ ⟨(⟨0, Nat.one_pos⟩ : Fin 1), j⟩ s

include τ hτ in
/-- The ends of a token that stays have its label. -/
theorem colour_arcEnd (i : Fin l.1.length ⊕ Fin l.2.2.length) (c : Fin 2) :
    endColour (u.map tokenLabel) (v.map tokenLabel) (layerEnd h (arcEnd l i c)) =
      strandColour l.1 l.2.2 i := by
  rcases i with i | i
  · exact (congrArg (stageWeb h Nat.one_pos τ hτ).colour
      (soleSegment_inl h τ hτ (.inl i) c)).symm.trans
        (colour_soleSegment h τ hτ (.inl i) (Sum.inl c))
  · exact (congrArg (stageWeb h Nat.one_pos τ hτ).colour
      (soleSegment_inl h τ hτ (.inr (.inl i)) c)).symm.trans
        (colour_soleSegment h τ hτ (.inr (.inl i)) (Sum.inl c))

/-- The segments of the middle and the ends of the tokens that stay are all segments, once. -/
theorem bijective_layerStrand :
    Function.Bijective (Sum.elim (soleSegment h τ hτ (.inr (.inr ())))
      (Sum.elim (fun i => Sum.inl (layerEnd h (arcEnd l i 0)))
        fun i => Sum.inl (layerEnd h (arcEnd l i 1)))) := by
  let ι : (Fin (TokenLayer.pieceEnds l (.inr (.inr ()))) ⊕
      (TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) (.inr (.inr ()))).Inner) ⊕
        (Fin l.1.length ⊕ Fin l.2.2.length) ⊕ (Fin l.1.length ⊕ Fin l.2.2.length) →
      Σ j : StagePieceIndex [l],
        Fin (TokenLayer.pieceEnds _ j.2) ⊕ (TokenLayer.pieceWeb _ (τ j.1) j.2).Inner
    | .inl s => ⟨⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inr (.inr ())⟩, s⟩
    | .inr (.inl (.inl i)) => ⟨⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inl i⟩, .inl (0 : Fin 2)⟩
    | .inr (.inl (.inr i)) => ⟨⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inr (.inl i)⟩, .inl (0 : Fin 2)⟩
    | .inr (.inr (.inl i)) => ⟨⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inl i⟩, .inl (1 : Fin 2)⟩
    | .inr (.inr (.inr i)) => ⟨⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inr (.inl i)⟩, .inl (1 : Fin 2)⟩
  have hι : Function.Bijective ι := by
    refine ⟨?_, ?_⟩
    · rintro (s | (i | i) | (i | i)) (s' | (i' | i') | (i' | i')) e <;>
        simp only [ι] at e <;> cases e <;> rfl
    · rintro ⟨⟨⟨k, hk⟩, j⟩, z⟩
      obtain rfl : k = 0 := by simpa using hk
      rcases j with i | i | ⟨⟩
      · rcases z with c | e
        · obtain rfl | rfl : c = (0 : Fin 2) ∨ c = (1 : Fin 2) :=
            (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) c
          · exact ⟨.inr (.inl (.inl i)), rfl⟩
          · exact ⟨.inr (.inr (.inl i)), rfl⟩
        · exact (e : Empty).elim
      · rcases z with c | e
        · obtain rfl | rfl : c = (0 : Fin 2) ∨ c = (1 : Fin 2) :=
            (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) c
          · exact ⟨.inr (.inl (.inr i)), rfl⟩
          · exact ⟨.inr (.inr (.inr i)), rfl⟩
        · exact (e : Empty).elim
      · exact ⟨.inl z, rfl⟩
  convert (bijective_pieceSegment h Nat.one_pos τ hτ).comp hι using 1
  funext z
  rcases z with s | (i | i) | (i | i)
  · simp only [ι, Function.comp_apply, Sum.elim_inl, soleSegment]
  · simp only [ι, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    exact (soleSegment_inl h τ hτ (.inl i) (0 : Fin 2)).symm
  · simp only [ι, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    exact (soleSegment_inl h τ hτ (.inr (.inl i)) (0 : Fin 2)).symm
  · simp only [ι, Function.comp_apply, Sum.elim_inr]
    exact (soleSegment_inl h τ hτ (.inl i) (1 : Fin 2)).symm
  · simp only [ι, Function.comp_apply, Sum.elim_inr]
    exact (soleSegment_inl h τ hτ (.inr (.inl i)) (1 : Fin 2)).symm

/-- A vertex is one of the middle or that of a token that stays. -/
theorem vertex_layer (w : Fin (stageWeb h Nat.one_pos τ hτ).numVertices) :
    (∃ v₀, (stageWeb h Nat.one_pos τ hτ).outs w =
        ((TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) (.inr (.inr ()))).outs v₀).map
          (soleSegment h τ hτ (.inr (.inr ()))) ∧
      (stageWeb h Nat.one_pos τ hτ).ins w =
        ((TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) (.inr (.inr ()))).ins v₀).map
          (soleSegment h τ hτ (.inr (.inr ())))) ∨
      ∃ i, (stageWeb h Nat.one_pos τ hτ).outs w = [Sum.inl (layerEnd h (arcEnd l i 0))] ∧
        (stageWeb h Nat.one_pos τ hτ).ins w = [Sum.inl (layerEnd h (arcEnd l i 1))] := by
  obtain ⟨⟨⟨k, hk⟩, j⟩, v₀, rfl⟩ := exists_pieceVertex h Nat.one_pos τ hτ w
  obtain rfl : k = 0 := by simpa using hk
  obtain ⟨ho, hi⟩ := outs_pieceVertex h Nat.one_pos τ hτ ⟨⟨0, hk⟩, j⟩ v₀
  rcases j with j | j | ⟨⟩
  · exact Or.inr ⟨.inl j,
      ho.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inl j) (0 : Fin 2))),
      hi.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inl j) (1 : Fin 2)))⟩
  · exact Or.inr ⟨.inr j,
      ho.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inr (.inl j)) (0 : Fin 2))),
      hi.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inr (.inl j)) (1 : Fin 2)))⟩
  · exact Or.inl ⟨v₀, ho, hi⟩

/-- Every token that stays has its vertex. -/
theorem exists_arcVertex (i : Fin l.1.length ⊕ Fin l.2.2.length) :
    ∃ w, (stageWeb h Nat.one_pos τ hτ).outs w = [Sum.inl (layerEnd h (arcEnd l i 0))] ∧
      (stageWeb h Nat.one_pos τ hτ).ins w = [Sum.inl (layerEnd h (arcEnd l i 1))] := by
  rcases i with i | i
  · obtain ⟨ho, hi⟩ := outs_pieceVertex h Nat.one_pos τ hτ
      ⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inl i⟩ (0 : Fin 1)
    exact ⟨_, ho.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inl i) (0 : Fin 2))),
      hi.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inl i) (1 : Fin 2)))⟩
  · obtain ⟨ho, hi⟩ := outs_pieceVertex h Nat.one_pos τ hτ
      ⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inr (.inl i)⟩ (0 : Fin 1)
    exact ⟨_,
      ho.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inr (.inl i)) (0 : Fin 2))),
      hi.trans (congrArg (fun r => [r]) (soleSegment_inl h τ hτ (.inr (.inl i)) (1 : Fin 2)))⟩

/-- Every vertex of the middle is a vertex. -/
theorem exists_middleVertex
    (v₀ : Fin (TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) (.inr (.inr ()))).numVertices) :
    ∃ w, (stageWeb h Nat.one_pos τ hτ).outs w =
        ((TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) (.inr (.inr ()))).outs v₀).map
          (soleSegment h τ hτ (.inr (.inr ()))) ∧
      (stageWeb h Nat.one_pos τ hτ).ins w =
        ((TokenLayer.pieceWeb l (τ ⟨0, Nat.one_pos⟩) (.inr (.inr ()))).ins v₀).map
          (soleSegment h τ hτ (.inr (.inr ()))) :=
  ⟨_, outs_pieceVertex h Nat.one_pos τ hτ ⟨(⟨0, Nat.one_pos⟩ : Fin 1), .inr (.inr ())⟩ v₀⟩

end OneLayer

section Crossing

variable {p q : List (Option (Strand n))} {x y : Strand n} {over : Bool}
  (h : IsTokenPath u [((p, Piece.cross x y over, q) : TokenLayer n)] v)

/-- The corners among the ends. -/
def stageCorner (c : Fin 4) : StageEnd u v :=
  layerEnd h (TokenLayer.coreEnd (p, Piece.cross x y over, q) c)

variable (τ : StageStates [((p, Piece.cross x y over, q) : TokenLayer n)])
  (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- **A stage of one crossing reads as the resolution of its state among strands.** -/
def stageStrandReading :
    StrandReading (stageWeb h Nat.one_pos τ hτ) (τ ⟨0, Nat.one_pos⟩) (strandColour p q)
      (stageCorner h) (fun i => layerEnd h (arcEnd (p, Piece.cross x y over, q) i 1)) :=
  StrandReading.ofArcs (top := fun i => layerEnd h (arcEnd (p, Piece.cross x y over, q) i 0))
    (soleSegment h τ hτ (.inr (.inr ())))
    (colour_soleSegment h τ hτ (.inr (.inr ())))
    (fun c => soleSegment_inl h τ hτ (.inr (.inr ())) c)
    (fun i => colour_arcEnd h τ hτ i 0) (fun i => colour_arcEnd h τ hτ i 1)
    (bijective_layerStrand h τ hτ) (vertex_layer h τ hτ)
    (exists_middleVertex h τ hτ) (exists_arcVertex h τ hτ)

/-- The segments of the resolution are those of the middle piece. -/
theorem core_stageStrandReading :
    (stageStrandReading h τ hτ).core = soleSegment h τ hτ (.inr (.inr ())) := by
  simp only [stageStrandReading, StrandReading.ofArcs]
  rfl

end Crossing

end FoamCat

end
