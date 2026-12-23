/-
The layers of a stage inside its glued web.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageSweep

/-!
# The layers inside the web of a stage

Every segment and vertex of a piece of a layer has its place in the glued web of the stage.  So
the glued web of one layer maps into that of the stage, and these images cover it.

* `FoamCat.pieceSegment`, `FoamCat.pieceVertex`: the segments and vertices of one piece.
* `FoamCat.oneLayer`: the glued web of one layer at a state.
* `FoamCat.layerSegment`: **the segments of one layer in the web of the stage.**
-/

noncomputable section

namespace FoamCat

variable {n : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  (h : IsTokenPath u ls v) (hL : 0 < ls.length) (τ : StageStates ls)
  (hτ : ∀ i, TokenLayer.Fitting _ (τ i))

/-- A segment inside a piece. -/
def pieceInner (x : StagePieceIndex ls) (s : (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner) :
    (stageWeb h hL τ hτ).Inner :=
  Sum.inr ((Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex ls =>
    (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner) (stagePieceEquiv ls)).symm ⟨x, s⟩)

/-- A segment of a piece in the web of a stage. -/
def pieceSegment (x : StagePieceIndex ls) :
    Fin (TokenLayer.pieceEnds _ x.2) ⊕ (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner →
      StageEnd u v ⊕ (stageWeb h hL τ hτ).Inner :=
  Sum.elim (fun b => markSegment h hL τ hτ (layerMark h x.1 (TokenLayer.pieceEnd _ x.2 b)))
    fun s => Sum.inr (pieceInner h hL τ hτ x s)

/-- A vertex of a piece in the web of a stage. -/
def pieceVertex (x : StagePieceIndex ls)
    (a : Fin (TokenLayer.pieceWeb _ (τ x.1) x.2).numVertices) :
    Fin (stageWeb h hL τ hτ).numVertices :=
  finSigmaFinEquiv ((Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex ls =>
    Fin (TokenLayer.pieceWeb _ (τ x.1) x.2).numVertices) (stagePieceEquiv ls)).symm ⟨x, a⟩)

/-- The segments of a numbered piece. -/
theorem pieceSegment_stagePieceEquiv (j : Fin (pieceCount ls)) :
    pieceSegment h hL τ hτ (stagePieceEquiv ls j) =
      glueSegment (stagePieces ls τ) (stageMarks h hL) j := by
  funext s
  rcases s with b | s
  · rfl
  · refine congrArg (Sum.inr ∘ Sum.inr) ?_
    exact (Equiv.symm_apply_eq _).2 rfl

include hτ in
/-- The segments at the vertices of a piece. -/
theorem outs_pieceVertex (x : StagePieceIndex ls)
    (a : Fin (TokenLayer.pieceWeb _ (τ x.1) x.2).numVertices) :
    (stageWeb h hL τ hτ).outs (pieceVertex h hL τ hτ x a) =
        ((TokenLayer.pieceWeb _ (τ x.1) x.2).outs a).map (pieceSegment h hL τ hτ x) ∧
      (stageWeb h hL τ hτ).ins (pieceVertex h hL τ hτ x a) =
        ((TokenLayer.pieceWeb _ (τ x.1) x.2).ins a).map (pieceSegment h hL τ hτ x) := by
  obtain ⟨j, rfl⟩ := (stagePieceEquiv ls).surjective x
  have e : pieceVertex h hL τ hτ (stagePieceEquiv ls j) a =
      (isGluing_stagePieces h hL τ hτ).vertex j a :=
    congrArg finSigmaFinEquiv ((Equiv.symm_apply_eq _).2 rfl)
  rw [e, pieceSegment_stagePieceEquiv]
  exact ⟨(isGluing_stagePieces h hL τ hτ).outs_vertex j a,
    (isGluing_stagePieces h hL τ hτ).ins_vertex j a⟩

/-- Every vertex is that of a piece. -/
theorem exists_pieceVertex (y : Fin (stageWeb h hL τ hτ).numVertices) :
    ∃ x a, pieceVertex h hL τ hτ x a = y := by
  let e := (Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex ls =>
    Fin (TokenLayer.pieceWeb _ (τ x.1) x.2).numVertices) (stagePieceEquiv ls))
  refine ⟨(e (finSigmaFinEquiv.symm y)).1, (e (finSigmaFinEquiv.symm y)).2, ?_⟩
  exact (congrArg finSigmaFinEquiv (e.symm_apply_apply _)).trans
    (finSigmaFinEquiv.apply_symm_apply y)

/-- A segment inside is a mark between layers or lies in a piece. -/
theorem exists_pieceInner (y : (stageWeb h hL τ hτ).Inner) :
    (∃ s : InnerMark u ls, y = Sum.inl s) ∨ ∃ x s, pieceInner h hL τ hτ x s = y := by
  rcases y with s | y
  · exact Or.inl ⟨s, rfl⟩
  · let e := (Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex ls =>
      (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner) (stagePieceEquiv ls))
    exact Or.inr ⟨(e y).1, (e y).2, congrArg Sum.inr (e.symm_apply_apply y)⟩

/-- Segments inside pieces are different. -/
theorem pieceInner_injective : Function.Injective
    fun x : Σ x : StagePieceIndex ls, (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner =>
      pieceInner h hL τ hτ x.1 x.2 :=
  fun _ _ e => (Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex ls =>
    (TokenLayer.pieceWeb _ (τ x.1) x.2).Inner) (stagePieceEquiv ls)).symm.injective (Sum.inr.inj e)

section OneLayer

variable (l : TokenLayer n) (t : TokenLayer.State l)

/-- One state as a tuple. -/
def singleState : StageStates [l]
  | ⟨0, _⟩ => t
  | ⟨i + 1, hi⟩ => absurd hi (by simp)

/-- It fits if the state does. -/
theorem fitting_singleState (ht : TokenLayer.Fitting l t) :
    ∀ i, TokenLayer.Fitting _ (singleState l t i)
  | ⟨0, _⟩ => ht
  | ⟨i + 1, hi⟩ => absurd hi (by simp)

variable {l t} (ht : TokenLayer.Fitting l t)

/-- The path of one layer. -/
theorem isTokenPath_singleton (l : TokenLayer n) :
    IsTokenPath (TokenLayer.dom l) [l] (TokenLayer.cod l) :=
  ⟨rfl, rfl⟩

/-- The glued web of one layer at a state. -/
abbrev oneLayer : MarkedWeb (StageEnd (TokenLayer.dom l) (TokenLayer.cod l))
    (endColour ((TokenLayer.dom l).map tokenLabel) ((TokenLayer.cod l).map tokenLabel)) :=
  stageWeb (isTokenPath_singleton l) Nat.one_pos (singleState l t) (fitting_singleState l t ht)

/-- The place of an end of one layer. -/
def layerEndPlace (l : TokenLayer n) : StageEnd (TokenLayer.dom l) (TokenLayer.cod l) →
    TokenLayer.End l :=
  Sum.map (Fin.cast (List.length_map tokenLabel)) (Fin.cast (List.length_map tokenLabel))

/-- The segments inside one layer, piece by piece. -/
def oneLayerPiece :
    (Σ x : StagePieceIndex [l], (TokenLayer.pieceWeb _ (singleState l t x.1) x.2).Inner) →
      Σ idx : TokenLayer.Index l, (TokenLayer.pieceWeb l t idx).Inner
  | ⟨⟨⟨0, _⟩, idx⟩, s⟩ => ⟨idx, s⟩
  | ⟨⟨⟨i + 1, hi⟩, _⟩, _⟩ => absurd hi (by simp)

include ht in
/-- A segment inside one layer lies in a piece. -/
theorem exists_oneLayerInner (y : (oneLayer ht).Inner) :
    ∃ x s, pieceInner (isTokenPath_singleton l) Nat.one_pos (singleState l t)
      (fitting_singleState l t ht) x s = y :=
  (exists_pieceInner _ _ _ _ y).resolve_left fun ⟨s, _⟩ => s.1.elim0

/-- A place of one layer is an end. -/
theorem markSegment_oneLayer (c : TokenLayer.End l) :
    ∃ b, layerEndPlace l b = c ∧ markSegment (isTokenPath_singleton l) Nat.one_pos (singleState l t)
      (fitting_singleState l t ht) (layerMark (isTokenPath_singleton l) ⟨0, Nat.one_pos⟩ c) =
        Sum.inl b := by
  rcases c with a | a
  · refine ⟨Sum.inl (Fin.cast (List.length_map tokenLabel).symm a), rfl, ?_⟩
    have e : markEquiv (isTokenPath_singleton l) Nat.one_pos
        (layerMark (isTokenPath_singleton l) ⟨0, Nat.one_pos⟩ (Sum.inl a)) =
          Sum.inl (Sum.inl (Fin.cast (List.length_map tokenLabel).symm a)) :=
      (Equiv.eq_symm_apply _).1 rfl
    exact congrArg (Sum.map id Sum.inl) e
  · refine ⟨Sum.inr (Fin.cast (List.length_map tokenLabel).symm a), rfl, ?_⟩
    have e : markEquiv (isTokenPath_singleton l) Nat.one_pos
        (layerMark (isTokenPath_singleton l) ⟨0, Nat.one_pos⟩ (Sum.inr a)) =
          Sum.inl (Sum.inr (Fin.cast (List.length_map tokenLabel).symm a)) :=
      (Equiv.eq_symm_apply _).1 rfl
    exact congrArg (Sum.map id Sum.inl) e

end OneLayer

/-- A segment inside a piece of one layer in the web of the stage. -/
def layerInner (i : Fin ls.length)
    (z : Σ x : StagePieceIndex [ls[(i : ℕ)]],
      (TokenLayer.pieceWeb _ (singleState _ (τ i) x.1) x.2).Inner) : (stageWeb h hL τ hτ).Inner :=
  pieceInner h hL τ hτ ⟨i, (oneLayerPiece z).1⟩ (oneLayerPiece z).2

/-- The segments of one layer in the web of the stage. -/
def layerSegment (i : Fin ls.length) :
    StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)]) ⊕
        (oneLayer (hτ i)).Inner →
      StageEnd u v ⊕ (stageWeb h hL τ hτ).Inner :=
  Sum.elim (fun b => markSegment h hL τ hτ (layerMark h i (layerEndPlace _ b)))
    fun y => Sum.inr (match y with
      | Sum.inl s => Fin.elim0 s.1
      | Sum.inr y => layerInner h hL τ hτ i
          (Equiv.sigmaCongrLeft (β := fun x : StagePieceIndex [ls[(i : ℕ)]] =>
            (TokenLayer.pieceWeb _ (singleState _ (τ i) x.1) x.2).Inner) (stagePieceEquiv _) y))

include hτ in
/-- A segment inside one layer in the web of the stage. -/
theorem layerSegment_pieceInner (i : Fin ls.length)
    (x : StagePieceIndex [ls[(i : ℕ)]])
    (s : (TokenLayer.pieceWeb _ (singleState _ (τ i) x.1) x.2).Inner) :
    layerSegment h hL τ hτ i (Sum.inr (pieceInner (isTokenPath_singleton _) Nat.one_pos
      (singleState _ (τ i)) (fitting_singleState _ (τ i) (hτ i)) x s)) =
      Sum.inr (layerInner h hL τ hτ i ⟨x, s⟩) :=
  congrArg (fun z => Sum.inr (layerInner h hL τ hτ i z)) (Equiv.apply_symm_apply _ _)

include hτ in
/-- The segments of a piece of one layer. -/
theorem layerSegment_pieceSegment (i : Fin ls.length) (idx : TokenLayer.Index ls[(i : ℕ)])
    (s : Fin (TokenLayer.pieceEnds _ idx) ⊕ (TokenLayer.pieceWeb _ (τ i) idx).Inner) :
    layerSegment h hL τ hτ i (pieceSegment (isTokenPath_singleton _) Nat.one_pos
      (singleState _ (τ i)) (fitting_singleState _ (τ i) (hτ i)) ⟨⟨0, Nat.one_pos⟩, idx⟩ s) =
      pieceSegment h hL τ hτ ⟨i, idx⟩ s := by
  rcases s with b | s
  · obtain ⟨c, hc, e⟩ := markSegment_oneLayer (hτ i) (TokenLayer.pieceEnd _ idx b)
    refine (congrArg (layerSegment h hL τ hτ i) e).trans ?_
    show markSegment h hL τ hτ (layerMark h i (layerEndPlace _ c)) = _
    rw [hc]
    rfl
  · exact layerSegment_pieceInner h hL τ hτ i ⟨⟨0, Nat.one_pos⟩, idx⟩ s

include hτ in
/-- The colour of a segment of one layer is kept. -/
theorem colour_layerSegment (i : Fin ls.length)
    (s : StageEnd (TokenLayer.dom ls[(i : ℕ)]) (TokenLayer.cod ls[(i : ℕ)]) ⊕
      (oneLayer (hτ i)).Inner) :
    (stageWeb h hL τ hτ).colour (layerSegment h hL τ hτ i s) = (oneLayer (hτ i)).colour s := by
  rcases s with b | y
  · refine (colour_markSegment h hL τ hτ _).trans ((congrArg tokenLabel
      (getElem_layerMark h i (layerEndPlace _ b))).trans ?_)
    rcases b with a | a <;>
      simp [layerEndPlace, TokenLayer.endToken, MarkedWeb.colour, endColour]
  · obtain ⟨⟨⟨j, hj⟩, idx⟩, s, rfl⟩ := exists_oneLayerInner (hτ i) y
    obtain rfl : j = 0 := by
      rw [List.length_singleton] at hj
      omega
    have hc : ∀ (l' : List (TokenLayer n)) {u' v'} (h' : IsTokenPath u' l' v') (hL' : 0 < l'.length)
        (τ' : StageStates l') (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i)) (x : StagePieceIndex l') s,
        (stageWeb h' hL' τ' hτ').colour (pieceSegment h' hL' τ' hτ' x (Sum.inr s)) =
          (TokenLayer.pieceWeb _ (τ' x.1) x.2).colInner s := by
      intro l' u' v' h' hL' τ' hτ' x s
      obtain ⟨j, rfl⟩ := (stagePieceEquiv l').surjective x
      rw [pieceSegment_stagePieceEquiv]
      rfl
    have e := layerSegment_pieceSegment h hL τ hτ i idx (Sum.inr s)
    exact ((congrArg (stageWeb h hL τ hτ).colour e).trans (hc ls h hL τ hτ ⟨i, idx⟩ s)).trans
      (hc _ (isTokenPath_singleton _) Nat.one_pos _ (fitting_singleState _ (τ i) (hτ i))
        ⟨⟨0, Nat.one_pos⟩, idx⟩ s).symm

include hτ in
/-- The vertices of one layer are vertices of the stage. -/
theorem exists_vertex_layerSegment (i : Fin ls.length) (a : Fin (oneLayer (hτ i)).numVertices) :
    ∃ y, (stageWeb h hL τ hτ).outs y = ((oneLayer (hτ i)).outs a).map
        (layerSegment h hL τ hτ i) ∧
      (stageWeb h hL τ hτ).ins y = ((oneLayer (hτ i)).ins a).map (layerSegment h hL τ hτ i) := by
  obtain ⟨⟨⟨j, hj⟩, idx⟩, b, rfl⟩ := exists_pieceVertex (isTokenPath_singleton _) Nat.one_pos
    (singleState _ (τ i)) (fitting_singleState _ (τ i) (hτ i)) a
  obtain rfl : j = 0 := by
    rw [List.length_singleton] at hj
    omega
  refine ⟨pieceVertex h hL τ hτ ⟨i, idx⟩ b, ?_, ?_⟩
  · rw [(outs_pieceVertex h hL τ hτ ⟨i, idx⟩ b).1,
      (outs_pieceVertex (isTokenPath_singleton _) Nat.one_pos (singleState _ (τ i))
        (fitting_singleState _ (τ i) (hτ i)) ⟨⟨0, Nat.one_pos⟩, idx⟩ b).1, List.map_map]
    exact List.map_congr_left fun s _ => (layerSegment_pieceSegment h hL τ hτ i idx s).symm
  · rw [(outs_pieceVertex h hL τ hτ ⟨i, idx⟩ b).2,
      (outs_pieceVertex (isTokenPath_singleton _) Nat.one_pos (singleState _ (τ i))
        (fitting_singleState _ (τ i) (hτ i)) ⟨⟨0, Nat.one_pos⟩, idx⟩ b).2, List.map_map]
    exact List.map_congr_left fun s _ => (layerSegment_pieceSegment h hL τ hτ i idx s).symm

include hτ in
/-- Every vertex of a stage is a vertex of a layer. -/
theorem exists_layer_vertex (y : Fin (stageWeb h hL τ hτ).numVertices) :
    ∃ (i : Fin ls.length) (a : Fin (oneLayer (hτ i)).numVertices),
      (stageWeb h hL τ hτ).outs y = ((oneLayer (hτ i)).outs a).map (layerSegment h hL τ hτ i) ∧
      (stageWeb h hL τ hτ).ins y = ((oneLayer (hτ i)).ins a).map (layerSegment h hL τ hτ i) := by
  obtain ⟨⟨i, idx⟩, b, rfl⟩ := exists_pieceVertex h hL τ hτ y
  refine ⟨i, pieceVertex (isTokenPath_singleton _) Nat.one_pos (singleState _ (τ i))
    (fitting_singleState _ (τ i) (hτ i)) ⟨⟨0, Nat.one_pos⟩, idx⟩ b, ?_, ?_⟩
  · rw [(outs_pieceVertex h hL τ hτ ⟨i, idx⟩ b).1,
      (outs_pieceVertex (isTokenPath_singleton _) Nat.one_pos (singleState _ (τ i))
        (fitting_singleState _ (τ i) (hτ i)) ⟨⟨0, Nat.one_pos⟩, idx⟩ b).1, List.map_map]
    exact List.map_congr_left fun s _ => (layerSegment_pieceSegment h hL τ hτ i idx s).symm
  · rw [(outs_pieceVertex h hL τ hτ ⟨i, idx⟩ b).2,
      (outs_pieceVertex (isTokenPath_singleton _) Nat.one_pos (singleState _ (τ i))
        (fitting_singleState _ (τ i) (hτ i)) ⟨⟨0, Nat.one_pos⟩, idx⟩ b).2, List.map_map]
    exact List.map_congr_left fun s _ => (layerSegment_pieceSegment h hL τ hτ i idx s).symm

end FoamCat

end
