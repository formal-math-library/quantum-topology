/-
The colourings at the two ends of the trace of a carried diagram.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders
import Canon.Lemmas.FloerLinks.TraceMatching.Ends
import Canon.Lemmas.FloerLinks.Sweep.DotSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelColours

/-!
# Colours carried by an isotopy

An isotopy that carries a diagram onto another takes the plain points and the corners to plain
points and corners.  No such point is a vertex of a resolution, so a colouring has one pigment
there, and these pigments decide it.  Two coloured resolutions of matched states are matched if
they have one pigment at each such point and its image.  Matching is a bijection, and it is where
the colour matrix of a trace does not vanish.

* `KhovanovStudies.LasagnaBraid.IsMatched`: matched coloured resolutions.
* `KhovanovStudies.LasagnaBraid.exists_matched_left`: **each resolution is matched.**
* `KhovanovStudies.LasagnaBraid.colourMatrix_ne_zero_iff`: **the entries of a trace.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat
open FloerLinks FloerLinks.Sweep FloerLinks.TraceMatching Set

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {r : D.State} {r' : D'.State}

/-- The corner of a piece at an end of a crossing. -/
def endCorner : Fin 8 → Fin 8 :=
  ![0, 1, 0, 0, 0, 0, 2, 3]

/-- The plain points and the corners. -/
def IsOuterPoint (D : DrawnDiagram) (p : ℝ × ℝ) : Prop :=
  p ∈ plainSupport D ∨ ∃ (c : Fin D.numCrossings) (j : Fin 8), j < 4 ∧ D.node c j = p

/-- The point lies on a piece of the resolution. -/
def OnPiece (D : DrawnDiagram) (r : D.State) (q : D.Piece) (p : ℝ × ℝ) : Prop :=
  D.pieceThickness r q ≠ 0 ∧ p ∈ segment ℝ (D.pieceTail q) (D.pieceHead q)

/-- The end piece at a corner of a crossing. -/
theorem onPiece_corner (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) {j : Fin 8}
    (hj : j < 4) : ∃ k : Fin 8, endCorner k = j ∧ (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) ∧
      OnPiece D r (.inr (c, k)) (D.node c j) := by
  have h : ∀ k : Fin 8, (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) →
      D.pieceThickness r (.inr (c, k)) ≠ 0 := fun k hk => by
    rw [TraceMatching.pieceThickness_inr hD]
    rcases state_eq_zero_or_one (r := r) (c := c) hD with hc | hc <;>
      rcases hk with rfl | rfl | rfl | rfl <;> simp [ladderLabel, hc]
  fin_cases j <;> first
    | exact absurd hj (by decide)
    | exact ⟨0, rfl, by decide, h 0 (by decide), left_mem_segment ℝ _ _⟩
    | exact ⟨1, rfl, by decide, h 1 (by decide), left_mem_segment ℝ _ _⟩
    | exact ⟨6, rfl, by decide, h 6 (by decide), right_mem_segment ℝ _ _⟩
    | exact ⟨7, rfl, by decide, h 7 (by decide), right_mem_segment ℝ _ _⟩

/-- The corner of an end piece lies on it. -/
theorem endCorner_mem (c : Fin D.numCrossings) {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) :
    endCorner k < 4 ∧ D.node c (endCorner k) ∈
      segment ℝ (D.pieceTail (.inr (c, k))) (D.pieceHead (.inr (c, k))) := by
  rcases hk with rfl | rfl | rfl | rfl
  exacts [⟨by decide, left_mem_segment ℝ _ _⟩, ⟨by decide, left_mem_segment ℝ _ _⟩,
    ⟨by decide, right_mem_segment ℝ _ _⟩, ⟨by decide, right_mem_segment ℝ _ _⟩]

/-- An outer point lies on a piece of each resolution. -/
theorem IsOuterPoint.exists_onPiece (hD : D.IsUncoloured) {p : ℝ × ℝ} (hp : IsOuterPoint D p)
    (r : D.State) : ∃ q, OnPiece D r q p := by
  rcases hp with hp | ⟨c, j, hj, rfl⟩
  · obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
    exact ⟨.inl e, by simp [DrawnDiagram.pieceThickness, show D.IsPlain e from he, hD e], hpe⟩
  · obtain ⟨k, -, -, hk⟩ := onPiece_corner hD r c hj
    exact ⟨_, hk⟩

/-- A corner is an end of a segment of the diagram. -/
theorem exists_edge_end (c : Fin D.numCrossings) {j : Fin 8} (hj : j < 4) :
    ∃ e, D.node c j = D.tail e ∨ D.node c j = D.head e := by
  fin_cases j <;> first
    | exact absurd hj (by decide)
    | exact ⟨D.leftStrand c, .inl rfl⟩
    | exact ⟨D.rightStrand c, .inl rfl⟩
    | exact ⟨D.leftStrand c, .inr rfl⟩
    | exact ⟨D.rightStrand c, .inr rfl⟩

/-- An outer point is no vertex of a resolution. -/
theorem IsOuterPoint.not_isVertex (hD : D.IsUncoloured) {p : ℝ × ℝ} (hp : IsOuterPoint D p)
    (r : D.State) : ¬ (D.resolution r).IsVertex p := by
  rcases hp with hp | ⟨c, j, hj, rfl⟩
  · exact not_isVertex_of_mem_plainSupport hD hp
  intro hv
  obtain ⟨e, he⟩ := exists_edge_end c hj
  obtain ⟨c', -, h | h⟩ := exists_node_of_isVertex hD hv <;> rw [h] at he
  exacts [he.elim (D.inner_ne_end c' le_rfl e).1 (D.inner_ne_end c' le_rfl e).2,
    he.elim (D.inner_ne_end c' (by decide) e).1 (D.inner_ne_end c' (by decide) e).2]

/-- **At an outer point a colouring has one pigment.** -/
theorem pigments_eq_at (hD : D.IsUncoloured) (x : Coloured N D) {p : ℝ × ℝ}
    (hp : IsOuterPoint D p) {q q' : D.Piece} (hq : OnPiece D x.1 q p)
    (hq' : OnPiece D x.1 q' p) : pigments x q = pigments x q' := by
  obtain ⟨e, rfl⟩ := D.exists_pieceAt hq.1
  obtain ⟨e', rfl⟩ := D.exists_pieceAt hq'.1
  classical
  exact (D.pieceColour_pieceAt x.2.1 e).trans ((colour_eq_of_not_isVertex
    (Finset.mem_filter.1 x.2.2).2 (hp.not_isVertex hD x.1) hq.2 hq'.2).trans
      (D.pieceColour_pieceAt x.2.1 e').symm)

/-- **The pigments at the outer pieces decide a colouring.** -/
theorem coloured_ext_outer (hD : D.IsUncoloured) {x x' : Coloured N D} (h₁ : x.1 = x'.1)
    (hplain : ∀ e, D.IsPlain e → pigments x (.inl e) = pigments x' (.inl e))
    (hend : ∀ c k, (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) →
      pigments x (.inr (c, k)) = pigments x' (.inr (c, k))) : x = x' := by
  have hκ := isPieceColouring_pigments x
  have hκ' := isPieceColouring_pigments x'
  rw [← h₁] at hκ'
  refine coloured_ext h₁ (funext fun q => ?_)
  rcases q with e | ⟨c, k⟩
  · by_cases he : D.IsPlain e
    · exact hplain e he
    · have h0 : D.pieceThickness x.1 (.inl e) = 0 := by simp [DrawnDiagram.pieceThickness, he]
      rw [hκ.eq_empty h0, hκ'.eq_empty h0]
  have e0 := hend c 0 (by decide)
  have e1 := hend c 1 (by decide)
  have e6 := hend c 6 (by decide)
  have e7 := hend c 7 (by decide)
  rcases state_eq_zero_or_one (r := x.1) (c := c) hD with hc | hc
  · have h4 : D.pieceThickness x.1 (.inr (c, 4)) = 0 := by
      simp [TraceMatching.pieceThickness_inr hD, ladderLabel, hc]
    have h5 : D.pieceThickness x.1 (.inr (c, 5)) = 0 := by
      simp [TraceMatching.pieceThickness_inr hD, ladderLabel, hc]
    obtain ⟨-, -, a2, a3⟩ := hκ.straight h4 h5
    obtain ⟨-, -, b2, b3⟩ := hκ'.straight h4 h5
    fin_cases k <;> first
      | assumption
      | exact a2.trans (e0.trans b2.symm)
      | exact a3.trans (e1.trans b3.symm)
      | exact (hκ.eq_empty h4).trans (hκ'.eq_empty h4).symm
      | exact (hκ.eq_empty h5).trans (hκ'.eq_empty h5).symm
  · have h3 : D.pieceThickness x.1 (.inr (c, 3)) = 0 := by
      simp [TraceMatching.pieceThickness_inr hD, ladderLabel, hc]
    obtain ⟨-, -, a4, a5, a2, -⟩ := hκ.disjoint h3
    obtain ⟨-, -, b4, b5, b2, -⟩ := hκ'.disjoint h3
    fin_cases k <;> first
      | assumption
      | exact a4.trans (e1.trans b4.symm)
      | exact a5.trans (e6.trans b5.symm)
      | exact a2.trans ((congrArg₂ (· ∪ ·) e0 e1).trans b2.symm)
      | exact (hκ.eq_empty h3).trans (hκ'.eq_empty h3).symm

/-- Corners are carried to corners. -/
theorem node_of_carries (hc : CarriesDiagram D D' ψ σ) (c : Fin D.numCrossings) {j : Fin 8}
    (hj : j < 4) : ψ.toFun 1 (D.node c j) = D'.node (σ c) j := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.1 c
  have hp := hc.2.1 c
  have hleft : ψ.toFun 1 (D.tail (D.leftStrand c)) = D'.tail (D'.leftStrand (σ c)) ∧
      ψ.toFun 1 (D.head (D.leftStrand c)) = D'.head (D'.leftStrand (σ c)) ∧
      ψ.toFun 1 (D.tail (D.rightStrand c)) = D'.tail (D'.rightStrand (σ c)) ∧
      ψ.toFun 1 (D.head (D.rightStrand c)) = D'.head (D'.rightStrand (σ c)) := by
    by_cases h : D.IsPositive c <;>
      simp [DrawnDiagram.leftStrand, DrawnDiagram.rightStrand, hp, h, h₁, h₂, h₃, h₄]
  fin_cases j <;> first
    | exact absurd hj (by decide)
    | exact hleft.1
    | exact hleft.2.1
    | exact hleft.2.2.1
    | exact hleft.2.2.2

/-- Outer points go to outer points, and all of these are reached. -/
theorem isOuterPoint_carried_iff (hc : CarriesDiagram D D' ψ σ) (p : ℝ × ℝ) :
    IsOuterPoint D' (ψ.toFun 1 p) ↔ IsOuterPoint D p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | ⟨c', j, hj, h⟩
    · rw [← hc.2.2.1] at h
      obtain ⟨q, hq, he⟩ := h
      exact .inl ((ψ.toFun 1).injective he ▸ hq)
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      exact .inr ⟨c, j, hj, (ψ.toFun 1).injective ((node_of_carries hc c hj).trans h)⟩
  · rcases h with h | ⟨c, j, hj, rfl⟩
    · exact .inl (hc.2.2.1 ▸ mem_image_of_mem _ h)
    · exact .inr ⟨σ c, j, hj, (node_of_carries hc c hj).symm⟩

/-- **Matched coloured resolutions**: matched states, and one pigment at each outer point and its
image. -/
def IsMatched (ψ : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (x : Coloured N D) (y : Coloured N D') : Prop :=
  (∀ c, (x.1 c : ℕ) = y.1 (σ c)) ∧ ∀ p, IsOuterPoint D p →
    ∀ q, OnPiece D x.1 q p → ∀ q', OnPiece D' y.1 q' (ψ.toFun 1 p) → pigments x q = pigments y q'

/-- At the ends of a crossing matched coloured resolutions have one pigment. -/
theorem IsMatched.pigments_end (hc : CarriesDiagram D D' ψ σ) (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) {x : Coloured N D} {y : Coloured N D'} (h : IsMatched ψ σ x y)
    (c : Fin D.numCrossings) {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) :
    pigments x (.inr (c, k)) = pigments y (.inr (σ c, k)) := by
  obtain ⟨hj, hmem⟩ := endCorner_mem (D := D) c hk
  refine h.2 _ (.inr ⟨c, _, hj, rfl⟩) _ ⟨?_, hmem⟩ _ ⟨?_, ?_⟩
  · rw [thickness_end hD x.1 c hk]
    exact one_ne_zero
  · rw [thickness_end hD' y.1 (σ c) hk]
    exact one_ne_zero
  · rw [node_of_carries hc c hj]
    exact (endCorner_mem (D := D') (σ c) hk).2

/-- One coloured resolution is matched with one at most, on each side. -/
theorem IsMatched.unique (hc : CarriesDiagram D D' ψ σ) (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) {x x' : Coloured N D} {y y' : Coloured N D'}
    (h : IsMatched ψ σ x y) (h' : IsMatched ψ σ x' y') : x = x' ↔ y = y' := by
  constructor
  · rintro rfl
    refine coloured_ext_outer hD' (funext fun c' => ?_) (fun e he => ?_) fun c' k hk => ?_
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      exact Fin.ext ((h.1 c).symm.trans (h'.1 c))
    · obtain ⟨p, hp⟩ := (ψ.toFun 1).surjective (D'.tail e)
      have hmem : ψ.toFun 1 p ∈ segment ℝ (D'.tail e) (D'.head e) := hp ▸ left_mem_segment ℝ _ _
      have hout := (isOuterPoint_carried_iff hc p).1 (.inl (mem_iUnion₂.2 ⟨e, he, hmem⟩))
      obtain ⟨q, hq⟩ := hout.exists_onPiece hD x.1
      have hne : ∀ s : D'.State, D'.pieceThickness s (.inl e) ≠ 0 := fun s => by
        simp [DrawnDiagram.pieceThickness, he, hD' e]
      exact (h.2 p hout q hq _ ⟨hne _, hmem⟩).symm.trans (h'.2 p hout q hq _ ⟨hne _, hmem⟩)
    · obtain ⟨c, rfl⟩ := σ.surjective c'
      exact (h.pigments_end hc hD hD' c hk).symm.trans (h'.pigments_end hc hD hD' c hk)
  · rintro rfl
    refine coloured_ext_outer hD (funext fun c => Fin.ext ((h.1 c).trans (h'.1 c).symm))
      (fun e he => ?_) fun c k hk => ?_
    · have hout : IsOuterPoint D (D.tail e) :=
        .inl (mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩)
      obtain ⟨q', hq'⟩ := ((isOuterPoint_carried_iff hc _).2 hout).exists_onPiece hD' y.1
      have hne : ∀ s : D.State, D.pieceThickness s (.inl e) ≠ 0 := fun s => by
        simp [DrawnDiagram.pieceThickness, he, hD e]
      exact (h.2 _ hout _ ⟨hne _, left_mem_segment ℝ _ _⟩ q' hq').trans
        (h'.2 _ hout _ ⟨hne _, left_mem_segment ℝ _ _⟩ q' hq').symm
    · exact (h.pigments_end hc hD hD' c hk).trans (h'.pigments_end hc hD hD' c hk).symm

/-- Along a plain segment the pigment at the image is one. -/
theorem pigments_const_of_carries (hc : CarriesDiagram D D' ψ σ) (hD' : D'.IsUncoloured)
    (y : Coloured N D') {e : Fin D.numEdges} (he : D.IsPlain e) {p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ (D.tail e) (D.head e)) (hp : p ∈ segment ℝ (D.tail e) (D.head e))
    {q₀ q : D'.Piece} (hq₀ : OnPiece D' y.1 q₀ (ψ.toFun 1 p₀))
    (hq : OnPiece D' y.1 q (ψ.toFun 1 p)) : pigments y q₀ = pigments y q := by
  classical
  by_contra hne
  let cover : (Finset (Fin N) → Prop) → Set (ℝ × ℝ) := fun R =>
    ψ.toFun 1 ⁻¹' ⋃ b ∈ {b : D'.Piece | D'.pieceThickness y.1 b ≠ 0 ∧ R (pigments y b)},
      segment ℝ (D'.pieceTail b) (D'.pieceHead b)
  have hcl : ∀ R, IsClosed (cover R) := fun R =>
    ((Set.toFinite _).isClosed_biUnion fun b _ => by
      rw [segment_eq_image']
      exact (isCompact_Icc.image (by fun_prop)).isClosed).preimage (ψ.toFun 1).continuous
  have hout : ∀ z ∈ segment ℝ (D.tail e) (D.head e), IsOuterPoint D' (ψ.toFun 1 z) := fun z hz =>
    (isOuterPoint_carried_iff hc z).2 (.inl (mem_iUnion₂.2 ⟨e, he, hz⟩))
  obtain ⟨z, hz, hza, hzb⟩ := isPreconnected_closed_iff.1 (convex_segment _ _).isPreconnected
    (cover (· = pigments y q₀)) (cover (· ≠ pigments y q₀)) (hcl (· = pigments y q₀))
    (hcl (· ≠ pigments y q₀))
    (fun z hz => by
      obtain ⟨b, hb⟩ := (hout z hz).exists_onPiece hD' y.1
      exact (em (pigments y b = pigments y q₀)).imp
        (fun h => mem_iUnion₂.2 ⟨b, ⟨hb.1, h⟩, hb.2⟩)
        fun h => mem_iUnion₂.2 ⟨b, ⟨hb.1, h⟩, hb.2⟩)
    ⟨p₀, hp₀, mem_iUnion₂.2 ⟨q₀, ⟨hq₀.1, rfl⟩, hq₀.2⟩⟩
    ⟨p, hp, mem_iUnion₂.2 ⟨q, ⟨hq.1, fun h => hne h.symm⟩, hq.2⟩⟩
  obtain ⟨a, ⟨ha, ha'⟩, hma⟩ := mem_iUnion₂.1 hza
  obtain ⟨b, ⟨hb, hb'⟩, hmb⟩ := mem_iUnion₂.1 hzb
  exact hb' ((pigments_eq_at hD' y (hout z hz) ⟨hb, hmb⟩ ⟨ha, hma⟩).trans ha')

open Classical in
/-- **Each coloured resolution of the second diagram is matched.** -/
theorem exists_matched_left (hc : CarriesDiagram D D' ψ σ) (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (y : Coloured N D') : ∃ x : Coloured N D, IsMatched ψ σ x y := by
  have hlt : ∀ c, (y.1 (σ c) : ℕ) < min (D.leftColour c) (D.rightColour c) + 1 := fun c => by
    have := choice_le_one hD' y.1 (σ c)
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]
    omega
  set s : D.State := fun c => ⟨y.1 (σ c), hlt c⟩ with hs
  have himg : ∀ e, D.IsPlain e → ∃ q, OnPiece D' y.1 q (ψ.toFun 1 (D.tail e)) := fun e he =>
    ((isOuterPoint_carried_iff hc _).2
      (.inl (mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩))).exists_onPiece hD' y.1
  choose im him using himg
  set κ : D.Piece → Finset (Fin N) := Sum.elim
    (fun e => if he : D.IsPlain e then pigments y (im e he) else ∅)
    (fun a => pigments y (.inr (σ a.1, a.2))) with hκdef
  have hth : ∀ c k, D.pieceThickness s (.inr (c, k)) = D'.pieceThickness y.1 (.inr (σ c, k)) :=
    fun c k => by
      rw [TraceMatching.pieceThickness_inr hD, TraceMatching.pieceThickness_inr hD']
  -- at outer points the pigment is that at the image
  have hat : ∀ p, IsOuterPoint D p → ∀ q, OnPiece D s q p →
      (∀ c k, q = .inr (c, k) →
        (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) ∧ D.node c (endCorner k) = p) →
      ∀ q', OnPiece D' y.1 q' (ψ.toFun 1 p) → κ q = pigments y q' := by
    intro p hp q hq hend q' hq'
    rcases q with e | ⟨c, k⟩
    · have he : D.IsPlain e := D.isPlain_of_present s hq.1
      simp only [hκdef, Sum.elim_inl, dif_pos he]
      exact pigments_const_of_carries hc hD' y he (left_mem_segment ℝ _ _) hq.2 (him e he) hq'
    · obtain ⟨hk, hcor⟩ := hend c k rfl
      obtain ⟨hj, -⟩ := endCorner_mem (D := D) c hk
      refine pigments_eq_at hD' y ((isOuterPoint_carried_iff hc p).2 hp) ⟨?_, ?_⟩ hq'
      · rw [thickness_end hD' y.1 (σ c) hk]
        exact one_ne_zero
      · rw [← hcor, node_of_carries hc c hj]
        exact (endCorner_mem (D := D') (σ c) hk).2
  have hκ : D.IsPieceColouring (D.pieceThickness s) κ := by
    refine ⟨fun q => ?_, fun p i => ?_⟩
    · rcases q with e | ⟨c, k⟩
      · by_cases he : D.IsPlain e
        · have hout : IsOuterPoint D' (ψ.toFun 1 (D.tail e)) := (isOuterPoint_carried_iff hc _).2
            (.inl (mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩))
          simp only [hκdef, Sum.elim_inl, dif_pos he, DrawnDiagram.pieceThickness, hD e, if_pos he]
          rcases hout with hout | ⟨c', j, hj, hnode⟩
          · obtain ⟨e', he', hm⟩ := mem_iUnion₂.1 hout
            have hne : D'.pieceThickness y.1 (.inl e') = 1 := by
              simp [DrawnDiagram.pieceThickness, show D'.IsPlain e' from he', hD' e']
            rw [pigments_eq_at hD' y (.inl hout) (him e he) (q' := .inl e')
              ⟨by rw [hne]; exact one_ne_zero, hm⟩, (isPieceColouring_pigments y).card, hne]
          · obtain ⟨k, -, hk, hon⟩ := onPiece_corner hD' y.1 c' hj
            rw [pigments_eq_at hD' y (.inr ⟨c', j, hj, hnode⟩) (him e he) (hnode ▸ hon),
              (isPieceColouring_pigments y).card, thickness_end hD' y.1 c' hk]
        · simp [hκdef, he, DrawnDiagram.pieceThickness]
      · rw [hth]
        exact (isPieceColouring_pigments y).card _
    by_cases hin : ∃ c, ∃ k : Fin 8, 4 ≤ k ∧ D.node c k = p
    · obtain ⟨c, k, hk, rfl⟩ := hin
      refine Eq.trans ?_ ((isPieceColouring_pigments y).conservation (σ c) i hk)
      refine (Fintype.sum_of_injective (fun l => (Sum.inr (c, l) : D.Piece))
        (fun a b e => by simpa using e) _ _ (fun q hq => ?_) fun l => ?_).symm
      · have hne : ¬ (D.pieceTail q = D.node c k ∨ D.pieceHead q = D.node c k) := fun e => by
          obtain ⟨l, rfl, -⟩ := D.exists_ladder_of_end hk e
          exact hq ⟨l, rfl⟩
        rw [not_or] at hne
        simp [hne.1, hne.2]
      · simp only [hκdef, Sum.elim_inr, DrawnDiagram.pieceHead, DrawnDiagram.pieceTail,
          (D.node_injective c).eq_iff]
    -- away from the inner points each piece has the pigment at the image
    push Not at hin
    by_cases hex : ∃ q, D.pieceThickness s q ≠ 0 ∧ (D.pieceHead q = p ∨ D.pieceTail q = p)
    swap
    · push Not at hex
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : D.pieceThickness s q = 0
      · have : κ q = ∅ := by
          rcases q with e | ⟨c, k⟩
          · by_cases he : D.IsPlain e
            · simp [DrawnDiagram.pieceThickness, he, hD e] at hq
            · simp [hκdef, he]
          · exact (isPieceColouring_pigments y).eq_empty (hth c k ▸ hq)
        simp [this]
      · simp [hex q hq]
    have hends : ∀ q, D.pieceThickness s q ≠ 0 → D.pieceHead q = p ∨ D.pieceTail q = p →
        IsOuterPoint D p ∧ OnPiece D s q p ∧ ∀ c k, q = .inr (c, k) →
          (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) ∧ D.node c (endCorner k) = p := by
      intro q hq he
      have hon : OnPiece D s q p := ⟨hq, he.elim (fun h => h ▸ right_mem_segment ℝ _ _)
        fun h => h ▸ left_mem_segment ℝ _ _⟩
      rcases q with e | ⟨c, k⟩
      · exact ⟨.inl (mem_iUnion₂.2 ⟨e, D.isPlain_of_present s hq, hon.2⟩), hon,
          fun _ _ h => absurd h Sum.inl_ne_inr⟩
      have hk : (k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7) ∧ D.node c (endCorner k) = p := by
        have key : ∀ {m}, D.node c m = p → ¬ 4 ≤ m := fun h h4 => hin c _ h4 h
        rcases he with h | h <;> have := key h <;> fin_cases k <;> first
          | exact absurd (by decide) this
          | exact ⟨by decide, h⟩
      refine ⟨.inr ⟨c, endCorner k, (endCorner_mem (D := D) c hk.1).1, hk.2⟩, hon,
        fun c' k' h => ?_⟩
      cases h
      exact hk
    obtain ⟨q₀, hq₀, he₀⟩ := hex
    obtain ⟨hout, -, -⟩ := hends q₀ hq₀ he₀
    obtain ⟨q', hq'⟩ := ((isOuterPoint_carried_iff hc p).2 hout).exists_onPiece hD' y.1
    set C := pigments y q'
    have hterm : ∀ q, (if i ∈ κ q then (1 : ℤ) else 0) *
        ((if D.pieceHead q = p then 1 else 0) - if D.pieceTail q = p then 1 else 0) =
        (if i ∈ C then (1 : ℤ) else 0) *
          (((if D.pieceHead q = p then D.pieceThickness s q else 0 : ℕ) : ℤ) -
          ((if D.pieceTail q = p then D.pieceThickness s q else 0 : ℕ) : ℤ)) := by
      intro q
      by_cases he : D.pieceHead q = p ∨ D.pieceTail q = p
      swap
      · rw [not_or] at he
        simp [he.1, he.2]
      by_cases hq : D.pieceThickness s q = 0
      · have : κ q = ∅ := by
          rcases q with e | ⟨c, k⟩
          · by_cases hp' : D.IsPlain e
            · simp [DrawnDiagram.pieceThickness, hp', hD e] at hq
            · simp [hκdef, hp']
          · exact (isPieceColouring_pigments y).eq_empty (hth c k ▸ hq)
        simp [this, hq]
      obtain ⟨-, hon, hk⟩ := hends q hq he
      have h1 : D.pieceThickness s q = 1 := by
        rcases q with e | ⟨c, k⟩
        · simp [DrawnDiagram.pieceThickness, D.isPlain_of_present s hq, hD e]
        · exact thickness_end hD s c (hk c k rfl).1
      rw [hat p hout q hon hk q' hq', h1]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Nat.cast_sum, ← Nat.cast_sum]
    have hflow := (D.piece_flow s p).1
    simp only [DrawnDiagram.endWeight, id] at hflow
    rw [hflow, sub_self, mul_zero]
  obtain ⟨γ, hγ⟩ := exists_pigments_eq hκ
  refine ⟨⟨s, γ⟩, fun c => rfl, fun p hp q hq q' hq' => ?_⟩
  rw [hγ]
  rcases hp with hp | ⟨c, j, hj, rfl⟩
  · obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
    have hon : OnPiece D s (.inl e) p :=
      ⟨by simp [DrawnDiagram.pieceThickness, show D.IsPlain e from he, hD e], hpe⟩
    have := pigments_eq_at hD ⟨s, γ⟩ (.inl hp) hq hon
    rw [hγ] at this
    rw [this]
    exact hat p (.inl hp) _ hon (fun _ _ h => absurd h Sum.inl_ne_inr) q' hq'
  · obtain ⟨k, hkj, hk, hon⟩ := onPiece_corner hD s c hj
    have hout : IsOuterPoint D (D.node c j) := .inr ⟨c, j, hj, rfl⟩
    have := pigments_eq_at hD ⟨s, γ⟩ hout hq hon
    rw [hγ] at this
    rw [this]
    refine hat _ hout _ hon (fun c' k' h => ?_) q' hq'
    cases h
    exact ⟨hk, by rw [hkj]⟩

variable {W : FoamBetween (D.resolution r) (D'.resolution r')}

/-- The two ends of a colouring of a trace are matched. -/
theorem isMatched_of_colouring (hD : D.IsUncoloured)
    (hs : ∀ c, (r c : ℕ) = r' (σ c)) (hW : IsTraceFoam ψ W) (Y : Colouring N W.toFoam)
    {γ : {γ // γ ∈ (D.resolution r).colourings N}} {γ' : {γ // γ ∈ (D'.resolution r').colourings N}}
    (hb : W.bottomPigments Y = γ.1) (ht : W.topPigments Y = γ'.1) :
    IsMatched ψ σ (⟨r, γ⟩ : Coloured N D) ⟨r', γ'⟩ := by
  refine ⟨hs, fun p hp q hq q' hq' => ?_⟩
  obtain ⟨e, rfl⟩ := D.exists_pieceAt hq.1
  obtain ⟨e', rfl⟩ := D'.exists_pieceAt hq'.1
  refine (D.pieceColour_pieceAt γ.1 e).trans (Eq.trans ?_ (D'.pieceColour_pieceAt γ'.1 e').symm)
  rw [← hb, ← ht]
  exact (TraceMatching.topPigments_eq (Trace.polyhedron_of_isTraceFoam ψ hW) Y hq'.2
    (hp.not_isVertex hD r) hq.2).symm

open Classical in
/-- **The entries of a trace** do not vanish exactly at the matched colourings. -/
theorem colourMatrix_ne_zero_iff (hc : CarriesDiagram D D' ψ σ) (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hs : ∀ c, (r c : ℕ) = r' (σ c)) (hW : IsTraceFoam ψ W)
    (γ : {γ // γ ∈ (D.resolution r).colourings N})
    (γ' : {γ // γ ∈ (D'.resolution r').colourings N}) :
    colourMatrix N W γ.1 γ'.1 ≠ 0 ↔ IsMatched ψ σ (⟨r, γ⟩ : Coloured N D) ⟨r', γ'⟩ := by
  have P := Trace.polyhedron_of_isTraceFoam ψ hW
  constructor
  · intro h
    obtain ⟨Y, hY, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨-, hb, ht⟩ := Finset.mem_filter.1 hY
    exact isMatched_of_colouring hD hs hW Y hb ht
  intro hm
  have hγ : (D.resolution r).IsColouring γ.1 := (Finset.mem_filter.1 γ.2).2
  let Y := spreadColouring P hγ
  have hb : W.bottomPigments Y = γ.1 := bottomPigments_spreadColouring P hγ
  have ht : W.topPigments Y = γ'.1 := by
    have hcol : W.topPigments Y ∈ (D'.resolution r').colourings N :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isColouring_topPigments Y⟩
    have := ((isMatched_of_colouring hD hs hW Y (γ' := ⟨_, hcol⟩) hb rfl).unique hc hD hD'
      hm).1 rfl
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
  have hfilter : (Finset.univ.filter fun Z : Colouring N W.toFoam =>
      W.bottomPigments Z = γ.1 ∧ W.topPigments Z = γ'.1) = {Y} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hb, ht], fun Z hZ =>
      eq_of_bottomPigments_eq P ((Finset.mem_filter.1 hZ).2.1.trans hb.symm)⟩
  rw [colourMatrix, hfilter, Finset.sum_singleton]
  have hnum : W.numerator Y = 1 := by simp [DecoratedFoam.numerator, hW.1 _]
  rw [hnum, map_one, one_mul]
  refine transferWeight_ne_zero W Y ?_ ?_
  · rw [hb]
    exact (D.hasIntegralSplitting_resolution N r).isFillable hγ
  · rw [ht]
    exact (D'.hasIntegralSplitting_resolution N r').isFillable (Finset.mem_filter.1 γ'.2).2

end KhovanovStudies.LasagnaBraid

end
