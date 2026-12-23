/-
Drawings of the two ends of a saddle with its insides in the disc.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.ArcsOnLink
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSquare

/-!
# Drawings of the ends of a saddle

A link that crosses a rim transversally is drawn with segments on either side.  If a chart carries
an inside of the saddle onto what this link, or another one with the same outside, has over the
disc, then the chords run inwards exactly where segments arrive from outside, the sides agree
with them, and the outer segments with that inside draw the link.

## Main definitions

* `FloerLinks.MorseFlat.IsRimDrawing`: a drawing split by a rim.
* `FloerLinks.MorseFlat.SquareInDisc.IsEndLink`: a link with an inside of the saddle over the
  disc and the outside of the drawn one.
* `FloerLinks.MorseFlat.SquareInDisc.surgered`: the outer segments with an inside.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.exists_fitsInside`: the sense of the chords.
* `FloerLinks.MorseFlat.SquareInDisc.draws_surgered`: the drawing.
* `FloerLinks.MorseFlat.SquareInDisc.agreeOutside_surgered`: the two insides agree outside.
-/

open Set FoamCat GlFoam
open FloerLinks.MovePlacement (Piece)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {L : Knot.Link 𝓘(ℝ, R3) R3 n} {L' : Knot.Link 𝓘(ℝ, R3) R3 m}
  {D : DrawnDiagram} {h G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {r : ℝ}

/-- A drawing of a link whose segments lie on one side of a rim that the projection crosses
transversally, with a chart that keeps disc and rim, all crossings being outside. -/
structure IsRimDrawing (D : DrawnDiagram) (L : Knot.Link 𝓘(ℝ, R3) R3 n)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (r : ℝ) : Prop where
  /-- It is a drawing. -/
  draws : Draws D L h
  /-- It has one colour. -/
  uncoloured : D.IsUncoloured
  /-- The crossings are apart. -/
  apart : CrossingsApart D
  /-- Segments lie on one side. -/
  fit : ∀ e, InDisc D (roundDisc 0 r) e ∨
    segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc 0 r) = ∅
  /-- Crossings are outside. -/
  quad : ∀ x, Disjoint (convexHull ℝ (corners D x)) (roundDisc 0 r)
  /-- The chart keeps the disc. -/
  keeps : ∀ p, (h p ∈ roundDisc 0 r ↔ p ∈ roundDisc 0 r) ∧
    (h p ∈ interior (roundDisc 0 r) ↔ p ∈ interior (roundDisc 0 r))
  /-- It fixes the rim. -/
  fix : EqOn h id (frontier (roundDisc 0 r))
  /-- The link crosses the rim transversally. -/
  transversal : ∀ i θ, planeProj (L i θ) ∈ frontier (roundDisc 0 r) →
    deriv (fun t => L i t 0 ^ 2 + L i t 1 ^ 2) θ ≠ 0

/-- A point at height nought. -/
def atHeightZero (p : ℝ × ℝ) : R3 := !₂[p.1, p.2, 0]

theorem planeProj_atHeightZero (p : ℝ × ℝ) :
    planeProj (atHeightZero p) = p ∧ atHeightZero p 2 = 0 := by
  simp [planeProj, atHeightZero]

/-- A point at height nought is that over its projection. -/
theorem eq_atHeightZero {x : R3} {p : ℝ × ℝ} (h : planeProj x = p) (hz : x 2 = 0) :
    x = atHeightZero p := by
  subst h
  ext k
  fin_cases k <;> simp [atHeightZero, planeProj, hz]

/-- The arc at height nought over the image of a segment. -/
def flatArc (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x y : ℝ × ℝ) (s : ℝ) : R3 :=
  atHeightZero (G (AffineMap.lineMap x y s))

theorem flatArc_one_sub (x y : ℝ × ℝ) : (fun s => flatArc G x y (1 - s)) = flatArc G y x :=
  funext fun s => by rw [flatArc, flatArc, AffineMap.lineMap_apply_one_sub]

theorem continuous_flatArc (x y : ℝ × ℝ) : Continuous (flatArc G x y) := by
  have hc : Continuous fun p : ℝ × ℝ => atHeightZero p := by
    unfold atHeightZero
    fun_prop
  exact hc.comp (G.continuous.comp AffineMap.lineMap_continuous)

theorem injective_flatArc {x y : ℝ × ℝ} (h : x ≠ y) : Function.Injective (flatArc G x y) :=
  fun _ _ he => AffineMap.lineMap_injective ℝ h (G.injective ((planeProj_atHeightZero _).1.symm.trans
    ((congrArg planeProj he).trans (planeProj_atHeightZero _).1)))

theorem lineMap_mem_segment {x y : ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap x y s ∈ segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

namespace IsRimDrawing

variable (hR : IsRimDrawing D L h r)
include hR

/-- A crossing segment is outside. -/
theorem crossing_outer (c : Fin D.numCrossings) :
    ¬InDisc D (roundDisc 0 r) (D.overEdge c) ∧ ¬InDisc D (roundDisc 0 r) (D.underEdge c) :=
  ⟨fun he => disjoint_left.1 (hR.quad c) (subset_convexHull ℝ _ (by simp [corners])) he.1,
    fun he => disjoint_left.1 (hR.quad c) (subset_convexHull ℝ _ (by simp [corners])) he.1⟩

/-- A segment with an end on the disc is plain. -/
theorem isPlain_of_end {e : Fin D.numEdges} {x : ℝ × ℝ} (hx : x ∈ roundDisc 0 r)
    (he : D.tail e = x ∨ D.head e = x) : D.IsPlain e := fun c =>
  ⟨fun hc => disjoint_left.1 (hR.quad c)
      (subset_convexHull ℝ _ (by rcases he with h | h <;> simp [corners, hc, ← h])) hx,
    fun hc => disjoint_left.1 (hR.quad c)
      (subset_convexHull ℝ _ (by rcases he with h | h <;> simp [corners, hc, ← h])) hx⟩

/-- An outer segment stays out of the interior, and the chart with it. -/
theorem chart_notMem {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc 0 r) e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (D.tail e) (D.head e) s ∉ interior (roundDisc 0 r) ∧
      h (AffineMap.lineMap (D.tail e) (D.head e) s) ∉ interior (roundDisc 0 r) := by
  have := fun hi => eq_empty_iff_forall_notMem.1 ((hR.fit e).resolve_left he) _
    ⟨lineMap_mem_segment hs, hi⟩
  exact ⟨this, fun hi => this ((hR.keeps _).2.1 hi)⟩

/-- An end on the disc of an outer segment is on the rim. -/
theorem end_mem_frontier {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc 0 r) e) {x : ℝ × ℝ}
    (hx : x ∈ roundDisc 0 r) (hend : D.tail e = x ∨ D.head e = x) :
    x ∈ frontier (roundDisc 0 r) := by
  rw [(isCompact_roundDisc 0 r).isClosed.frontier_eq]
  refine ⟨hx, ?_⟩
  rcases hend with rfl | rfl
  · simpa using (hR.chart_notMem he (left_mem_Icc.2 zero_le_one)).1
  · simpa using (hR.chart_notMem he (right_mem_Icc.2 zero_le_one)).1

/-- The outer segments with all crossings. -/
def outer : Piece {e // ¬InDisc D (roundDisc 0 r) e} (Fin D.numCrossings) :=
  Piece.ofDiagram D _ id Function.injective_id (fun c => (hR.crossing_outer c).1)
    (fun c => (hR.crossing_outer c).2) fun c _ _ => ⟨c, rfl⟩

theorem outside_outer : hR.outer.Outside (roundDisc 0 r) :=
  ⟨fun e => (hR.fit e.1).resolve_left e.2, fun c => eq_empty_iff_forall_notMem.2 fun _ hx =>
    disjoint_left.1 (hR.quad c) hx.1 (interior_subset hx.2)⟩

end IsRimDrawing

namespace SquareInDisc

variable (S : SquareInDisc) {b u : Bool}

/-- Over the disc the link is an inside of the saddle in the chart `G`; outside it is `L`, run
through in the same sense. -/
structure IsEndLink (L : Knot.Link 𝓘(ℝ, R3) R3 n) (L' : Knot.Link 𝓘(ℝ, R3) R3 m)
    (h G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (u : Bool) : Prop where
  /-- The chart is the old one outside. -/
  eqOn : EqOn G h (interior (roundDisc 0 S.r))ᶜ
  /-- It is the end of an isotopy. -/
  isotopy : ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = G p
  /-- The projection is regular. -/
  regular : ∃ P : Diagram.PlaneDiagram m, P.IsProjectionOf L'
  /-- The inside. -/
  inside : ∀ x, planeProj x ∈ roundDisc 0 S.r → (x ∈ L'.carrier ↔
    x 2 = 0 ∧ planeProj x ∈ G '' (S.chords ∪ if u then S.uprightSides else S.levelSides))
  /-- The outside. -/
  outside : ∀ x, planeProj x ∉ interior (roundDisc 0 S.r) → (x ∈ L'.carrier ↔ x ∈ L.carrier)
  /-- The sense outside. -/
  direction : ∀ i θ j η, planeProj (L i θ) ∉ interior (roundDisc 0 S.r) → L' j η = L i θ →
    ∃ a : ℝ, 0 < a ∧ deriv (L' j) η = a • deriv (L i) θ

/-- A segment outside arrives at a point of the rim. -/
def Arrives (D : DrawnDiagram) (j : Fin 4) : Prop :=
  ∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧ D.head e = S.rimPoint j

/-- The outer ends are the ends of the chords: those that run inwards where segments arrive and
the others where they leave. -/
structure FitsInside (D : DrawnDiagram) (b : Bool) : Prop where
  /-- Where a segment starts on the disc a chord arrives. -/
  tail_end : ∀ e, ¬InDisc D (roundDisc 0 S.r) e → D.tail e ∈ roundDisc 0 S.r →
    ∃ j, D.tail e = S.rimPoint j ∧ enters b j = false
  /-- Where a segment ends on the disc a chord starts. -/
  head_end : ∀ e, ¬InDisc D (roundDisc 0 S.r) e → D.head e ∈ roundDisc 0 S.r →
    ∃ j, D.head e = S.rimPoint j ∧ enters b j = true
  /-- Each point is taken. -/
  taken : ∀ j, ∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧
    if enters b j then D.head e = S.rimPoint j else D.tail e = S.rimPoint j

variable {S}

theorem IsEndLink.keeps (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r) (p : ℝ × ℝ) :
    (G p ∈ roundDisc 0 S.r ↔ p ∈ roundDisc 0 S.r) ∧
      (G p ∈ interior (roundDisc 0 S.r) ↔ p ∈ interior (roundDisc 0 S.r)) := by
  have hint : ∀ q ∈ interior (roundDisc 0 S.r), G q ∈ interior (roundDisc 0 S.r) := fun q hq =>
    by_contra fun hq' => by
      obtain ⟨q', he⟩ := h.surjective (G q)
      have hq'' : q' ∈ (interior (roundDisc 0 S.r))ᶜ := fun hi =>
        hq' (he ▸ (hR.keeps q').2.2 hi)
      exact hq'' ((G.injective ((hE.eqOn hq'').trans he)).symm ▸ hq)
  by_cases hp : p ∈ interior (roundDisc 0 S.r)
  · exact ⟨iff_of_true (interior_subset (hint p hp)) (interior_subset hp),
      iff_of_true (hint p hp) hp⟩
  · rw [hE.eqOn hp]
    exact hR.keeps p

theorem IsEndLink.chart_rim (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r)
    (j : Fin 4) : G (S.rimPoint j) = S.rimPoint j := by
  rw [hE.eqOn (S.rimPoint_notMem_interior j)]
  refine hR.fix ?_
  rw [(isCompact_roundDisc 0 S.r).isClosed.frontier_eq]
  exact ⟨S.point_mem_disc (j, true), S.rimPoint_notMem_interior j⟩

/-- The flat arc over a chord or side is on the link. -/
theorem IsEndLink.flatArc_mem (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r)
    {x y : ℝ × ℝ} (hxy : segment ℝ x y ⊆ S.chords ∪ if u then S.uprightSides else S.levelSides)
    (hx : x ∈ roundDisc 0 S.r) (hy : y ∈ roundDisc 0 S.r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flatArc G x y s ∈ L'.carrier := by
  obtain ⟨e₁, e₂⟩ := planeProj_atHeightZero (G (AffineMap.lineMap x y s))
  refine (hE.inside _ ?_).2 ⟨e₂, ?_⟩ <;> rw [flatArc, e₁]
  · exact (hE.keeps hR _).1.2
      ((strictConvex_roundDisc 0 S.r).convex.segment_subset hx hy (lineMap_mem_segment hs))
  · exact mem_image_of_mem _ (hxy (lineMap_mem_segment hs))

theorem chord_subset (j : Fin 4) {T : Set (ℝ × ℝ)} :
    segment ℝ (S.rimPoint j) (S.squareCorner j) ⊆ S.chords ∪ T := fun _ hx =>
  .inl (mem_iUnion.2 ⟨j, hx⟩)

theorem side_subset (u : Bool) (a : Fin 4) :
    segment ℝ (S.squareCorner a) (S.squareCorner (partner u a)) ⊆
      S.chords ∪ if u then S.uprightSides else S.levelSides := fun x hx => by
  refine .inr ((S.side_mem_iff x u).1 ?_)
  have key : ∀ u a, ∃ m, kindEnds (.inr (u, m)) = ((a, false), (partner u a, false)) ∨
      kindEnds (.inr (u, m)) = ((partner u a, false), (a, false)) := by decide
  obtain ⟨m, hm⟩ := key u a
  refine ⟨m, ?_⟩
  rcases hm with hm | hm <;> rw [kindSegment, hm]
  · exact hx
  · exact segment_symm ℝ (S.squareCorner a) _ ▸ hx

theorem partner_partner : ∀ u a, partner u (partner u a) = a := by decide

theorem partner_ne : ∀ u a, ((a, false) : Fin 4 × Bool) ≠ (partner u a, false) := by decide

/-- A point on a chord and on a side is the corner. -/
theorem eq_corner {j a : Fin 4} {x : ℝ × ℝ}
    (h₁ : x ∈ segment ℝ (S.rimPoint j) (S.squareCorner j))
    (h₂ : x ∈ segment ℝ (S.squareCorner a) (S.squareCorner (partner u a))) :
    x = S.squareCorner j := by
  refine S.eq_corner_of_mem_square (by rwa [S.kindSegment_chord]) ?_
  have hc : ∀ i, S.squareCorner i ∈ {p : ℝ × ℝ | |p.1| ≤ S.lam} := fun i =>
    (S.squareCorner_mem i).1.le
  have hconv : Convex ℝ {p : ℝ × ℝ | |p.1| ≤ S.lam} := by
    have : {p : ℝ × ℝ | |p.1| ≤ S.lam} = Prod.fst ⁻¹' Icc (-S.lam) S.lam :=
      Set.ext fun p => by simp [abs_le]
    rw [this]
    exact (convex_Icc _ _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  exact hconv.segment_subset (hc a) (hc _) h₂

/-- The arc of an outer segment runs forwards along the link. -/
theorem IsEndLink.outer_forward (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r)
    {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc 0 S.r) e) {i : Fin n} {w : ℝ → ℝ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwm : StrictMonoOn w (Icc 0 1))
    (hw : ∀ s ∈ Icc (0 : ℝ) 1,
      planeProj (L i (w s)) = h (AffineMap.lineMap (D.tail e) (D.head e) s)) :
    RunsForward L' (fun s => L i (w s)) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      planeProj (L i (w s)) = G (AffineMap.lineMap (D.tail e) (D.head e) s) ∧
        planeProj (L i (w s)) ∉ interior (roundDisc 0 S.r) := by
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, planeProj (L i (w s)) ∉ interior (roundDisc 0 S.r) :=
    fun s hs => by
      rw [hw s hs]
      exact (hR.chart_notMem he hs).2
  refine ⟨RunsForward.of_smul ⟨i, w, hwc, hwm, fun _ _ => rfl⟩
    (fun s hs t ht he' => AffineMap.lineMap_injective ℝ (D.tail_ne_head e) (h.injective
      ((hw s hs).symm.trans ((congrArg planeProj he').trans (hw t ht)))))
    (fun s hs => (hE.outside _ (hout s hs)).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
    ⟨1 / 2, by constructor <;> norm_num, fun l θ j η h₁ h₂ =>
      hE.direction l θ j η ?_ (h₂.trans h₁.symm)⟩,
    fun s hs => ⟨(hw s hs).trans (hE.eqOn (hR.chart_notMem he hs).1).symm, hout s hs⟩⟩
  rw [h₁]
  exact hout _ (by constructor <;> norm_num)

/-- Where a segment arrives the chord runs inwards, and where one leaves outwards. -/
theorem IsEndLink.chord_forward (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r)
    (j : Fin 4) {e : Fin D.numEdges} (he : ¬InDisc D (roundDisc 0 S.r) e) :
    (D.head e = S.rimPoint j →
      ¬RunsForward L' (flatArc G (S.squareCorner j) (S.rimPoint j))) ∧
    (D.tail e = S.rimPoint j →
      ¬RunsForward L' (flatArc G (S.rimPoint j) (S.squareCorner j))) := by
  obtain ⟨-, -, comp, w, hwe, -, -, -⟩ := hR.draws
  obtain ⟨hγ, hγp⟩ := hE.outer_forward hR he (hwe e).1 (hwe e).2.1 (hwe e).2.2
  set γ : ℝ → R3 := fun s => L (comp e) (w e s)
  have hγe : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ L.carrier ∧
      planeProj (γ s) = G (AffineMap.lineMap (D.tail e) (D.head e) s) := fun s hs =>
    ⟨mem_iUnion.2 ⟨_, _, rfl⟩, (hγp s hs).1⟩
  -- a common point is at the rim
  have hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ segment ℝ (S.rimPoint j) (S.squareCorner j),
      planeProj (γ s) = G q → q = S.rimPoint j := fun s hs q hq heq => by
    rw [(hγe s hs).2] at heq
    obtain rfl := G.injective heq
    refine (mem_of_mem_convexHull_of_notMem_interior (strictConvex_roundDisc 0 S.r)
      (insert_subset (S.point_mem_disc (j, true)) (singleton_subset_iff.2
        (S.point_mem_disc (j, false)))) (by rwa [convexHull_pair])
      (hR.chart_notMem he hs).1).elim id fun hc => ?_
    exact absurd (S.corner_mem_interior j) ((show _ = S.squareCorner j from hc) ▸
      (hR.chart_notMem he hs).1)
  have hsame : ∀ {t : ℝ} {q : ℝ × ℝ}, t ∈ Icc (0 : ℝ) 1 → q = S.rimPoint j →
      AffineMap.lineMap (D.tail e) (D.head e) t = q → γ t = atHeightZero (G q) := by
    intro t q ht hq heq
    have hp : planeProj (γ t) = G q := by rw [(hγe t ht).2, heq]
    refine eq_atHeightZero hp ((hE.inside _ ?_).1 ((hE.outside _ ?_).2 (hγe t ht).1)).1
    · rw [hp, hq, hE.chart_rim hR]
      exact S.point_mem_disc (j, true)
    · rw [hp, hq, hE.chart_rim hR]
      exact S.rimPoint_notMem_interior j
  have hne : S.rimPoint j ≠ S.squareCorner j :=
    S.point_injective.ne (a₁ := (j, true)) (a₂ := (j, false)) (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun hd hf => hγ.false_of_one hf ?_ fun s hs t ht heq => .inr ?_,
    fun hd hf => hγ.false_of_zero hf ?_ fun s hs t ht heq => .inr ?_⟩
  · simpa [flatArc] using hsame h1 rfl (by simp [hd])
  · have e' := hmeet s hs _ ((segment_symm ℝ _ _).subset (lineMap_mem_segment ht))
      (by rw [heq]; exact (planeProj_atHeightZero _).1)
    exact AffineMap.lineMap_injective ℝ hne.symm (e'.trans (AffineMap.lineMap_apply_one _ _).symm)
  · simpa [flatArc] using hsame h0 rfl (by simp [hd])
  · have e' := hmeet s hs _ (lineMap_mem_segment ht)
      (by rw [heq]; exact (planeProj_atHeightZero _).1)
    exact AffineMap.lineMap_injective ℝ hne (e'.trans (AffineMap.lineMap_apply_zero _ _).symm)

/-- At each point of the rim a segment arrives and the chord runs inwards, or neither. -/
theorem IsEndLink.rim_sense (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r)
    (j : Fin 4) :
    (S.Arrives D j ↔ RunsForward L' (flatArc G (S.rimPoint j) (S.squareCorner j))) ∧
    (S.Arrives D j ↔ ¬RunsForward L' (flatArc G (S.squareCorner j) (S.rimPoint j))) ∧
    (¬S.Arrives D j ↔ ∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧ D.tail e = S.rimPoint j) := by
  have hne : S.rimPoint j ≠ S.squareCorner j :=
    S.point_injective.ne (a₁ := (j, true)) (a₂ := (j, false)) (by simp)
  have hor := runsForward_or (L := L') (continuous_flatArc (G := G) _ _).continuousOn
    (injective_flatArc hne).injOn fun s hs => hE.flatArc_mem hR (chord_subset j)
      (S.point_mem_disc (j, true)) (S.point_mem_disc (j, false)) hs
  rw [flatArc_one_sub] at hor
  -- some segment ends there
  have hP : S.rimPoint j ∈ frontier (roundDisc 0 S.r) := by
    rw [(isCompact_roundDisc 0 S.r).isClosed.frontier_eq]
    exact ⟨S.point_mem_disc (j, true), S.rimPoint_notMem_interior j⟩
  obtain ⟨e₁, e₂⟩ := planeProj_atHeightZero (S.rimPoint j)
  have hx : atHeightZero (S.rimPoint j) ∈ L.carrier :=
    (hE.outside _ (by rw [e₁]; exact S.rimPoint_notMem_interior j)).1 <|
      (hE.inside _ (by rw [e₁]; exact S.point_mem_disc (j, true))).2
        ⟨e₂, _, chord_subset j (left_mem_segment ℝ _ _), by rw [e₁, hE.chart_rim hR]⟩
  obtain ⟨e, he, hend⟩ := exists_outer_at S.r_pos hR.draws hR.fit hR.keeps hR.transversal hP hx
    (by rw [e₁, hR.fix hP]; rfl)
  have a1 : S.Arrives D j → RunsForward L' (flatArc G (S.rimPoint j) (S.squareCorner j)) :=
    fun ⟨e, he, hd⟩ => hor.resolve_right ((hE.chord_forward hR j he).1 hd)
  have a2 : ¬S.Arrives D j → ∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧ D.tail e = S.rimPoint j :=
    fun hn => ⟨e, he, hend.resolve_right fun hd => hn ⟨e, he, hd⟩⟩
  have a3 : (∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧ D.tail e = S.rimPoint j) →
      ¬RunsForward L' (flatArc G (S.rimPoint j) (S.squareCorner j)) := fun ⟨e, he, hd⟩ =>
    (hE.chord_forward hR j he).2 hd
  refine ⟨⟨a1, fun hf => by_contra fun hn => a3 (a2 hn) hf⟩,
    ⟨fun ⟨e, he, hd⟩ => (hE.chord_forward hR j he).1 hd,
      fun hf => by_contra fun hn => a3 (a2 hn) (hor.resolve_right hf)⟩,
    a2, fun hl hA => a3 hl (a1 hA)⟩

/-- A side runs forwards from a corner where the chord arrives. -/
theorem IsEndLink.side_sense (hE : S.IsEndLink L L' h G u) (hR : IsRimDrawing D L h S.r)
    (a : Fin 4) : (S.Arrives D a ↔ ¬S.Arrives D (partner u a)) ∧
    (S.Arrives D a →
      RunsForward L' (flatArc G (S.squareCorner a) (S.squareCorner (partner u a)))) := by
  have hfwd : ∀ a, RunsForward L' (flatArc G (S.squareCorner a) (S.squareCorner (partner u a))) →
      S.Arrives D a ∧ ¬S.Arrives D (partner u a) := by
    intro a hf
    have hne : S.squareCorner a ≠ S.squareCorner (partner u a) :=
      S.point_injective.ne (partner_ne u a)
    constructor
    · refine (hE.rim_sense hR a).2.1.2 fun hc => hc.false_of_zero hf (by simp [flatArc])
        fun s hs t ht heq => .inr ?_
      have hq := G.injective ((planeProj_atHeightZero _).1.symm.trans
        ((congrArg planeProj heq).trans (planeProj_atHeightZero _).1))
      have hc' := eq_corner (j := a) ((segment_symm ℝ _ _).subset (lineMap_mem_segment hs))
        (hq ▸ lineMap_mem_segment ht)
      exact AffineMap.lineMap_injective ℝ hne
        ((hq.symm.trans hc').trans (AffineMap.lineMap_apply_zero _ _).symm)
    · intro hA
      refine ((hE.rim_sense hR _).1.1 hA).false_of_one hf (by simp [flatArc])
        fun s hs t ht heq => .inr ?_
      have hq := G.injective ((planeProj_atHeightZero _).1.symm.trans
        ((congrArg planeProj heq).trans (planeProj_atHeightZero _).1))
      have hc' := eq_corner (j := partner u a) (lineMap_mem_segment hs)
        (hq ▸ lineMap_mem_segment ht)
      exact AffineMap.lineMap_injective ℝ hne
        ((hq.symm.trans hc').trans (AffineMap.lineMap_apply_one _ _).symm)
  have hor := runsForward_or (L := L')
    (continuous_flatArc (G := G) (S.squareCorner a) (S.squareCorner (partner u a))).continuousOn
    (injective_flatArc (x := S.squareCorner a) (y := S.squareCorner (partner u a))
      (S.point_injective.ne (partner_ne u a))).injOn
    fun s hs => hE.flatArc_mem hR (side_subset u a) (S.point_mem_disc (a, false))
      (S.point_mem_disc (partner u a, false)) hs
  rw [flatArc_one_sub] at hor
  have hback : RunsForward L' (flatArc G (S.squareCorner (partner u a)) (S.squareCorner a)) →
      S.Arrives D (partner u a) ∧ ¬S.Arrives D a := fun hf => by
    have := hfwd (partner u a) (by rwa [partner_partner])
    rwa [partner_partner] at this
  refine ⟨⟨fun hA => ?_, fun hn => ?_⟩, fun hA => hor.resolve_right fun hf => (hback hf).2 hA⟩
  · exact (hfwd a (hor.resolve_right fun hf => (hback hf).2 hA)).2
  · exact (hfwd a (hor.resolve_right fun hf => hn (hback hf).1)).1

/-- **The sense of the chords.**  The two ends of a saddle make the chords alternate. -/
theorem exists_fitsInside {m' : ℕ} {L'' : Knot.Link 𝓘(ℝ, R3) R3 m'}
    {G' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hR : IsRimDrawing D L h S.r)
    (h₀ : S.IsEndLink L L' h G false) (h₁ : S.IsEndLink L L'' h G' true) :
    ∃ b, S.FitsInside D b := by
  classical
  refine ⟨decide (S.Arrives D 0), ?_⟩
  have hA : ∀ j, enters (decide (S.Arrives D 0)) j = true ↔ S.Arrives D j := fun j => by
    have e₁ := (h₀.side_sense hR 0).1
    have e₂ := (h₁.side_sense hR 0).1
    have e₃ := (h₁.side_sense hR 1).1
    simp only [partner, if_true, Bool.false_eq_true, if_false, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e₁ e₂ e₃
    fin_cases j <;> simp [enters] <;> tauto
  have hends : ∀ e, ¬InDisc D (roundDisc 0 S.r) e → ∀ x ∈ roundDisc 0 S.r,
      (D.tail e = x ∨ D.head e = x) → ∃ j, x = S.rimPoint j := by
    intro e he x hx hend
    have hfr := hR.end_mem_frontier he hx hend
    obtain ⟨-, -, comp, w, hwe, -, -, -⟩ := hR.draws
    obtain ⟨-, hγp⟩ := h₀.outer_forward hR he (hwe e).1 (hwe e).2.1 (hwe e).2.2
    set γ : ℝ → R3 := fun s => L (comp e) (w e s)
    have hγe : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ L.carrier ∧
        planeProj (γ s) = G (AffineMap.lineMap (D.tail e) (D.head e) s) := fun s hs =>
      ⟨mem_iUnion.2 ⟨_, _, rfl⟩, (hγp s hs).1⟩
    obtain ⟨s, hs, hsx⟩ : ∃ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (D.tail e) (D.head e) s = x := by
      rcases hend with rfl | rfl
      exacts [⟨0, by norm_num, AffineMap.lineMap_apply_zero _ _⟩,
        ⟨1, by norm_num, AffineMap.lineMap_apply_one _ _⟩]
    have hp : planeProj (γ s) = G x := by rw [(hγe s hs).2, hsx]
    have hxi : x ∉ interior (roundDisc 0 S.r) := hfr.2
    obtain ⟨-, q, hq, hqe⟩ := (h₀.inside (γ s) (by rw [hp]; exact (h₀.keeps hR _).1.2 hx)).1
      ((h₀.outside _ (by rw [hp]; exact fun hi => hxi ((h₀.keeps hR _).2.1 hi))).2 (hγe s hs).1)
    rw [hp] at hqe
    obtain rfl := G.injective hqe
    have hq' : q ∈ S.chords := hq.resolve_right fun hq' => hxi (by
      obtain ⟨h₁', h₂'⟩ : |q.1| ≤ S.lam ∧ |q.2| ≤ S.lam := ⟨hq'.1, hq'.2.le⟩
      obtain ⟨-, -, -, -, h5, -⟩ := S.bounds
      refine lt_mem_interior ?_
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
      nlinarith [sq_le_sq.2 (h₁'.trans (le_abs_self _)), sq_le_sq.2 (h₂'.trans (le_abs_self _)),
        S.lam_pos])
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
    refine ⟨j, (mem_of_mem_convexHull_of_notMem_interior (strictConvex_roundDisc 0 S.r)
      (insert_subset (S.point_mem_disc (j, true)) (singleton_subset_iff.2
        (S.point_mem_disc (j, false)))) (by rwa [convexHull_pair]) hxi).elim id fun hc => ?_⟩
    exact absurd (S.corner_mem_interior j) ((show _ = S.squareCorner j from hc) ▸ hxi)
  refine ⟨fun e he hx => ?_, fun e he hx => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := hends e he _ hx (.inl rfl)
    exact ⟨j, hj, Bool.eq_false_iff.2 fun ht =>
      (h₀.rim_sense hR j).2.2.2 ⟨e, he, hj⟩ ((hA j).1 ht)⟩
  · obtain ⟨j, hj⟩ := hends e he _ hx (.inr rfl)
    exact ⟨j, hj, (hA j).2 ⟨e, he, hj⟩⟩
  · split_ifs with ht
    · exact (hA j).1 ht
    · exact (h₀.rim_sense hR j).2.2.1 fun h' => ht ((hA j).2 h')

variable (hR : IsRimDrawing D L h S.r) (hF : S.FitsInside D b)
include hF

theorem meetsProperly (u : Bool) :
    hR.outer.MeetsProperly (S.inside b u) (roundDisc 0 S.r) := by
  intro x hx hint
  obtain ⟨i, rfl⟩ : ∃ i, S.point i = x := by
    rcases hx with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact ⟨_, rfl⟩
  have hi : i.2 = true := by
    by_contra hn
    exact hint ((S.point_mem_interior_iff i).2 (Bool.eq_false_iff.2 hn))
  obtain ⟨j, a⟩ := i
  obtain rfl : a = true := hi
  refine ⟨fun e he => ?_, fun c hc => absurd (S.point_mem_disc (j, true))
    (disjoint_left.1 (hR.quad c) hc)⟩
  obtain ⟨e₀, -, he₀⟩ := hF.taken j
  have hend : D.tail e₀ = S.rimPoint j ∨ D.head e₀ = S.rimPoint j := by
    split_ifs at he₀
    exacts [.inr he₀, .inl he₀]
  by_cases hee : e.1 = e₀
  · show S.rimPoint j ∈ ({D.tail e.1, D.head e.1} : Set (ℝ × ℝ))
    rw [hee]
    rcases hend with k | k <;> simp [k]
  · exact (D.meet e.1 e₀ hee (fun c =>
      ⟨fun hc => ((hR.isPlain_of_end (S.point_mem_disc (j, true)) hend) c).2 hc.2,
        fun hc => ((hR.isPlain_of_end (S.point_mem_disc (j, true)) hend) c).1 hc.1⟩)
      ⟨he, by rcases hend with k | k <;> rw [show S.point (j, true) = S.rimPoint j from rfl, ← k]
                <;> first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _⟩).1

/-- The outer segments with an inside. -/
def surgeredPiece (u : Bool) :
    Piece ({e // ¬InDisc D (roundDisc 0 S.r) e} ⊕ (Fin 4 ⊕ Fin 2))
      (Fin D.numCrossings ⊕ Empty) :=
  hR.outer.glue (S.inside b u) (strictConvex_roundDisc 0 S.r) hR.outside_outer
    (S.inside_inside b u) (meetsProperly hR hF u)
    (fun e e' he => by
      obtain ⟨j, hj, hf⟩ := hF.tail_end e.1 e.2 ((show D.tail e.1 = _ from he) ▸ S.point_mem_disc _)
      have h' := S.point_injective (a₁ := (j, true)) (hj.symm.trans he)
      rcases e' with k | k <;> simp [tailIndex] at h'
      exact absurd (h'.2.symm.trans (h'.1 ▸ hf)) (by simp))
    fun e e' he => by
      obtain ⟨j, hj, hf⟩ := hF.head_end e.1 e.2 ((show D.head e.1 = _ from he) ▸ S.point_mem_disc _)
      have h' := S.point_injective (a₁ := (j, true)) (hj.symm.trans he)
      rcases e' with k | k <;> simp [headIndex] at h'
      exact absurd ((h'.1 ▸ hf).symm.trans h'.2) (by simp)

theorem isClosed_surgeredPiece (u : Bool) : (surgeredPiece hR hF u).IsClosed := by
  have hnext : ∀ u b (e : Fin 4 ⊕ Fin 2), (headIndex b u e).2 = false →
      ∃ e', tailIndex b e' = headIndex b u e := by decide
  have hprev : ∀ u b (e : Fin 4 ⊕ Fin 2), (tailIndex b e).2 = false →
      ∃ e', headIndex b u e' = tailIndex b e := by decide
  have hchord : ∀ u b j (e : Fin 4 ⊕ Fin 2),
      (headIndex b u e = (j, true) → enters b j = false) ∧
        (tailIndex b e = (j, true) → enters b j = true) := by decide
  constructor <;> rintro (⟨e, he⟩ | e)
  · obtain ⟨f, hf, -⟩ := D.existsUnique_next e
    by_cases hfi : InDisc D (roundDisc 0 S.r) f
    · obtain ⟨j, hj, hent⟩ := hF.head_end e he (hf ▸ hfi.1)
      refine ⟨.inr (.inl j), ?_⟩
      show S.point (tailIndex b (.inl j)) = D.head e
      simp [tailIndex, hent, point, hj]
    · exact ⟨.inl ⟨f, hfi⟩, hf⟩
  · rcases hx : headIndex b u e with ⟨j, _ | _⟩
    · obtain ⟨e', he'⟩ := hnext u b e (by rw [hx])
      exact ⟨.inr e', congrArg S.point he'⟩
    · obtain ⟨f, hf, hk⟩ := hF.taken j
      rw [(hchord u b j e).1 hx] at hk
      exact ⟨.inl ⟨f, hf⟩, hk.trans (congrArg S.point hx).symm⟩
  · obtain ⟨f, hf, -⟩ := D.existsUnique_prev e
    by_cases hfi : InDisc D (roundDisc 0 S.r) f
    · obtain ⟨j, hj, hent⟩ := hF.tail_end e he (hf ▸ hfi.2)
      refine ⟨.inr (.inl j), ?_⟩
      show S.point (headIndex b u (.inl j)) = D.tail e
      simp [headIndex, hent, point, hj]
    · exact ⟨.inl ⟨f, hfi⟩, hf⟩
  · rcases hx : tailIndex b e with ⟨j, _ | _⟩
    · obtain ⟨e', he'⟩ := hprev u b e (by rw [hx])
      exact ⟨.inr e', congrArg S.point he'⟩
    · obtain ⟨f, hf, hk⟩ := hF.taken j
      rw [(hchord u b j e).2 hx] at hk
      exact ⟨.inl ⟨f, hf⟩, hk.trans (congrArg S.point hx).symm⟩

/-- The number of a segment of the surgered diagram. -/
def segmentNumber (D : DrawnDiagram) (r : ℝ) :
    ({e // ¬InDisc D (roundDisc 0 r) e} ⊕ (Fin 4 ⊕ Fin 2)) ≃
      Fin (Nat.card ({e // ¬InDisc D (roundDisc 0 r) e} ⊕ (Fin 4 ⊕ Fin 2))) :=
  Finite.equivFin _

/-- **The diagram with an inside of the saddle.** -/
def surgered (u : Bool) : DrawnDiagram :=
  (surgeredPiece hR hF u).toDiagram (isClosed_surgeredPiece hR hF u) (segmentNumber D S.r)
    (Equiv.sumEmpty _ _)

theorem isUncoloured_surgered (u : Bool) : (surgered hR hF u).IsUncoloured := fun _ => rfl

theorem numCrossings_surgered (u : Bool) : (surgered hR hF u).numCrossings = D.numCrossings := rfl

/-- The segments outside of the surgered diagram are the outer ones, those in the disc the
inside. -/
theorem inDisc_surgered (u : Bool)
    (x : {e // ¬InDisc D (roundDisc 0 S.r) e} ⊕ (Fin 4 ⊕ Fin 2)) :
    InDisc (surgered hR hF u) (roundDisc 0 S.r) (segmentNumber D S.r x) ↔ x.isRight = true := by
  show (surgeredPiece hR hF u).tail ((segmentNumber D S.r).symm (segmentNumber D S.r x)) ∈ _ ∧
    (surgeredPiece hR hF u).head ((segmentNumber D S.r).symm (segmentNumber D S.r x)) ∈ _ ↔ _
  rw [Equiv.symm_apply_apply]
  rcases x with e | e
  · exact iff_of_false e.2 (by simp)
  · exact iff_of_true ⟨S.point_mem_disc _, S.point_mem_disc _⟩ rfl

theorem discSegments_surgered (u : Bool) :
    discSegments (surgered hR hF u) (roundDisc 0 S.r) =
      range fun e => ((S.inside b u).tail e, (S.inside b u).head e) := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨y, rfl⟩ := (segmentNumber D S.r).surjective e
    obtain ⟨z, rfl⟩ : ∃ z, y = .inr z := by
      rcases y with y | y
      exacts [absurd ((inDisc_surgered hR hF u _).1 he) (by simp), ⟨y, rfl⟩]
    refine ⟨z, ?_⟩
    simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue]
  · rintro ⟨z, rfl⟩
    refine ⟨segmentNumber D S.r (.inr z), (inDisc_surgered hR hF u _).2 rfl, ?_⟩
    simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue]

theorem outerSegments_surgered (u : Bool) :
    {x | ∃ e, ¬InDisc (surgered hR hF u) (roundDisc 0 S.r) e ∧
      x = ((surgered hR hF u).tail e, (surgered hR hF u).head e)} =
      {x | ∃ e, ¬InDisc D (roundDisc 0 S.r) e ∧ x = (D.tail e, D.head e)} := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨y, rfl⟩ := (segmentNumber D S.r).surjective e
    rcases y with y | y
    · refine ⟨y.1, y.2, ?_⟩
      simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
        Piece.ofDiagram]
    · exact absurd ((inDisc_surgered hR hF u _).2 rfl) he
  · rintro ⟨e, he, rfl⟩
    refine ⟨segmentNumber D S.r (.inl ⟨e, he⟩),
      fun hc => absurd ((inDisc_surgered hR hF u _).1 hc) (by simp), ?_⟩
    simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
      Piece.ofDiagram]

/-- The corners of the crossings are unchanged. -/
theorem ends_crossing_surgered (u : Bool) (c : Fin D.numCrossings) :
    (surgered hR hF u).tail ((surgered hR hF u).overEdge c) = D.tail (D.overEdge c) ∧
    (surgered hR hF u).head ((surgered hR hF u).overEdge c) = D.head (D.overEdge c) ∧
    (surgered hR hF u).tail ((surgered hR hF u).underEdge c) = D.tail (D.underEdge c) ∧
    (surgered hR hF u).head ((surgered hR hF u).underEdge c) = D.head (D.underEdge c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
      Piece.ofDiagram, Equiv.sumEmpty]

theorem crossingsApart_surgered (u : Bool) : CrossingsApart (surgered hR hF u) := by
  intro e e' he
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x, rfl⟩ := (segmentNumber D S.r).surjective e
  obtain ⟨y, rfl⟩ := (segmentNumber D S.r).surjective e'
  have plain : ∀ z, ¬(surgered hR hF u).IsPlain (segmentNumber D S.r z) →
      ∃ a, z = .inl a ∧ ¬D.IsPlain a.1 := by
    intro z hz
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hz
    obtain ⟨c, hc⟩ := hz
    rcases hc with hc | hc
    · refine ⟨⟨_, (hR.crossing_outer c).1⟩, ((segmentNumber D S.r).injective ?_).symm,
        fun hp => (hp c).1 rfl⟩
      exact (congrArg _ rfl).trans hc
    · refine ⟨⟨_, (hR.crossing_outer c).2⟩, ((segmentNumber D S.r).injective ?_).symm,
        fun hp => (hp c).2 rfl⟩
      exact (congrArg _ rfl).trans hc
  obtain ⟨a, rfl, ha⟩ := plain x hcon.1
  obtain ⟨a', rfl, ha'⟩ := plain y hcon.2
  simp [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
    Piece.ofDiagram] at he
  exact (hR.apart a.1 a'.1 he).elim ha ha'

/-- **The two insides agree outside.** -/
theorem agreeOutside_surgered :
    AgreeOutside (surgered hR hF false) (surgered hR hF true) (roundDisc 0 S.r)
      (surgered hR hF false).numCrossings := by
  have hfit : ∀ u, FitsDisc (surgered hR hF u) (roundDisc 0 S.r) D.numCrossings := fun u => by
    refine ⟨le_rfl, fun e => ?_, fun c _ => ?_, fun c hc => absurd c.isLt hc.not_gt⟩
    · obtain ⟨x, rfl⟩ := (segmentNumber D S.r).surjective e
      rcases x with x | x
      · right
        simpa [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
          Piece.ofDiagram] using (hR.fit x.1).resolve_left x.2
      · exact .inl ((inDisc_surgered hR hF u _).2 rfl)
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_crossing_surgered hR hF u c
      refine eq_empty_iff_forall_notMem.2 fun p hp => disjoint_left.1 (hR.quad c) ?_
        (interior_subset hp.2)
      simpa [corners, e₁, e₂, e₃, e₄] using hp.1
  refine ⟨strictConvex_roundDisc 0 S.r, isCompact_roundDisc 0 S.r,
    ⟨_, lt_mem_interior (x := (0, 0)) (by simpa using pow_pos S.r_pos 2)⟩,
    isUncoloured_surgered hR hF _, isUncoloured_surgered hR hF _, hfit false, hfit true,
    (outerSegments_surgered hR hF false).trans (outerSegments_surgered hR hF true).symm,
    fun c c' hc _ => ?_⟩
  obtain rfl : c = c' := Fin.ext hc
  obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_crossing_surgered hR hF false c
  obtain ⟨f₁, f₂, f₃, f₄⟩ := ends_crossing_surgered hR hF true c
  exact ⟨e₁.trans f₁.symm, e₂.trans f₂.symm, e₃.trans f₃.symm, e₄.trans f₄.symm⟩

/-- **The drawing of an end.** -/
theorem draws_surgered (hE : S.IsEndLink L L' h G u) : Draws (surgered hR hF u) L' G := by
  obtain ⟨-, -, comp₀, w₀, hw₀, hjoin, hcov, hover⟩ := hR.draws
  let J := {e // ¬InDisc D (roundDisc 0 S.r) e} ⊕ (Fin 4 ⊕ Fin 2)
  let P := surgeredPiece hR hF u
  -- the arcs over the segments
  let arc : J → ℝ → R3 := Sum.elim (fun e s => L (comp₀ e.1) (w₀ e.1 s))
    fun e => flatArc G ((S.inside b u).tail e) ((S.inside b u).head e)
  have harr : ∀ j, enters b j = true ↔ S.Arrives D j := fun j => by
    constructor
    · intro ht
      obtain ⟨e, he, hk⟩ := hF.taken j
      rw [if_pos ht] at hk
      exact ⟨e, he, hk⟩
    · rintro ⟨e, he, hk⟩
      obtain ⟨j', hj, ht⟩ := hF.head_end e he (hk ▸ S.point_mem_disc (j, true))
      obtain rfl : j' = j := congrArg Prod.fst
        (S.point_injective (a₁ := (j', true)) (a₂ := (j, true)) (hj.symm.trans hk))
      exact ht
  have hproj : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1,
      planeProj (arc x s) = G (AffineMap.lineMap (P.tail x) (P.head x) s) := by
    rintro (⟨e, he⟩ | e) s hs
    · exact ((hw₀ e).2.2 s hs).trans (hE.eqOn (hR.chart_notMem he hs).1).symm
    · exact (planeProj_atHeightZero _).1
  have hrun : ∀ x, RunsForward L' (arc x) := by
    rintro (⟨e, he⟩ | j | k)
    · exact (hE.outer_forward hR he (hw₀ e).1 (hw₀ e).2.1 (hw₀ e).2.2).1
    · obtain ⟨s₁, s₂, -⟩ := hE.rim_sense hR j
      show RunsForward L' (flatArc G (S.point (tailIndex b (.inl j)))
        (S.point (headIndex b u (.inl j))))
      rcases hj : enters b j
      · simpa [tailIndex, headIndex, hj, point] using not_not.1 (mt s₂.2 fun hA => by
          rw [(harr j).2 hA] at hj; cases hj)
      · simpa [tailIndex, headIndex, hj, point] using s₁.1 ((harr j).1 hj)
    · have : ∀ b k, enters b (source b k) = true := by decide
      exact (hE.side_sense hR (source b k)).2 ((harr _).1 (this b k))
  have hflat : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, planeProj (arc x s) ∈ roundDisc 0 S.r →
      arc x s 2 = 0 := by
    rintro (⟨e, he⟩ | e) s hs hp
    · refine ((hE.inside _ hp).1 ((hE.outside _ ?_).2 (mem_iUnion.2 ⟨_, _, rfl⟩))).1
      show planeProj (L (comp₀ e) (w₀ e s)) ∉ _
      rw [(hw₀ e).2.2 s hs]
      exact (hR.chart_notMem he hs).2
    · exact (planeProj_atHeightZero _).2
  choose comp w hwc hwm hw using hrun
  refine ⟨hE.isotopy, hE.regular, fun e => comp ((segmentNumber D S.r).symm e),
    fun e => w ((segmentNumber D S.r).symm e), fun e => ⟨hwc _, hwm _, fun s hs => ?_⟩,
    fun e e' he => ?_, fun i θ => ?_, fun c s hs s' hs' he => ?_⟩
  · rw [hw _ s hs, hproj _ s hs]
    rfl
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    show L' _ (w _ 0) = L' _ (w _ 1)
    rw [hw _ 0 h0, hw _ 1 h1]
    replace he : P.tail ((segmentNumber D S.r).symm e') = P.head ((segmentNumber D S.r).symm e) := he
    generalize (segmentNumber D S.r).symm e' = y at he ⊢
    generalize (segmentNumber D S.r).symm e = x at he ⊢
    have hp : planeProj (arc y 0) = planeProj (arc x 1) := by
      rw [hproj _ 0 h0, hproj _ 1 h1, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, he]
    by_cases hin : planeProj (arc x 1) ∈ roundDisc 0 S.r
    · exact (eq_atHeightZero hp (hflat _ _ h0 (hp ▸ hin))).trans
        (eq_atHeightZero rfl (hflat _ _ h1 hin)).symm
    have hout : ∀ {z : J} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → planeProj (arc z t) ∉ roundDisc 0 S.r →
        ∃ a, z = .inl a := by
      rintro (a | a) t ht hn
      · exact ⟨a, rfl⟩
      · refine absurd ?_ hn
        rw [hproj _ t ht]
        exact (hE.keeps hR _).1.2 ((strictConvex_roundDisc 0 S.r).convex.segment_subset
          (S.point_mem_disc _) (S.point_mem_disc _) (lineMap_mem_segment ht))
    obtain ⟨a, rfl⟩ := hout h1 hin
    obtain ⟨a', rfl⟩ := hout h0 (hp ▸ hin)
    exact hjoin a.1 a'.1 he
  · have hmem : L' i θ ∈ L'.carrier := mem_iUnion.2 ⟨i, θ, rfl⟩
    suffices ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, arc x s = L' i θ by
      obtain ⟨x, s, hs, hx⟩ := this
      refine ⟨segmentNumber D S.r x, s, hs, ?_⟩
      show L' i θ = L' (comp ((segmentNumber D S.r).symm (segmentNumber D S.r x)))
        (w ((segmentNumber D S.r).symm (segmentNumber D S.r x)) s)
      rw [Equiv.symm_apply_apply, hw _ s hs, hx]
    by_cases hin : planeProj (L' i θ) ∈ roundDisc 0 S.r
    · obtain ⟨hz, q, hq, hqe⟩ := (hE.inside _ hin).1 hmem
      rw [← S.support_inside b u] at hq
      obtain ⟨e, hq⟩ := mem_iUnion.1 hq
      rw [segment_eq_image_lineMap] at hq
      obtain ⟨s, hs, rfl⟩ := hq
      exact ⟨.inr e, s, hs, (eq_atHeightZero hqe.symm hz).symm⟩
    · obtain ⟨l, η, hl⟩ := mem_iUnion.1
        ((hE.outside _ fun hi => hin (interior_subset hi)).1 hmem)
      obtain ⟨e, s, hs, he⟩ := hcov l η
      rw [hl] at he
      refine ⟨.inl ⟨e, fun hd => hin ?_⟩, s, hs, he.symm⟩
      rw [he, (hw₀ e).2.2 s hs]
      exact (hR.keeps _).1.2 ((strictConvex_roundDisc 0 S.r).convex.segment_subset hd.1 hd.2
        (lineMap_mem_segment hs))
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_crossing_surgered hR hF u c
    rw [e₁, e₂, e₃, e₄] at he
    show L' _ (w _ s') 2 < L' _ (w _ s) 2
    rw [hw _ s' hs', hw _ s hs]
    simpa [surgered, Piece.toDiagram, surgeredPiece, Piece.glue, IsRimDrawing.outer,
      Piece.ofDiagram, Equiv.sumEmpty, arc] using hover c s hs s' hs' he

end SquareInDisc

end FloerLinks.MorseFlat

end
