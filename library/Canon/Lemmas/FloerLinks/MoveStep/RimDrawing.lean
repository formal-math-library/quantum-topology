/-
Diagrams of segments of the two sides of a move that fit its round disc.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps
import Canon.Lemmas.FloerLinks.MoveStep.RimPolygon
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FloerLinks.Picture.RimChart
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Drawings at the rim

The polygons at the rim are drawn as two diagrams of segments that agree outside the disc of the
move, the segments in the disc being those along the arcs.  Two charts that agree outside the disc
place them on the two links.

## Main definitions

* `FloerLinks.MoveStep.IsArcEdge`: the edges along the arcs.

## Main results

* `FloerLinks.MoveStep.exists_agreeOutside_renumber`: crossings numbered outer ones first and
  alike in two diagrams.
* `FloerLinks.MoveStep.IsRimPolygon.exists_charts`: the two charts.
* `FloerLinks.MoveStep.IsRimPolygon.exists_numbering`: the two diagrams.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

open Diagram (SameParam PlaneDiagram polygonAngle vertProj polygonLoop polygonPoint)
open FloerLinks.Picture (polygonShadows shadowCurves IsTight IsOverlap IsDrawable angleOf
  toPlane step nextEdge)
open FloerLinks.Picture.IsDrawable (IsCrossingPair edgeAt)

namespace FloerLinks.MoveStep

/-! ### The disc -/

/-- The disc about a point in pairs of coordinates. -/
theorem toPlane_mem_roundDisc {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    (toPlane x ∈ roundDisc (toPlane c) r ↔ dist x c ≤ r) ∧
      (toPlane x ∈ interior (roundDisc (toPlane c) r) ↔ dist x c < r) := by
  have h : MorseFlat.discFun (toPlane c) r (toPlane x) = dist x c ^ 2 - r ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [MorseFlat.discFun, show ∀ y, toPlane y = (y 0, y 1) from fun _ => rfl, sq_abs]
  rw [MorseFlat.mem_roundDisc_iff_discFun, MorseFlat.mem_interior_iff_discFun hr.ne', h,
    sub_nonpos, sub_neg, pow_le_pow_iff_left₀ dist_nonneg hr.le two_ne_zero,
    pow_lt_pow_iff_left₀ dist_nonneg hr.le two_ne_zero]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A point of the rim, in pairs of coordinates. -/
theorem exists_toPlane_of_mem_frontier {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {z : ℝ × ℝ} (hz : z ∈ frontier (roundDisc (toPlane c) r)) :
    ∃ x, toPlane x = z ∧ dist x c = r := by
  refine ⟨!₂[z.1, z.2], rfl, ?_⟩
  have h := toPlane_mem_roundDisc (c := c) (x := !₂[z.1, z.2]) hr
  rw [show toPlane (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) = z from rfl] at h
  rw [(isCompact_roundDisc _ _).isClosed.frontier_eq, mem_sdiff, h.1, h.2, not_lt] at hz
  exact le_antisymm hz.1 hz.2

/-! ### Numbering -/

/-- A renumbered diagram is drawn like the diagram. -/
theorem draws_renumber {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) (σ : Equiv.Perm (Fin D.numCrossings)) :
    Draws (renumber D σ) L h := by
  obtain ⟨h1, h2, comp, u, h3, h4, h5, h6⟩ := hD
  exact ⟨h1, h2, comp, u, h3, h4, h5, fun c => h6 (σ.symm c)⟩

/-- A renumbered diagram has its crossings apart like the diagram. -/
theorem crossingsApart_renumber {D : DrawnDiagram} (hD : CrossingsApart D)
    (σ : Equiv.Perm (Fin D.numCrossings)) : CrossingsApart (renumber D σ) := fun e e' he =>
  (hD e e' he).imp (isPlain_renumber D σ e).2 (isPlain_renumber D σ e').2

/-- The four ends of a crossing, in their roles. -/
def crossingEnds (D : DrawnDiagram) (c : Fin D.numCrossings) :
    (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ :=
  (D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c), D.head (D.underEdge c))

/-- A crossing is known by its ends. -/
theorem crossingEnds_injective (D : DrawnDiagram) : Function.Injective (crossingEnds D) :=
  fun c c' h => Sum.inl_injective <|
    D.crossing_injective (a₁ := .inl c) (a₂ := .inl c') (D.tail_injective (congrArg Prod.fst h))

/-- Two diagrams with the same segments outside a disc and crossings of these with the same ends
can be numbered so that they agree outside it, the crossings in the disc last. -/
theorem exists_agreeOutside_renumber {D : Fin 2 → DrawnDiagram} {U : Set (ℝ × ℝ)}
    (hU : StrictConvex ℝ U) (hUc : IsCompact U) (hUi : (interior U).Nonempty)
    (hu : ∀ e, (D e).IsUncoloured)
    (hseg : ∀ e a, InDisc (D e) U a ∨
      segment ℝ ((D e).tail a) ((D e).head a) ∩ interior U = ∅)
    (hcr : ∀ e c, InDisc (D e) U ((D e).overEdge c) ↔ InDisc (D e) U ((D e).underEdge c))
    (hhull : ∀ e c, ¬ InDisc (D e) U ((D e).overEdge c) →
      convexHull ℝ (corners (D e) c) ∩ interior U = ∅)
    (hout : {x | ∃ a, ¬ InDisc (D 0) U a ∧ x = ((D 0).tail a, (D 0).head a)} =
      {x | ∃ a, ¬ InDisc (D 1) U a ∧ x = ((D 1).tail a, (D 1).head a)})
    (hends : ∀ e e' c, ¬ InDisc (D e) U ((D e).overEdge c) →
      ∃ c', ¬ InDisc (D e') U ((D e').overEdge c') ∧
        crossingEnds (D e') c' = crossingEnds (D e) c) :
    ∃ (σ : ∀ e, Equiv.Perm (Fin (D e).numCrossings)) (m : ℕ),
      AgreeOutside (renumber (D 0) (σ 0)) (renumber (D 1) (σ 1)) U m ∧
      ∀ e c, m ≤ (σ e c : ℕ) ↔ InDisc (D e) U ((D e).overEdge c) := by
  classical
  set P : ∀ e, Fin (D e).numCrossings → Prop := fun e c =>
    ¬ InDisc (D e) U ((D e).overEdge c)
  choose f hf hfe using fun e' (c : {c // P 0 c}) => hends 0 e' c c.2
  have hbij : ∀ e, Function.Bijective fun c => (⟨f e c, hf e c⟩ : {c // P e c}) := fun e => by
    refine ⟨fun c c' h => Subtype.ext (crossingEnds_injective (D 0) ?_), fun ⟨c', hc'⟩ => ?_⟩
    · rw [← hfe e c, ← hfe e c', show f e c = f e c' from congrArg Subtype.val h]
    · obtain ⟨c, hc, hce⟩ := hends e 0 c' hc'
      exact ⟨⟨c, hc⟩, Subtype.ext (crossingEnds_injective (D e) ((hfe e ⟨c, hc⟩).trans hce))⟩
  set m := Fintype.card {c // P 0 c}
  let u : ∀ e, Fin m ≃ {c // P e c} := fun e =>
    (Fintype.equivFin _).symm.trans (Equiv.ofBijective _ (hbij e))
  have hcard : ∀ e, m + Fintype.card {c // ¬ P e c} = (D e).numCrossings := fun e => by
    rw [show m = Fintype.card {c // P e c} from Fintype.card_congr (Equiv.ofBijective _ (hbij e)),
      ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (P e)), Fintype.card_fin]
  let σ : ∀ e, Equiv.Perm (Fin (D e).numCrossings) := fun e =>
    ((finCongr (hcard e).symm).trans (finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (u e) (Fintype.equivFin _).symm).trans (Equiv.sumCompl (P e))))).symm
  have hσ : ∀ e (j : Fin (D e).numCrossings), (j : ℕ) < m ↔ P e ((σ e).symm j) := fun e j => by
    obtain ⟨x, rfl⟩ := (finSumFinEquiv.trans (finCongr (hcard e))).surjective j
    rcases x with i | i
    · simp only [σ, Equiv.symm_symm, Equiv.trans_apply, finCongr_apply, Fin.cast_cast,
        Fin.cast_eq_self, finSumFinEquiv_apply_left, Fin.val_cast,
        Fin.val_castAdd, i.isLt, true_iff]
      simpa using ((u e) i).2
    · simp only [σ, Equiv.symm_symm, Equiv.trans_apply, finCongr_apply, Fin.cast_cast,
        Fin.cast_eq_self, finSumFinEquiv_apply_right, Fin.val_cast,
        Fin.val_natAdd, not_lt.2 (Nat.le_add_right m i), false_iff]
      simpa using ((Fintype.equivFin _).symm i).2
  have hfirst : ∀ e (i : Fin m) (j : Fin (D e).numCrossings), (j : ℕ) = i →
      (σ e).symm j = f e ((Fintype.equivFin _).symm i) := fun e i j hj => by
    obtain rfl : j = finCongr (hcard e) (Fin.castAdd _ i) := Fin.ext hj
    simp [σ, u]
  have hfit : ∀ e, FitsDisc (renumber (D e) (σ e)) U m := fun e =>
    ⟨(Nat.le_add_right _ _).trans_eq (hcard e), hseg e,
      fun j hj => hhull e _ ((hσ e j).1 hj), fun j hj => by
        have h := not_not.1 fun hP => not_lt.2 hj ((hσ e j).2 hP)
        exact ⟨h, (hcr e _).1 h⟩⟩
  refine ⟨σ, m, ⟨hU, hUc, hUi, hu 0, hu 1, hfit 0, hfit 1, hout, fun j j' he hj => ?_⟩,
    fun e c => ?_⟩
  · have h0 := hfirst 0 ⟨j, hj⟩ j rfl
    have h1 := hfirst 1 ⟨j, hj⟩ j' he.symm
    have h := (hfe 0 ((Fintype.equivFin _).symm ⟨j, hj⟩)).trans
      (hfe 1 ((Fintype.equivFin _).symm ⟨j, hj⟩)).symm
    simp only [crossingEnds, Prod.mk.injEq, ← h0, ← h1] at h
    exact h
  · rw [← not_lt, hσ, Equiv.symm_apply_apply]
    exact not_not

/-! ### Edges along arcs -/

variable {n a N : ℕ}

/-- The two ends of the edge lie on the arcs. -/
def IsArcEdge (I : Fin a → Fin n) (lo hi : Fin a → ℝ) (x : Σ _j : Fin n, Fin (N + 1)) : Prop :=
  OnArcs I lo hi x.1 (angleOf (x, 0)) ∧ OnArcs I lo hi x.1 (angleOf (x, 1))

/-- Different nodes are at least a step apart. -/
theorem step_le_of_lt {z z' : ℤ} (h : polygonAngle N z < polygonAngle N z') :
    polygonAngle N z + step N ≤ polygonAngle N z' := by
  have h1 : z < z' := by exact_mod_cast (Diagram.polygonAngle_strictMono N).lt_iff_lt.1 h
  have h2 : ((z : ℝ) + 1) ≤ z' := by exact_mod_cast h1
  refine le_trans (le_of_eq ?_) ((Diagram.polygonAngle_strictMono N).monotone h2)
  simp only [polygonAngle, step]
  ring

/-- A position of an edge lies between its nodes. -/
theorem angleOf_mem (x : Σ _j : Fin n, Fin (N + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    angleOf (x, s) ∈ Icc (polygonAngle N ((x.2 : ℕ) : ℤ))
      (polygonAngle N (((x.2 : ℕ) : ℤ) + 1 : ℤ)) := by
  have hm := (Diagram.polygonAngle_strictMono N).monotone
  push_cast
  exact ⟨hm (by linarith [hs.1]), hm (by linarith [hs.2])⟩

variable {D : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
  {v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)}

namespace IsRimPolygon

variable (h : IsRimPolygon D L c r I lo hi v)

include h

/-- All positions of an edge along the arcs are on them. -/
theorem onArcs_of_isArcEdge {x : Σ _j : Fin n, Fin (N + 1)} (hx : IsArcEdge I lo hi x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : OnArcs I lo hi x.1 (angleOf (x, s)) := by
  refine h.gap x.1 _ _ (angleOf_mem x hs) ?_ ?_
  · simpa [angleOf] using hx.1
  · simpa [angleOf] using hx.2

/-- An edge with a position in the open arcs runs along the arcs. -/
theorem isArcEdge_of_inArcs {x : Σ _j : Fin n, Fin (N + 1)} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : InArcs I lo hi x.1 (angleOf (x, s))) : IsArcEdge I lo hi x := by
  obtain ⟨q, hq⟩ := hin
  obtain ⟨⟨zα, hα⟩, zβ, hβ⟩ := h.node q
  have hall := (edge_subset_arc hα hβ (angleOf_mem x hs) hq).1
  exact ⟨⟨q, hall _ (angleOf_mem x ⟨le_rfl, zero_le_one⟩)⟩,
    ⟨q, hall _ (angleOf_mem x ⟨zero_le_one, le_rfl⟩)⟩⟩

/-- An inner position of an edge is on a closed arc only if it is in the open one. -/
theorem inArc_of_onArc {x : Σ _j : Fin n, Fin (N + 1)} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {q : Fin a}
    (hq : PlaneDiagram.OnArc (I q) (lo q) (hi q) x.1 (angleOf (x, s))) :
    PlaneDiagram.InArc (I q) (lo q) (hi q) x.1 (angleOf (x, s)) := by
  obtain ⟨hj, w, h1, h2⟩ := hq
  have key : ∀ z : ℤ, polygonAngle N z ≠ angleOf (x, s) + w * (2 * Real.pi) := fun z e => by
    rw [angleOf, ← Diagram.polygonAngle_add_int_mul] at e
    have e' := (Diagram.polygonAngle_strictMono N).injective e
    have e'' : s = ((z - (x.2 : ℕ) - w * ((N : ℤ) + 1) : ℤ) : ℝ) := by push_cast; linarith
    have l1 : (0 : ℤ) < z - (x.2 : ℕ) - w * ((N : ℤ) + 1) := by exact_mod_cast e'' ▸ hs.1
    have l2 : z - (x.2 : ℕ) - w * ((N : ℤ) + 1) < 1 := by exact_mod_cast e'' ▸ hs.2
    omega
  obtain ⟨⟨zα, hα⟩, zβ, hβ⟩ := h.node q
  exact ⟨hj, w, lt_of_le_of_ne h1 (hα ▸ key zα), lt_of_le_of_ne h2 (hβ ▸ key zβ).symm⟩

/-- An edge runs along the arcs if and only if an inner position of it is on them. -/
theorem isArcEdge_iff {x : Σ _j : Fin n, Fin (N + 1)} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsArcEdge I lo hi x ↔ OnArcs I lo hi x.1 (angleOf (x, s)) :=
  ⟨fun hx => h.onArcs_of_isArcEdge hx (Ioo_subset_Icc_self hs), fun ⟨q, hq⟩ =>
    h.isArcEdge_of_inArcs (Ioo_subset_Icc_self hs) ⟨q, h.inArc_of_onArc hs hq⟩⟩

/-- No position of an edge off the arcs is in the open arcs, and none inside it on the closed. -/
theorem of_not_isArcEdge {x : Σ _j : Fin n, Fin (N + 1)} (hx : ¬ IsArcEdge I lo hi x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ¬ InArcs I lo hi x.1 (angleOf (x, s)) ∧
      (OnArcs I lo hi x.1 (angleOf (x, s)) → s = 0 ∨ s = 1) := by
  refine ⟨fun hin => hx (h.isArcEdge_of_inArcs hs hin), fun hon => ?_⟩
  by_contra hne
  push Not at hne
  exact hx ((h.isArcEdge_iff
    ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩).2 hon)

/-- Where an edge off the arcs meets one, an edge along it ends or starts. -/
theorem exists_arcEdge_of_touch (hlt : ∀ q, lo q < hi q) {x : Σ _j : Fin n, Fin (N + 1)}
    (hx : ¬ IsArcEdge I lo hi x) :
    (OnArcs I lo hi x.1 (angleOf (x, 0)) →
      ∃ y, IsArcEdge I lo hi y ∧ nextEdge (m := fun _ => N) y = x) ∧
    (OnArcs I lo hi x.1 (angleOf (x, 1)) → IsArcEdge I lo hi (nextEdge (m := fun _ => N) x)) := by
  obtain ⟨j, i⟩ := x
  have hs := Picture.step_pos N
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set θ := polygonAngle N ((i : ℕ) : ℝ) with hθ
  constructor
  · rintro ⟨q, hj, w, h1, h2⟩
    obtain ⟨⟨zα, hα⟩, zβ, hβ⟩ := h.node q
    set y : Σ _j : Fin n, Fin (N + 1) := ⟨j, i - 1⟩
    have hy : nextEdge (m := fun _ => N) y = ⟨j, i⟩ := by simp [y, nextEdge]
    obtain ⟨z, hz⟩ := Picture.exists_angleOf_next y 0
    rw [hy, add_zero, Picture.angleOf_eq _ (1 : ℝ), Picture.angleOf_eq, mul_zero, add_zero,
      mul_one] at hz
    simp only [Picture.angleOf_eq, mul_zero, add_zero] at h1 h2
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℤ, polygonAngle N z₀ = θ + w * (2 * Real.pi) :=
      ⟨_, (polygonAngle_add_turns N (i : ℕ) w).symm.trans (by rw [Int.cast_natCast])⟩
    rcases (show θ + w * (2 * Real.pi) ≤ hi q from h2).lt_or_eq with hl | hl
    · refine absurd ((h.isArcEdge_iff hhalf).2 ⟨q, hj, w, ?_, ?_⟩) hx
      · rw [Picture.angleOf_eq]; nlinarith
      · have := step_le_of_lt (z := z₀) (z' := zβ) (by rw [hz₀, hβ]; exact hl)
        rw [Picture.angleOf_eq]
        rw [hz₀, hβ] at this
        nlinarith
    · refine ⟨y, (h.isArcEdge_iff hhalf).2 ⟨q, hj, w + z, ?_, ?_⟩, hy⟩
      · have := step_le_of_lt (z := zα) (z' := zβ) (by rw [hα, hβ]; exact hlt q)
        rw [hα, hβ] at this
        rw [Picture.angleOf_eq]
        push_cast
        nlinarith
      · rw [Picture.angleOf_eq]
        push_cast
        nlinarith
  · rintro ⟨q, hj, w, h1, h2⟩
    obtain ⟨⟨zα, hα⟩, zβ, hβ⟩ := h.node q
    obtain ⟨z, hz⟩ := Picture.exists_angleOf_next (⟨j, i⟩ : Σ _j : Fin n, Fin (N + 1)) (1 / 2)
    simp only [Picture.angleOf_eq] at h1 h2 hz
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℤ, polygonAngle N z₀ = θ + step N + w * (2 * Real.pi) := by
      refine ⟨_, (polygonAngle_add_turns N (((i : ℕ) : ℤ) + 1) w).symm.trans ?_⟩
      congr 1
      simp only [θ, polygonAngle, step]
      push_cast
      ring
    rw [mul_one] at h1 h2
    rcases (show lo q ≤ θ + step N + w * (2 * Real.pi) from h1).lt_or_eq with hl | hl
    · refine absurd ((h.isArcEdge_iff hhalf).2 ⟨q, hj, w, ?_, ?_⟩) hx
      · have := step_le_of_lt (z := zα) (z' := z₀) (by rw [hz₀, hα]; exact hl)
        rw [Picture.angleOf_eq]
        rw [hz₀, hα] at this
        nlinarith
      · rw [Picture.angleOf_eq]; nlinarith
    · have hst := step_le_of_lt (z := zα) (z' := zβ) (by rw [hα, hβ]; exact hlt q)
      rw [hα, hβ] at hst
      refine (h.isArcEdge_iff hhalf).2 ⟨q, hj, w - z, ?_, ?_⟩ <;>
        (rw [Picture.angleOf_eq]; push_cast; nlinarith)

/-- A position is in the disc if and only if it is on the arcs, in its interior if and only if
it is on the open ones. -/
theorem shadow_mem_iff (hr : 0 < r) (e : Fin 2) (j : Fin n) (θ : ℝ) :
    (toPlane (polygonShadows (v e) j θ) ∈ roundDisc (toPlane c) r ↔ OnArcs I lo hi j θ) ∧
      (toPlane (polygonShadows (v e) j θ) ∈ interior (roundDisc (toPlane c) r) ↔
        InArcs I lo hi j θ) :=
  ⟨(toPlane_mem_roundDisc hr).1.trans (h.closed_iff e j θ),
    (toPlane_mem_roundDisc hr).2.trans (h.open_iff e j θ)⟩

/-- The segments in the disc are those along the arcs. -/
theorem inDisc_drawing_iff (hr : 0 < r) {e : Fin 2}
    (hv : IsDrawable (m := fun _ : Fin n => N) (v e)) (x : Fin hv.drawing.numEdges) :
    InDisc hv.drawing (roundDisc (toPlane c) r) x ↔
      IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N) x) := by
  refine and_congr ?_ ?_
  · show Picture.shadowStart (m := fun _ => N) (v e) _ ∈ _ ↔ _
    rw [Picture.shadowStart_eq]
    exact (h.shadow_mem_iff hr e _ _).1
  · show Picture.shadowStart (m := fun _ => N) (v e) (nextEdge _) ∈ _ ↔ _
    rw [Picture.shadowStart_next_eq]
    exact (h.shadow_mem_iff hr e _ _).1

/-- A segment off the disc misses its interior. -/
theorem segment_drawing (hr : 0 < r) {e : Fin 2}
    (hv : IsDrawable (m := fun _ : Fin n => N) (v e)) (x : Fin hv.drawing.numEdges) :
    InDisc hv.drawing (roundDisc (toPlane c) r) x ∨
      segment ℝ (hv.drawing.tail x) (hv.drawing.head x) ∩ interior (roundDisc (toPlane c) r) =
        ∅ := by
  refine or_iff_not_imp_left.2 fun hx => eq_empty_iff_forall_notMem.2 fun y ⟨hy, hyi⟩ => ?_
  rw [h.inDisc_drawing_iff hr] at hx
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  rw [show AffineMap.lineMap (hv.drawing.tail x) (hv.drawing.head x) s = _ from
    ((Picture.shadow_polygonPoint _ s).symm.trans (Picture.polygonShadow_polygonPoint _ hs)),
    (h.shadow_mem_iff hr e _ _).2] at hyi
  exact (h.of_not_isArcEdge hx hs).1 hyi

/-- The segments off the disc reach it only where arcs go on. -/
theorem isCleanRim_drawing (hr : 0 < r) (hlt : ∀ q, lo q < hi q) {e : Fin 2}
    (hv : IsDrawable (m := fun _ : Fin n => N) (v e)) :
    MovePlacement.IsCleanRim hv.drawing (roundDisc (toPlane c) r) := by
  intro x hx y hy hyU
  rw [h.inDisc_drawing_iff hr] at hx
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨hprev, hnext⟩ := h.exists_arcEdge_of_touch hlt hx
  rw [show AffineMap.lineMap (hv.drawing.tail x) (hv.drawing.head x) s = _ from
    ((Picture.shadow_polygonPoint _ s).symm.trans (Picture.polygonShadow_polygonPoint _ hs)),
    (h.shadow_mem_iff hr e _ _).1] at hyU
  rcases (h.of_not_isArcEdge hx hs).2 hyU with rfl | rfl
  · obtain ⟨z, hz, hzx⟩ := hprev hyU
    refine Or.inl ⟨by simp, (edgeAt _).symm z, (h.inDisc_drawing_iff hr hv _).2 (by simpa), ?_⟩
    show Picture.shadowStart (m := fun _ => N) (v e) (nextEdge (edgeAt _ ((edgeAt _).symm z))) = _
    rw [Equiv.apply_symm_apply, hzx, AffineMap.lineMap_apply_zero]
    rfl
  · refine Or.inr ⟨by simp, (edgeAt _).symm (nextEdge (m := fun _ => N) (edgeAt _ x)),
      (h.inDisc_drawing_iff hr hv _).2 (by simpa using hnext hyU), ?_⟩
    show Picture.shadowStart (m := fun _ => N) (v e) _ = _
    rw [Equiv.apply_symm_apply, AffineMap.lineMap_apply_one]
    rfl

/-- The two crossing edges of an overlap run along the arcs together, exactly if the point over
which they cross is on them. -/
theorem isArcEdge_overlap_iff {e : Fin 2} {p q : (Σ _j : Fin n, Fin (N + 1)) × ℝ}
    (hpq : IsOverlap (m := fun _ => N) (v e) p q) :
    (IsArcEdge I lo hi p.1 ↔ OnArcs I lo hi p.1.1 (angleOf p)) ∧
      (IsArcEdge I lo hi p.1 ↔ IsArcEdge I lo hi q.1) := by
  obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
  have key : ∀ {p q : (Σ _j : Fin n, Fin (N + 1)) × ℝ}, IsOverlap (m := fun _ => N) (v e) p q →
      (IsArcEdge I lo hi p.1 ↔ OnArcs I lo hi p.1.1 (angleOf p)) := fun {p q} hpq =>
    h.isArcEdge_iff ⟨T.pos_of_overlap hpq, hpq.1.2⟩
  refine ⟨key hpq, ((key hpq).trans ?_).trans (key hpq.symm).symm⟩
  have heq : polygonShadows (v e) p.1.1 (angleOf p) = polygonShadows (v e) q.1.1 (angleOf q) := by
    have hd := T.isDoublePair_of_overlap hpq
    rw [T.shadow_eq_of_double hd, T.shadow_eq_of_double hd.symm]
    exact hd.1
  rw [← h.closed_iff e, ← h.closed_iff e, heq]

/-- Off the arcs the two polygons have one shadow along an edge. -/
theorem shadow_agree {x : Σ _j : Fin n, Fin (N + 1)} (hx : ¬ IsArcEdge I lo hi x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (e e' : Fin 2) :
    polygonShadows (v e) x.1 (angleOf (x, s)) = polygonShadows (v e') x.1 (angleOf (x, s)) := by
  have := h.agree _ _ (h.of_not_isArcEdge hx hs).1
  fin_cases e <;> fin_cases e' <;> simp_all

/-- A crossing off the arcs of one polygon is one of the other, the same branch over. -/
theorem isCrossingPair_transfer (hA : IsMoveArcs D c r I lo hi)
    (hP : ∀ e, (D e).IsProjectionOf (L e)) {e : Fin 2}
    {x : (Σ _j : Fin n, Fin (N + 1)) × Σ _j : Fin n, Fin (N + 1)}
    (hx : IsCrossingPair (m := fun _ => N) (v e) x) (hout : ¬ IsArcEdge I lo hi x.1) (e' : Fin 2) :
    IsCrossingPair (m := fun _ => N) (v e') x := by
  obtain ⟨s, s', hov, hz⟩ := hx
  have hout' : ¬ IsArcEdge I lo hi x.2 := fun hh => hout ((h.isArcEdge_overlap_iff hov).2.2 hh)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hov.1.1, hov.1.2.le⟩
  have hs' : s' ∈ Icc (0 : ℝ) 1 := ⟨hov.2.1.1, hov.2.1.2.le⟩
  have hov' : IsOverlap (m := fun _ => N) (v e') (x.1, s) (x.2, s') := by
    refine ⟨hov.1, hov.2.1, hov.2.2.1, ?_⟩
    rw [Picture.polygonShadow_polygonPoint _ hs, Picture.polygonShadow_polygonPoint _ hs',
      h.shadow_agree hout hs e' e, h.shadow_agree hout' hs' e' e,
      ← Picture.polygonShadow_polygonPoint _ hs, ← Picture.polygonShadow_polygonPoint _ hs']
    exact hov.2.2.2
  have key : ∀ e, IsOverlap (m := fun _ => N) (v e) (x.1, s) (x.2, s') →
      (polygonPoint (m := fun _ => N) (v e) (x.2, s') 2 <
          polygonPoint (m := fun _ => N) (v e) (x.1, s) 2 ↔
        (D e).IsOver x.1.1 (angleOf (x.1, s))) := fun e hov => by
    obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
    have hd := T.isDoublePair_of_overlap hov
    rw [Picture.polygonPoint_eq_polygonLoop _ hs, Picture.polygonPoint_eq_polygonLoop _ hs',
      T.exact_of_double _ _ _ _ hd, T.exact_of_double _ _ _ _ hd.symm]
    exact ((hP e).2 _ _ _ _ (((hP e).1 _ _).trans (hd.1.trans ((hP e).1 _ _).symm)) hd.2).symm
  have hov2 := fun k : Fin 2 => (hA.over_agree x.1.1 (angleOf (x.1, s))
    (h.of_not_isArcEdge hout hs).1)
  refine ⟨s, s', hov', (key e' hov').2 ?_⟩
  have := (key e hov).1 hz
  fin_cases e <;> fin_cases e' <;> simp_all

/-- The quadrilateral of a crossing off the arcs misses the open disc. -/
theorem crossingHull_disjoint {e : Fin 2} {p q : (Σ _j : Fin n, Fin (N + 1)) × ℝ}
    (hr : 0 < r) (hpq : IsOverlap (m := fun _ => N) (v e) p q) (hout : ¬ IsArcEdge I lo hi p.1) :
    Picture.crossingHull (m := fun _ => N) (v e) p.1 q.1 ∩ interior (roundDisc (toPlane c) r) =
      ∅ := by
  obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
  obtain ⟨hiff, hiff'⟩ := h.isArcEdge_overlap_iff hpq
  set Y := shadowCurves (fun l => L e l) p.1.1 (angleOf p)
  have hd := T.isDoublePair_of_overlap hpq
  have hstep : ∀ (x : (Σ _j : Fin n, Fin (N + 1)) × ℝ), x.2 ∈ Ico (0 : ℝ) 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, |angleOf (x.1, t) - angleOf x| ≤ step N := fun x hx t ht => by
    rw [show angleOf x = angleOf (x.1, x.2) from rfl, Picture.angleOf_eq, Picture.angleOf_eq,
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (Picture.step_pos N)]
    exact mul_le_of_le_one_right (Picture.step_pos N).le
      (abs_le.2 ⟨by linarith [hx.2, ht.1], by linarith [hx.1, ht.2]⟩)
  have hball : Picture.crossingHull (m := fun _ => N) (v e) p.1 q.1 ⊆
      toPlane '' Metric.closedBall Y (dist Y c - r) := by
    refine convexHull_min ?_ ((convex_closedBall _ _).linear_image toPlane)
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, toPlane (polygonShadows (v e) p.1.1 (angleOf (p.1, t))) ∈
        toPlane '' Metric.closedBall Y (dist Y c - r) := fun t ht => mem_image_of_mem _ <| by
      have := h.outer e _ _ _ _ hd (fun hon => hout (hiff.2 hon)) _ (hstep p hpq.1 t ht)
      rw [Metric.mem_closedBall]
      linarith
    have hq : ∀ t ∈ Icc (0 : ℝ) 1, toPlane (polygonShadows (v e) q.1.1 (angleOf (q.1, t))) ∈
        toPlane '' Metric.closedBall Y (dist Y c - r) := fun t ht => mem_image_of_mem _ <| by
      have := h.outer e _ _ _ _ hd.symm (fun hon => hout (hiff'.2
        ((h.isArcEdge_overlap_iff hpq.symm).1.2 hon))) _ (hstep q hpq.2.1 t ht)
      rw [← show Y = shadowCurves (fun l => L e l) q.1.1 (angleOf q) from hd.1] at this
      rw [Metric.mem_closedBall]
      linarith
    rintro x (rfl | rfl | rfl | rfl)
    · rw [Picture.shadowStart_eq]; exact hp 0 ⟨le_rfl, zero_le_one⟩
    · rw [Picture.shadowStart_next_eq]; exact hp 1 ⟨zero_le_one, le_rfl⟩
    · rw [Picture.shadowStart_eq]; exact hq 0 ⟨le_rfl, zero_le_one⟩
    · rw [Picture.shadowStart_next_eq]; exact hq 1 ⟨zero_le_one, le_rfl⟩
  refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxi⟩ => ?_
  obtain ⟨y, hy, rfl⟩ := hball hx
  rw [(toPlane_mem_roundDisc hr).2] at hxi
  rw [Metric.mem_closedBall] at hy
  linarith [dist_triangle_left Y c y]

/-- Two isotopies of the plane that agree outside the disc place the shadows of the polygons on
the two diagrams. -/
theorem exists_charts (hA : IsMoveArcs D c r I lo hi) (hP : ∀ e, (D e).IsProjectionOf (L e)) :
    ∃ ψ : Fin 2 → PlaneIsotopy,
      (∀ e j θ, (ψ e).toFun 1 (toPlane (polygonShadows (v e) j θ)) = toPlane (D e j θ)) ∧
      EqOn ((ψ 0).toFun 1) ((ψ 1).toFun 1) (interior (roundDisc (toPlane c) r))ᶜ ∧
      (ψ 0).toFun 1 '' roundDisc (toPlane c) r = roundDisc (toPlane c) r := by
  have hr := hA.pair.pos
  have hshadow : ∀ e, shadowCurves (fun i => L e i) = fun i => D e i := fun e =>
    funext fun i => funext fun t => ((hP e).1 i t).symm
  set Q : Fin 2 → Fin n × ℝ → ℝ × ℝ := fun e x => toPlane (polygonShadows (v e) x.1 x.2)
  set F : Fin 2 → Fin n × ℝ → ℝ × ℝ := fun e x => toPlane (D e x.1 x.2)
  have hlip : ∀ e x y, ‖(F e x - Q e x) - (F e y - Q e y)‖ ≤
      ((1 / 2 : NNReal) : ℝ) * ‖Q e x - Q e y‖ := fun e x y => by
    obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
    have h1 := T.displacement_le x.1 y.1 x.2 y.2
    rw [hshadow e] at h1
    simp only [F, Q, ← map_sub]
    push_cast
    linarith [(Picture.norm_toPlane_le _).trans h1, Picture.norm_le_two_mul_norm_toPlane
      (polygonShadows (v e) x.1 x.2 - polygonShadows (v e) y.1 y.2)]
  have hrim : ∀ e x, ∀ z ∈ frontier (roundDisc (toPlane c) r),
      ‖F e x - Q e x‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖Q e x - z‖ := fun e x z hz => by
    obtain ⟨w, rfl, hw⟩ := exists_toPlane_of_mem_frontier hr hz
    have h1 := h.rim e x.1 x.2
    have h2 : |dist (polygonShadows (v e) x.1 x.2) c - r| ≤
        ‖polygonShadows (v e) x.1 x.2 - w‖ := by
      rw [← hw, ← dist_eq_norm]
      exact abs_dist_sub_le _ _ _
    simp only [F, Q, ← map_sub]
    push_cast
    linarith [(Picture.norm_toPlane_le _).trans h1,
      Picture.norm_le_two_mul_norm_toPlane (polygonShadows (v e) x.1 x.2 - w)]
  obtain ⟨ψ₀, ψ₁, o₀, i₀, o₁, i₁, -, hEq, ⟨himg, -⟩, -⟩ :=
    Picture.exists_planeIsotopy_rim_pair (isCompact_roundDisc (toPlane c) r).isClosed
      (K := 1 / 2) (fun x : {x : Fin n × ℝ // ¬ InArcs I lo hi x.1 x.2} => Q 0 x.1)
      (fun x => F 0 x.1)
      (fun x : {x : Fin n × ℝ // OnArcs I lo hi x.1 x.2} => Q 0 x.1) (fun x => F 0 x.1)
      (fun x : {x : Fin n × ℝ // OnArcs I lo hi x.1 x.2} => Q 1 x.1) (fun x => F 1 x.1)
      (by norm_num) (fun x => fun hi => x.2 ((h.shadow_mem_iff hr 0 _ _).2.1 hi))
      (fun x => (h.shadow_mem_iff hr 0 _ _).1.2 x.2) (fun x => (h.shadow_mem_iff hr 1 _ _).1.2 x.2)
      (fun x y => hlip 0 x.1 y.1) (fun x => hrim 0 x.1) (fun x y => hlip 0 x.1 y.1)
      (fun x => hrim 0 x.1) (fun x y => hlip 1 x.1 y.1) fun x => hrim 1 x.1
  refine ⟨![ψ₀, ψ₁], Fin.forall_fin_two.2 ⟨fun j θ => ?_, fun j θ => ?_⟩, hEq, himg⟩
  · by_cases hin : InArcs I lo hi j θ
    · exact i₀ ⟨(j, θ), hin.imp fun q hq => hq.onArc⟩
    · exact o₀ ⟨(j, θ), hin⟩
  · by_cases hin : InArcs I lo hi j θ
    · exact i₁ ⟨(j, θ), hin.imp fun q hq => hq.onArc⟩
    · have := o₁ ⟨(j, θ), hin⟩
      simp only [Q, F] at this
      rwa [h.agree j θ hin, show D 0 j θ = D 1 j θ from hA.pair.agree j θ hin] at this

/-- The drawings of the polygons, their crossings numbered so that they agree outside the disc. -/
theorem exists_numbering (hA : IsMoveArcs D c r I lo hi) (hP : ∀ e, (D e).IsProjectionOf (L e))
    (hv : ∀ e, IsDrawable (m := fun _ : Fin n => N) (v e)) :
    ∃ (σ : ∀ e, Equiv.Perm (Fin (hv e).drawing.numCrossings)) (m : ℕ),
      AgreeOutside (renumber (hv 0).drawing (σ 0)) (renumber (hv 1).drawing (σ 1))
        (roundDisc (toPlane c) r) m ∧
      (∀ e, MovePlacement.IsCleanRim (renumber (hv e).drawing (σ e)) (roundDisc (toPlane c) r)) ∧
      ∀ e x, m ≤ (σ e x : ℕ) ↔
        IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N) ((hv e).drawing.overEdge x)) := by
  classical
  have hr := hA.pair.pos
  have hin := fun e => h.inDisc_drawing_iff hr (hv e)
  have hcr : ∀ e x, ∃ s s', IsOverlap (m := fun _ => N) (v e)
      (edgeAt (fun _ : Fin n => N) ((hv e).drawing.overEdge x), s)
      (edgeAt (fun _ : Fin n => N) ((hv e).drawing.underEdge x), s') := fun e x => by
    obtain ⟨s, s', hov, -⟩ := (hv e).crossing_spec x
    exact ⟨s, s', hov⟩
  have hsub : ∀ e e', {y | ∃ x, ¬ InDisc (hv e).drawing (roundDisc (toPlane c) r) x ∧
        y = ((hv e).drawing.tail x, (hv e).drawing.head x)} ⊆
      {y | ∃ x, ¬ InDisc (hv e').drawing (roundDisc (toPlane c) r) x ∧
        y = ((hv e').drawing.tail x, (hv e').drawing.head x)} := by
    rintro e e' _ ⟨x, hx, rfl⟩
    rw [hin] at hx
    refine ⟨x, fun hh => hx ((hin e' x).1 hh), Prod.ext ?_ ?_⟩
    · show Picture.shadowStart (m := fun _ => N) (v e) _ = Picture.shadowStart (m := fun _ => N) _ _
      rw [Picture.shadowStart_eq, Picture.shadowStart_eq,
        h.shadow_agree hx ⟨le_rfl, zero_le_one⟩]
    · show Picture.shadowStart (m := fun _ => N) (v e) (nextEdge _) =
        Picture.shadowStart (m := fun _ => N) (v e') (nextEdge _)
      rw [Picture.shadowStart_next_eq, Picture.shadowStart_next_eq,
        h.shadow_agree hx ⟨zero_le_one, le_rfl⟩]
  have hctr := toPlane_mem_roundDisc (c := c) (x := c) hr
  have hends : ∀ e e' x,
      ¬ InDisc (hv e).drawing (roundDisc (toPlane c) r) ((hv e).drawing.overEdge x) →
      ∃ y, ¬ InDisc (hv e').drawing (roundDisc (toPlane c) r) ((hv e').drawing.overEdge y) ∧
        crossingEnds (hv e').drawing y = crossingEnds (hv e).drawing x := by
    intro e e' x hx
    rw [hin] at hx
    obtain ⟨y, hy⟩ := (IsDrawable.crossingAt (v e')).surjective
      ⟨_, h.isCrossingPair_transfer hA hP ((hv e).crossing_spec x) hx e'⟩
    have ho : (hv e').drawing.overEdge y = (hv e).drawing.overEdge x :=
      (congrArg (fun z => (edgeAt (fun _ : Fin n => N)).symm z.1.1) hy).trans
        ((edgeAt _).symm_apply_apply _)
    have hu : (hv e').drawing.underEdge y = (hv e).drawing.underEdge x :=
      (congrArg (fun z => (edgeAt (fun _ : Fin n => N)).symm z.1.2) hy).trans
        ((edgeAt _).symm_apply_apply _)
    obtain ⟨s, s', hov⟩ := hcr e x
    have hx' := fun hh => hx ((h.isArcEdge_overlap_iff hov).2.2 hh)
    refine ⟨y, fun hh => hx ?_, ?_⟩
    · have := (hin e' _).1 hh
      rw [ho] at this
      exact this
    simp only [crossingEnds, ho, hu, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals show Picture.shadowStart (m := fun _ => N) (v e') _ =
      Picture.shadowStart (m := fun _ => N) (v e) _
    · rw [Picture.shadowStart_eq, Picture.shadowStart_eq, h.shadow_agree hx ⟨le_rfl, zero_le_one⟩]
    · rw [Picture.shadowStart_next_eq, Picture.shadowStart_next_eq,
        h.shadow_agree hx ⟨zero_le_one, le_rfl⟩]
    · rw [Picture.shadowStart_eq, Picture.shadowStart_eq, h.shadow_agree hx' ⟨le_rfl, zero_le_one⟩]
    · rw [Picture.shadowStart_next_eq, Picture.shadowStart_next_eq,
        h.shadow_agree hx' ⟨zero_le_one, le_rfl⟩]
  obtain ⟨σ, m, hag, hm⟩ := exists_agreeOutside_renumber (D := fun e => (hv e).drawing)
    (U := roundDisc (toPlane c) r) (strictConvex_roundDisc _ _) (isCompact_roundDisc _ _)
    ⟨toPlane c, hctr.2.2 (by simpa using hr)⟩ (fun e => (hv e).drawing_uncoloured)
    (fun e => h.segment_drawing hr (hv e))
    (fun e x => by
      obtain ⟨s, s', hov⟩ := hcr e x
      rw [hin, hin]
      exact (h.isArcEdge_overlap_iff hov).2)
    (fun e x hx => by
      obtain ⟨s, s', hov⟩ := hcr e x
      rw [hin] at hx
      exact h.crossingHull_disjoint hr hov hx)
    (Subset.antisymm (hsub 0 1) (hsub 1 0)) hends
  exact ⟨σ, m, hag, fun e => h.isCleanRim_drawing hr hA.pair.lt (hv e),
    fun e x => (hm e x).trans (hin e _)⟩

end IsRimPolygon

end FloerLinks.MoveStep

end
