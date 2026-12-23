/-
Polygonal curves in space over a drawn diagram.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# Lifts of a drawn diagram

A lift of a drawn diagram is a family of periodic curves in space, affine over each segment on an
interval of parameters, with the over segment the higher one at each crossing.  Two of its
parameters have one shadow only as one point of the circles or over a crossing.

## Main definitions

* `FloerLinks.SphereLoops.Lifts`: the data.
* `FloerLinks.SphereLoops.planeVel`, `FloerLinks.SphereLoops.spaceVel`: the velocities.

## Main results

* `FloerLinks.SphereLoops.Lifts.crossing_or_sameParam`: the double points of the shadow.
* `FloerLinks.SphereLoops.exists_clearance`: corners keep away from the other segments.
-/

open Set AffineMap GlFoam FoamCat
open Diagram (SameParam)

noncomputable section

namespace FloerLinks.SphereLoops

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {D : DrawnDiagram} {n : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
  {lo hi : Fin D.numEdges → ℝ}

/-- The velocity in the plane with which an interval of parameters runs along a segment. -/
def planeVel (D : DrawnDiagram) (lo hi : Fin D.numEdges → ℝ) (e : Fin D.numEdges) : ℝ × ℝ :=
  (hi e - lo e)⁻¹ • (D.head e - D.tail e)

/-- The velocity in space on the interval of a segment. -/
def spaceVel (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (comp : Fin D.numEdges → Fin n)
    (lo hi : Fin D.numEdges → ℝ) (e : Fin D.numEdges) : EuclideanSpace ℝ (Fin 3) :=
  (hi e - lo e)⁻¹ • (P (comp e) (hi e) - P (comp e) (lo e))

/-- Periodic curves over a drawn diagram: each segment lies under an interval of parameters on
which the curve is affine, consecutive segments have consecutive intervals, every parameter is in
one, at a crossing the over segment is higher, and at a corner the velocities in the plane are
independent or equal. -/
structure Lifts (D : DrawnDiagram) {n : ℕ} (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (comp : Fin D.numEdges → Fin n) (lo hi : Fin D.numEdges → ℝ) : Prop where
  /-- The curves are continuous. -/
  continuous : ∀ i, Continuous (P i)
  /-- The curves are periodic. -/
  periodic : ∀ i, Function.Periodic (P i) (2 * Real.pi)
  /-- The intervals are not points. -/
  lt : ∀ e, lo e < hi e
  /-- A curve is affine on the interval of a segment. -/
  affine : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, P (comp e) (lineMap (lo e) (hi e) s) =
    lineMap (P (comp e) (lo e)) (P (comp e) (hi e)) s
  /-- The interval begins over the start of the segment. -/
  tail : ∀ e, planeProj (P (comp e) (lo e)) = D.tail e
  /-- The interval ends over the end of the segment. -/
  head : ∀ e, planeProj (P (comp e) (hi e)) = D.head e
  /-- The following segment has the following interval. -/
  next : ∀ e e', D.tail e' = D.head e →
    comp e' = comp e ∧ ∃ z : ℤ, lo e' = hi e + z * (2 * Real.pi)
  /-- Every parameter lies in an interval. -/
  cover : ∀ i θ, ∃ e, comp e = i ∧ ∃ z : ℤ, θ + z * (2 * Real.pi) ∈ Icc (lo e) (hi e)
  /-- At a crossing the over segment is higher. -/
  over : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
      lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' →
    lineMap (P (comp (D.underEdge c)) (lo (D.underEdge c)))
        (P (comp (D.underEdge c)) (hi (D.underEdge c))) s' 2 <
      lineMap (P (comp (D.overEdge c)) (lo (D.overEdge c)))
        (P (comp (D.overEdge c)) (hi (D.overEdge c))) s 2
  /-- A corner is a turn or keeps the velocity in the plane. -/
  corner : ∀ e e', D.tail e' = D.head e →
    det2 (planeVel D lo hi e) (planeVel D lo hi e') ≠ 0 ∨
      planeVel D lo hi e' = planeVel D lo hi e

/-- The vertical projection is linear. -/
theorem planeProj_add (x y : Space) : planeProj (x + y) = planeProj x + planeProj y := by
  simp [planeProj]

/-- The vertical projection is linear. -/
theorem planeProj_smul (t : ℝ) (x : Space) : planeProj (t • x) = t • planeProj x := by
  simp [planeProj]

/-- The vertical projection is linear. -/
theorem planeProj_sub (x y : Space) : planeProj (x - y) = planeProj x - planeProj y := by
  simp [planeProj]

/-- The vertical projection keeps convex combinations. -/
theorem planeProj_lineMap (x y : Space) (s : ℝ) :
    planeProj (lineMap x y s) = lineMap (planeProj x) (planeProj y) s := by
  rw [lineMap_apply_module', lineMap_apply_module', planeProj_add, planeProj_smul, planeProj_sub]

/-- The vertical projection is continuous. -/
theorem continuous_planeProj : Continuous planeProj :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)

/-- A point of an interval read in the coordinate of its segment. -/
theorem exists_eq_lineMap_of_mem {a b θ : ℝ} (hab : a < b) (h : θ ∈ Icc a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, θ = lineMap a b s := by
  rw [← segment_eq_Icc hab.le, segment_eq_image_lineMap] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, rfl⟩

variable (hL : Lifts D P comp lo hi)

include hL

/-- The velocity in space lies over the one in the plane. -/
theorem Lifts.planeProj_spaceVel (e : Fin D.numEdges) :
    planeProj (spaceVel P comp lo hi e) = planeVel D lo hi e := by
  rw [spaceVel, planeProj_smul, planeProj_sub, hL.head, hL.tail]
  rfl

/-- The velocity in the plane is not zero. -/
theorem Lifts.planeVel_ne_zero (e : Fin D.numEdges) : planeVel D lo hi e ≠ 0 :=
  smul_ne_zero (inv_ne_zero (sub_pos.2 (hL.lt e)).ne') (sub_ne_zero.2 (D.tail_ne_head e).symm)

/-- The shadow of an interval runs along its segment. -/
theorem Lifts.planeProj_apply (e : Fin D.numEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    planeProj (P (comp e) (lineMap (lo e) (hi e) s)) = lineMap (D.tail e) (D.head e) s := by
  rw [hL.affine e s hs, planeProj_lineMap, hL.tail, hL.head]

/-- The values on an interval in terms of the velocity. -/
theorem Lifts.apply_eq (e : Fin D.numEdges) {θ : ℝ} (h : θ ∈ Icc (lo e) (hi e)) :
    P (comp e) θ = P (comp e) (lo e) + (θ - lo e) • spaceVel P comp lo hi e := by
  obtain ⟨s, hs, rfl⟩ := exists_eq_lineMap_of_mem (hL.lt e) h
  rw [hL.affine e s hs, lineMap_apply_module', spaceVel, smul_smul, lineMap_apply_ring',
    add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ (sub_pos.2 (hL.lt e)).ne', mul_one, add_comm]

/-- A parameter is seen in an interval and not at its end. -/
theorem Lifts.exists_rep (i : Fin n) (θ : ℝ) :
    ∃ e, ∃ s ∈ Ico (0 : ℝ) 1, comp e = i ∧
      ∃ z : ℤ, θ + z * (2 * Real.pi) = lineMap (lo e) (hi e) s := by
  obtain ⟨e, he, z, hz⟩ := hL.cover i θ
  obtain ⟨s, hs, hs'⟩ := exists_eq_lineMap_of_mem (hL.lt e) hz
  rcases hs.2.lt_or_eq with h | rfl
  · exact ⟨e, s, ⟨hs.1, h⟩, he, z, hs'⟩
  · rw [lineMap_apply_one] at hs'
    obtain ⟨hc, w, hw⟩ := hL.next e _ (D.tail_succEdge e)
    refine ⟨D.succEdge e, 0, ⟨le_rfl, zero_lt_one⟩, hc.trans he, z + w, ?_⟩
    rw [lineMap_apply_zero, hw, ← hs']
    push_cast
    ring

/-- The value at a parameter read in an interval. -/
theorem Lifts.apply_rep {i : Fin n} {θ s : ℝ} {e : Fin D.numEdges} (he : comp e = i)
    {z : ℤ} (hz : θ + z * (2 * Real.pi) = lineMap (lo e) (hi e) s) :
    P i θ = P (comp e) (lineMap (lo e) (hi e) s) := by
  rw [← hz, he]
  exact ((hL.periodic i).int_mul z θ).symm

/-- Two parameters with one shadow are one point of the circles or lie over a crossing, at the
place of the two segments. -/
theorem Lifts.crossing_or_sameParam {i j : Fin n} {θ φ : ℝ}
    (h : planeProj (P i θ) = planeProj (P j φ)) :
    SameParam i j θ φ ∨ ∃ c, ∃ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
        lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' ∧
      (SameParam i (comp (D.overEdge c)) θ (lineMap (lo (D.overEdge c)) (hi (D.overEdge c)) s) ∧
          SameParam j (comp (D.underEdge c)) φ
            (lineMap (lo (D.underEdge c)) (hi (D.underEdge c)) s') ∨
        SameParam j (comp (D.overEdge c)) φ (lineMap (lo (D.overEdge c)) (hi (D.overEdge c)) s) ∧
          SameParam i (comp (D.underEdge c)) θ
            (lineMap (lo (D.underEdge c)) (hi (D.underEdge c)) s')) := by
  obtain ⟨e, s, hs, he, z, hz⟩ := hL.exists_rep i θ
  obtain ⟨f, t, ht, hf, w, hw⟩ := hL.exists_rep j φ
  have hsame : SameParam i (comp e) θ (lineMap (lo e) (hi e) s) :=
    ⟨he.symm, -z, by push_cast; linarith⟩
  have hsame' : SameParam j (comp f) φ (lineMap (lo f) (hi f) t) :=
    ⟨hf.symm, -w, by push_cast; linarith⟩
  rw [hL.apply_rep he hz, hL.apply_rep hf hw, hL.planeProj_apply e (Ico_subset_Icc_self hs),
    hL.planeProj_apply f (Ico_subset_Icc_self ht)] at h
  by_cases hef : e = f
  · subst hef
    obtain rfl := lineMap_injective ℝ (D.tail_ne_head e) h
    exact Or.inl ⟨he.symm.trans hf, w - z, by push_cast; linarith⟩
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = f) ∧
      ¬(D.overEdge c = f ∧ D.underEdge c = e)
  · exfalso
    have hme : lineMap (D.tail e) (D.head e) s ∈ segment ℝ (D.tail e) (D.head e) := by
      rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ (Ico_subset_Icc_self hs)
    have hmf : lineMap (D.tail e) (D.head e) s ∈ segment ℝ (D.tail f) (D.head f) := by
      rw [h, segment_eq_image_lineMap]; exact mem_image_of_mem _ (Ico_subset_Icc_self ht)
    obtain ⟨h1, h2⟩ := D.meet e f hef hc ⟨hme, hmf⟩
    have hstart : ∀ (g : Fin D.numEdges) (r : ℝ), r ∈ Ico (0 : ℝ) 1 →
        lineMap (D.tail g) (D.head g) r ∈ ({D.tail g, D.head g} : Set (ℝ × ℝ)) →
        lineMap (D.tail g) (D.head g) r = D.tail g := fun g r hr hg => hg.resolve_right fun h' =>
      hr.2.ne (lineMap_injective ℝ (D.tail_ne_head g) (h'.trans (lineMap_apply_one _ _).symm))
    have e1 := hstart e s hs h1
    rw [h] at h2
    have e2 := hstart f t ht h2
    rw [e1, e2] at h
    obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
    exact hef ((D.existsUnique_next q).unique hq.symm (h.symm.trans hq.symm))
  · push Not at hc
    obtain ⟨c, hc⟩ := hc
    by_cases h' : D.overEdge c = e ∧ D.underEdge c = f
    · refine Or.inr ⟨c, s, Ico_subset_Icc_self hs, t, Ico_subset_Icc_self ht, ?_, Or.inl ?_⟩
      · rw [h'.1, h'.2]; exact h
      · rw [h'.1, h'.2]; exact ⟨hsame, hsame'⟩
    · obtain ⟨h1, h2⟩ := hc (fun a b => h' ⟨a, b⟩)
      refine Or.inr ⟨c, t, Ico_subset_Icc_self ht, s, Ico_subset_Icc_self hs, ?_, Or.inr ?_⟩
      · rw [h1, h2]; exact h.symm
      · rw [h1, h2]; exact ⟨hsame', hsame⟩

omit hL

/-- The parameters of a crossing on its segments are inside them and unique. -/
theorem exists_crossParams (c : Fin D.numCrossings) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo (0 : ℝ) 1,
      lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
        lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) t =
          lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) t' → t = s ∧ t' = s' := by
  obtain ⟨p, hp, hp'⟩ := (D.crosses c).2
  have hcp : Placement.IsCrossPoint D c p :=
    ⟨openSegment_subset_segment ℝ _ _ hp, openSegment_subset_segment ℝ _ _ hp'⟩
  rw [openSegment_eq_image_lineMap] at hp hp'
  obtain ⟨s, hs, hse⟩ := hp
  obtain ⟨s', hs', hse'⟩ := hp'
  refine ⟨s, hs, s', hs', hse.trans hse'.symm, fun t ht t' ht' h => ?_⟩
  have hcq :
      Placement.IsCrossPoint D c (lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) t) :=
    ⟨by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht,
      by rw [h, segment_eq_image_lineMap]; exact mem_image_of_mem _ ht'⟩
  have he := Placement.crossPoint_unique hcq hcp
  exact ⟨lineMap_injective ℝ (D.tail_ne_head _) (he.trans hse.symm),
    lineMap_injective ℝ (D.tail_ne_head _) ((h.symm.trans he).trans hse'.symm)⟩

/-- A corner is on no segment but the two that end there. -/
theorem tail_notMem_segment {e f : Fin D.numEdges} (hfe : f ≠ e) (hf : D.succEdge f ≠ e) :
    D.tail e ∉ segment ℝ (D.tail f) (D.head f) := by
  intro hmem
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = f) ∧
      ¬(D.overEdge c = f ∧ D.underEdge c = e)
  · obtain ⟨-, h2⟩ := D.meet e f (Ne.symm hfe) hc ⟨left_mem_segment ℝ _ _, hmem⟩
    rcases h2 with h2 | h2
    · obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
      exact hfe ((D.existsUnique_next q).unique (h2.symm.trans hq.symm) hq.symm)
    · exact hf ((D.existsUnique_next f).unique (D.tail_succEdge f) h2)
  · push Not at hc
    obtain ⟨c, hc⟩ := hc
    rw [segment_eq_image_lineMap] at hmem
    obtain ⟨t, ht, hte⟩ := hmem
    obtain ⟨s, hs, s', hs', -, huniq⟩ := exists_crossParams c
    by_cases h' : D.overEdge c = e ∧ D.underEdge c = f
    · obtain ⟨h1, h2⟩ := h'
      have := huniq 0 ⟨le_rfl, zero_le_one⟩ t ht (by rw [h1, h2, lineMap_apply_zero, hte])
      exact hs.1.ne this.1
    · obtain ⟨h1, h2⟩ := hc (fun a b => h' ⟨a, b⟩)
      have := huniq t ht 0 ⟨le_rfl, zero_le_one⟩ (by rw [h1, h2, lineMap_apply_zero, hte])
      exact hs'.1.ne this.2

/-- Corners keep a distance from the segments that do not end there and from each other. -/
theorem exists_clearance (D : DrawnDiagram) :
    ∃ ρ > 0, ∀ e f : Fin D.numEdges, ∀ x,
      dist x (D.tail e) < ρ →
        (f ≠ e → ρ ≤ dist x (D.tail f)) ∧
          (x ∈ segment ℝ (D.tail f) (D.head f) → f = e ∨ D.succEdge f = e) := by
  classical
  have hsep : ∀ q : Fin D.numEdges × Fin D.numEdges, ∃ c > 0,
      (q.2 ≠ q.1 → 2 * c ≤ dist (D.tail q.1) (D.tail q.2)) ∧
        (q.2 ≠ q.1 → D.succEdge q.2 ≠ q.1 →
          ∀ y ∈ segment ℝ (D.tail q.2) (D.head q.2), 2 * c ≤ dist (D.tail q.1) y) := by
    rintro ⟨e, f⟩
    by_cases hfe : f = e
    · exact ⟨1, one_pos, fun h => absurd hfe h, fun h => absurd hfe h⟩
    have hd : 0 < dist (D.tail e) (D.tail f) := dist_pos.2 fun h => by
      obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
      exact hfe ((D.existsUnique_next q).unique (h.symm.trans hq.symm) hq.symm)
    by_cases hf : D.succEdge f = e
    · exact ⟨dist (D.tail e) (D.tail f) / 2, half_pos hd, fun _ => by linarith,
        fun _ h => absurd hf h⟩
    have hcl : IsClosed (segment ℝ (D.tail f) (D.head f)) := by
      rw [← convexHull_pair]
      exact ((toFinite _).isCompact_convexHull ℝ).isClosed
    have hpos := (hcl.notMem_iff_infDist_pos ⟨_, left_mem_segment ℝ _ _⟩).1
      (tail_notMem_segment hfe hf)
    refine ⟨Metric.infDist (D.tail e) (segment ℝ (D.tail f) (D.head f)) / 2, half_pos hpos,
      fun _ => ?_, fun _ _ y hy => ?_⟩
    · linarith [Metric.infDist_le_dist_of_mem (x := D.tail e)
        (left_mem_segment ℝ (D.tail f) (D.head f))]
    · linarith [Metric.infDist_le_dist_of_mem (x := D.tail e) hy]
  choose c hc hc1 hc2 using hsep
  obtain ⟨ρ, hρ, hle⟩ : ∃ ρ > 0, ∀ q, ρ ≤ c q := by
    rcases isEmpty_or_nonempty (Fin D.numEdges × Fin D.numEdges) with h | h
    · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
    · obtain ⟨q, -, hq⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
      exact ⟨c q, hc q, fun q' => hq q' (Finset.mem_univ q')⟩
  refine ⟨ρ, hρ, fun e f x hx => ⟨fun hfe => ?_, fun hxf => ?_⟩⟩
  · linarith [hc1 (e, f) hfe, hle (e, f), dist_triangle_left (D.tail e) (D.tail f) x]
  · by_contra h
    push Not at h
    linarith [hc2 (e, f) h.1 h.2 x hxf, hle (e, f), dist_comm x (D.tail e)]

end FloerLinks.SphereLoops
