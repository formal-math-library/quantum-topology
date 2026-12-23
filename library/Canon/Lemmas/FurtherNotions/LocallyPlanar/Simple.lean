/-
Subdividing twice gives a triangulation without two edges between the same vertices.
-/
import Canon.Lemmas.Surface.Barycentric

/-!
# The second barycentric subdivision

In a barycentric subdivision every edge joins the centre of a triangle to a corner or to the middle
of a side, or the middle of an edge to one of its ends.  When the two ends of every edge of the
triangulation differ, an edge of the subdivision is determined by its ends.

## Main results

* `FurtherNotions.LocallyPlanar.exists_simple`: a triangulation by closed triangles whose edges have two
  different ends has a subdivision in which, besides, different edges have different pairs of ends.
-/

open Set Surface

namespace FurtherNotions.LocallyPlanar

variable {Sbar F E : Type*} [TopologicalSpace Sbar] {P : Set Sbar}

/-- The two ends of a side of a triangle. -/
def sideEnds (T : PuncturedIdealTriangulation Sbar P F E) (f : F) (k : Fin 3) : Set Sbar :=
  {T.faceMap f (triangleCorner k), T.faceMap f (triangleCorner (k + 1))}

/-- Sides on one edge have the same ends. -/
theorem sideEnds_eq (T : PuncturedIdealTriangulation Sbar P F E) {f g : F} {k l : Fin 3}
    (h : T.side f k = T.side g l) : sideEnds T f k = sideEnds T g l := by
  by_cases hne : (f, k) = (g, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    rfl
  have hk := Bary.fin3_ne k
  have hl := Bary.fin3_ne l
  have h1 : T.faceMap f (triangleCorner k) = T.faceMap g (triangleCorner (l + 1)) :=
    congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued ⟨k, l, hne, h, by
      simp [triangleCorner_apply, hk, hl, hl.1.symm]⟩)
  have h2 : T.faceMap f (triangleCorner (k + 1)) = T.faceMap g (triangleCorner l) :=
    congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued ⟨k, l, hne, h, by
      simp [triangleCorner_apply, hk, hl, hk.1.symm]⟩)
  rw [sideEnds, sideEnds, h1, h2, pair_comm]

/-- A point inside a triangle is the image of no point of another triangle. -/
theorem eq_of_faceMap_eq (T : PuncturedIdealTriangulation Sbar P F E) {f g : F}
    {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i)
    (h : T.faceMap f x = T.faceMap g y) : f = g := by
  have hx1 : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
    rintro ⟨i, hi⟩
    have := hx (i + 1)
    rw [eq_triangleCorner hi, triangleCorner_apply, if_neg (Bary.fin3_ne i).1] at this
    exact lt_irrefl _ this
  have hy1 : ¬ ∃ i, (y : Fin 3 → ℝ) i = 1 := fun hy =>
    hx1 ((T.faceMap_mem_iff f x).1 (h ▸ (T.faceMap_mem_iff g y).2 hy))
  exact (T.toIdealTriangulation.eq_of_faceMap_eq_of_pos (x := ofSimplex x hx1)
    (x' := ofSimplex y hy1) hx (Subtype.ext h)).1

/-- Two sides with a common point off the corners lie on one edge. -/
theorem side_eq_of_faceMap_eq (T : PuncturedIdealTriangulation Sbar P F E) {f g : F} {k l : Fin 3}
    {x y : stdSimplex ℝ (Fin 3)} (hx1 : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1)
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : T.faceMap f x = T.faceMap g y) : T.side f k = T.side g l := by
  have hy1 : ¬ ∃ i, (y : Fin 3 → ℝ) i = 1 := fun hy =>
    hx1 ((T.faceMap_mem_iff f x).1 (h ▸ (T.faceMap_mem_iff g y).2 hy))
  by_contra hne
  refine disjoint_left.1 (T.toIdealTriangulation.edgeSet_disjoint hne)
    (T.toIdealTriangulation.faceMap_mem_edgeSet (x := ofSimplex x hx1) hx) ?_
  exact ⟨g, l, ofSimplex y hy1, rfl, hy, Subtype.ext h.symm⟩

/-- When the two ends of every side differ, the corners of a triangle are three different points. -/
theorem corner_ne {T : PuncturedIdealTriangulation Sbar P F E}
    (hT : ∀ f k, T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner (k + 1))) (f : F)
    {k l : Fin 3} (hkl : k ≠ l) :
    T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner l) := by
  have h2 : ∀ {k l : Fin 3}, k ≠ l → l = k + 1 ∨ k = l + 1 := by decide
  obtain rfl | rfl := h2 hkl
  · exact hT f k
  · exact (hT f l).symm

/-- When the two ends of every side differ, the sides of a triangle lie on three edges. -/
theorem side_injective {T : PuncturedIdealTriangulation Sbar P F E}
    (hT : ∀ f k, T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner (k + 1))) (f : F) :
    Function.Injective (T.side f) := by
  have h3 : ∀ {k l : Fin 3}, k ≠ l → ∃ i, (i = k ∨ i = k + 1) ∧ i ≠ l ∧ i ≠ l + 1 := by decide
  intro k l hkl
  by_contra hne
  obtain ⟨i, hi, hil, hil'⟩ := h3 hne
  have hmem : T.faceMap f (triangleCorner i) ∈ sideEnds T f l := by
    rw [← sideEnds_eq T hkl]
    obtain rfl | rfl := hi
    exacts [.inl rfl, .inr rfl]
  obtain h | h := hmem
  exacts [corner_ne hT f hil h, corner_ne hT f hil' h]

/-- The middle of a side of the closed triangle. -/
noncomputable def middle (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  Bary.place (k, false) (triangleCorner 1)

/-- The centre of the closed triangle. -/
noncomputable def centre : stdSimplex ℝ (Fin 3) :=
  Bary.place (0, false) (triangleCorner 2)

/-- The corners of the pieces are the corners of the triangle, the middles and the centre. -/
theorem place_corner (k : Fin 3) :
    Bary.place (k, false) (triangleCorner 0) = triangleCorner k ∧
      Bary.place (k, false) (triangleCorner 2) = centre ∧
      Bary.place (k, true) (triangleCorner 0) = middle k ∧
      Bary.place (k, true) (triangleCorner 1) = triangleCorner (k + 1) ∧
      Bary.place (k, true) (triangleCorner 2) = centre := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine Bary.simplex_ext 0 ?_ ?_ ?_ <;> fin_cases k <;>
    simp [Bary.place, Bary.point, centre, middle, triangleCorner_apply]

/-- The sum of the squares of the coordinates separates corners, middles and centres. -/
theorem sum_sq_eq {T : PuncturedIdealTriangulation Sbar P F E} {f g : F}
    {x y : stdSimplex ℝ (Fin 3)} (h : T.faceMap f x = T.faceMap g y) :
    ∑ i, (x : Fin 3 → ℝ) i ^ 2 = ∑ i, (y : Fin 3 → ℝ) i ^ 2 :=
  congrArg (Bary.squares T.side) (T.toHomeomorph.injective h)

/-- **The second subdivision.**  When the two ends of every side of a triangulation by closed
triangles differ, there is one with more vertices in which, besides, sides with the same ends lie on
one edge. -/
theorem exists_simple [T2Space Sbar] (T : PuncturedIdealTriangulation Sbar P F E)
    (hT : ∀ f k, T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner (k + 1))) :
    ∃ (V : Set Sbar)
      (T' : PuncturedIdealTriangulation Sbar V (F × Fin 3 × Bool)
        ((E × Bool) ⊕ (F × Fin 3 × Bool))),
      P ⊆ V ∧ (∀ f k, T'.faceMap f (triangleCorner k) ≠ T'.faceMap f (triangleCorner (k + 1))) ∧
        ∀ f k g l, sideEnds T' f k = sideEnds T' g l → T'.side f k = T'.side g l := by
  have : ∀ e, Nonempty {q : F × Fin 3 // T.side q.1 q.2 = e} := fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨⟨(f, k), h⟩⟩
  obtain ⟨V, T', hV, hs, hT'⟩ := T.exists_subdivision
  -- an edge joins a point `a e` to a point `b e` of another kind
  let r := Bary.rep T.side
  let a : (E × Bool) ⊕ (F × Fin 3 × Bool) → F × stdSimplex ℝ (Fin 3) := Sum.elim
    (fun e => ((r e.1).1, triangleCorner (if e.2 then (r e.1).2 else (r e.1).2 + 1)))
    fun p => (p.1, if p.2.2 then triangleCorner p.2.1 else middle p.2.1)
  let b : (E × Bool) ⊕ (F × Fin 3 × Bool) → F × stdSimplex ℝ (Fin 3) := Sum.elim
    (fun e => ((r e.1).1, middle (r e.1).2)) fun p => (p.1, centre)
  have hends : ∀ e, ∃ f k, T'.side f k = e ∧
      sideEnds T' f k = {T.faceMap (a e).1 (a e).2, T.faceMap (b e).1 (b e).2} := by
    have h3 : (2 : Fin 3) + 1 = 0 := rfl
    rintro (⟨e, _ | _⟩ | ⟨f, k, _ | _⟩)
    · refine ⟨((r e).1, (r e).2, true), 0, by simp [hs, Bary.subSide, Bary.side_rep, r], ?_⟩
      simp [sideEnds, hT', place_corner, a, b, pair_comm]
    · refine ⟨((r e).1, (r e).2, false), 0, by simp [hs, Bary.subSide, Bary.side_rep, r], ?_⟩
      simp [sideEnds, hT', place_corner, a, b, middle]
    · refine ⟨(f, k, false), 1, by simp [hs, Bary.subSide], ?_⟩
      simp [sideEnds, hT', place_corner, a, b, middle]
    · refine ⟨(f, k, false), 2, by simp [hs, Bary.subSide], ?_⟩
      simp [sideEnds, hT', place_corner, a, b, h3, pair_comm]
  -- the kinds
  let w (x : stdSimplex ℝ (Fin 3)) : ℝ := ∑ i, (x : Fin 3 → ℝ) i ^ 2
  have hw1 : ∀ k, w (triangleCorner k) = 1 := fun k => by
    fin_cases k <;> simp [w, Fin.sum_univ_three, triangleCorner_apply]
  have hw2 : ∀ k, w (middle k) = 1 / 2 := fun k => by
    fin_cases k <;> simp [w, middle, Fin.sum_univ_three, triangleCorner_apply, Bary.place,
      Bary.point] <;> norm_num
  have hw3 : w centre = 1 / 3 := by
    simp [w, centre, Fin.sum_univ_three, triangleCorner_apply, Bary.place, Bary.point]
    norm_num
  have hwab : ∀ e, w (b e).2 < w (a e).2 := by
    rintro (⟨e, _ | _⟩ | ⟨f, k, _ | _⟩) <;> simp [a, b, hw1, hw2, hw3] <;> norm_num
  refine ⟨V, T', hV, fun f k h => ?_, fun f k g l h => ?_⟩
  · rw [hT', hT'] at h
    exact Bary.mk_place_corner_ne T.side f k (T.toHomeomorph.injective h)
  obtain ⟨f', k', hf, he⟩ := hends (T'.side f k)
  obtain ⟨g', l', hg, he'⟩ := hends (T'.side g l)
  rw [← sideEnds_eq T' hf, he, ← sideEnds_eq T' hg, he', pair_eq_pair_iff] at h
  generalize T'.side f k = e at h
  generalize T'.side g l = e' at h
  obtain ⟨hA, hB⟩ | ⟨hA, hB⟩ := h
  swap
  · exact absurd ((hwab e).trans_eq (sum_sq_eq hA)) (by
      have := (hwab e').trans_eq (sum_sq_eq hB.symm)
      exact this.not_gt)
  have hm : ∀ k, ¬ ∃ i, (middle k : Fin 3 → ℝ) i = 1 := fun k ⟨i, hi⟩ => by
    have := hw2 k
    rw [eq_triangleCorner hi, hw1] at this
    norm_num at this
  have hm2 : ∀ k : Fin 3, (middle k : Fin 3 → ℝ) (k + 2) = 0 := fun k => by
    simp [middle, Bary.place, triangleCorner_apply]
  obtain ⟨e, c⟩ | ⟨f, k, c⟩ := e <;> obtain ⟨e', c'⟩ | ⟨g, l, c'⟩ := e'
  · -- the halves of an edge
    obtain rfl : e = e' := (Bary.side_rep T.side e).symm.trans
      ((side_eq_of_faceMap_eq T (hm _) (hm2 _) (hm2 _) hB).trans (Bary.side_rep T.side e'))
    cases c <;> cases c'
    exacts [rfl, absurd hA.symm (hT _ _), absurd hA (hT _ _), rfl]
  · exact absurd (sum_sq_eq hB) (by
      show w (middle _) ≠ w centre
      rw [hw2, hw3]
      norm_num)
  · exact absurd (sum_sq_eq hB) (by
      show w centre ≠ w (middle _)
      rw [hw2, hw3]
      norm_num)
  · -- the segments from a centre
    have hc : ∀ i, 0 < (centre : Fin 3 → ℝ) i := fun i => by
      fin_cases i <;> simp [centre, Bary.place, Bary.point, triangleCorner_apply]
    obtain rfl : f = g := eq_of_faceMap_eq T hc hB
    have hkl : k = l ∧ c = c' := by
      cases c <;> cases c'
      · exact ⟨side_injective hT f (side_eq_of_faceMap_eq T (hm _) (hm2 _) (hm2 _) hA), rfl⟩
      · exact absurd (sum_sq_eq hA) (by
          show w (middle _) ≠ w (triangleCorner _)
          rw [hw1, hw2]
          norm_num)
      · exact absurd (sum_sq_eq hA) (by
          show w (triangleCorner _) ≠ w (middle _)
          rw [hw1, hw2]
          norm_num)
      · exact ⟨by_contra fun h => corner_ne hT f h hA, rfl⟩
    rw [hkl.1, hkl.2]

end FurtherNotions.LocallyPlanar
