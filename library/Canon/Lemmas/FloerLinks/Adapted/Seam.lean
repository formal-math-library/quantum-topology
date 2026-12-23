/-
The diagram glued from the outside of one diagram and the inside of another.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Gluing diagrams along a rim

The segments of a diagram outside a strictly convex disc and those of another diagram in it make
one diagram when they fit along the rim: each segment that reaches the rim does so at an end, and
where one side stops the other starts.

## Main definitions

* `FloerLinks.Adapted.Seam`: the two diagrams fit along the rim.
* `FloerLinks.Adapted.Seam.glue`: the glued diagram.

## Main results

* `FloerLinks.Adapted.Seam.agreeOutside`: it agrees with the first outside the disc.
* `FloerLinks.Adapted.Seam.touchesRimAtEnds`: and reaches the rim only where it leaves the disc.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.Adapted

variable {D E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m k : ℕ} {ι : Fin k → Fin E.numCrossings}

/-- The part of `D` outside the disc and the part of `E` in it fit along the rim, the first `m`
crossings of `D` being outside and the crossings `ι` of `E` inside. -/
structure Seam (D E : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (ι : Fin k → Fin E.numCrossings) : Prop where
  strictConvex : StrictConvex ℝ U
  outer : FitsDisc D U m
  segment_inner : ∀ f, InDisc E U f ∨ segment ℝ (E.tail f) (E.head f) ∩ interior U = ∅
  injective : Function.Injective ι
  corners_inner : ∀ j, corners E (ι j) ⊆ U
  covers : ∀ x, InDisc E U (E.overEdge x) ∨ InDisc E U (E.underEdge x) → x ∈ range ι
  ends : ∀ e, ¬InDisc D U e → ∀ x ∈ segment ℝ (D.tail e) (D.head e), x ∈ U →
    x ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ))
  outer_head : ∀ e, ¬InDisc D U e → D.head e ∈ U →
    (∃ f, InDisc E U f ∧ E.tail f = D.head e) ∧
      ∀ e', ¬InDisc D U e' → D.tail e' ≠ D.head e
  outer_tail : ∀ e, ¬InDisc D U e → D.tail e ∈ U →
    (∃ f, InDisc E U f ∧ E.head f = D.tail e) ∧
      ∀ e', ¬InDisc D U e' → D.head e' ≠ D.tail e
  inner_head : ∀ f, InDisc E U f → E.head f ∉ interior U →
    (∃ e, ¬InDisc D U e ∧ D.tail e = E.head f) ∧ ∀ f', InDisc E U f' → E.tail f' ≠ E.head f
  inner_tail : ∀ f, InDisc E U f → E.tail f ∉ interior U →
    (∃ e, ¬InDisc D U e ∧ D.head e = E.tail f) ∧ ∀ f', InDisc E U f' → E.head f' ≠ E.tail f

/-- The segments of the glued diagram. -/
abbrev GluedEdge (D E : DrawnDiagram) (U : Set (ℝ × ℝ)) : Type :=
  {e // ¬InDisc D U e} ⊕ {f // InDisc E U f}

/-- The start of a segment of the glued diagram. -/
def gluedTail : GluedEdge D E U → ℝ × ℝ :=
  Sum.elim (fun e => D.tail e.1) fun f => E.tail f.1

/-- The end of a segment of the glued diagram. -/
def gluedHead : GluedEdge D E U → ℝ × ℝ :=
  Sum.elim (fun e => D.head e.1) fun f => E.head f.1

open Classical in
/-- The numbering of the segments of the glued diagram. -/
def edgeEquiv (D E : DrawnDiagram) (U : Set (ℝ × ℝ)) :
    Fin (Fintype.card (GluedEdge D E U)) ≃ GluedEdge D E U :=
  (Fintype.equivFin (GluedEdge D E U)).symm

namespace Seam

variable (S : Seam D E U m ι)
include S

/-- A point of a segment outside is not in the interior. -/
theorem notMem_interior {e : Fin D.numEdges} (he : ¬InDisc D U e) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) : x ∉ interior U :=
  notMem_interior_of_not_inDisc S.outer he hx

/-- A crossing outside joins segments that are not in the disc. -/
theorem not_inDisc_outer (x : Fin m) :
    ¬InDisc D U (D.overEdge (Fin.castLE S.outer.1 x)) ∧
      ¬InDisc D U (D.underEdge (Fin.castLE S.outer.1 x)) := by
  have key : ∀ e, ({D.tail e, D.head e} : Set (ℝ × ℝ)) ⊆ corners D (Fin.castLE S.outer.1 x) →
      ¬InDisc D U e := fun e hsub hin => by
    obtain ⟨y, hy⟩ : (openSegment ℝ (D.tail e) (D.head e)).Nonempty :=
      ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    have h1 := S.strictConvex.openSegment_subset hin.1 hin.2 (D.tail_ne_head e) hy
    have h2 : y ∈ convexHull ℝ (corners D (Fin.castLE S.outer.1 x)) :=
      convexHull_mono hsub (convexHull_pair (𝕜 := ℝ) (D.tail e) (D.head e) ▸
        openSegment_subset_segment ℝ _ _ hy)
    exact eq_empty_iff_forall_notMem.1 (S.outer.2.2.1 _ x.2) y ⟨h2, h1⟩
  exact ⟨key _ (by simp [corners, insert_subset_iff]),
    key _ (by simp [corners, insert_subset_iff])⟩

/-- A crossing inside joins segments in the disc. -/
theorem inDisc_inner (j : Fin k) :
    InDisc E U (E.overEdge (ι j)) ∧ InDisc E U (E.underEdge (ι j)) := by
  have h := S.corners_inner j
  exact ⟨⟨h (by simp [corners]), h (by simp [corners])⟩,
    ⟨h (by simp [corners]), h (by simp [corners])⟩⟩

/-- The over segment of a crossing of the glued diagram. -/
def over : Fin m ⊕ Fin k → GluedEdge D E U :=
  Sum.map (fun x => ⟨_, (S.not_inDisc_outer x).1⟩) fun j => ⟨_, (S.inDisc_inner j).1⟩

/-- The under segment of a crossing of the glued diagram. -/
def under : Fin m ⊕ Fin k → GluedEdge D E U :=
  Sum.map (fun x => ⟨_, (S.not_inDisc_outer x).2⟩) fun j => ⟨_, (S.inDisc_inner j).2⟩

omit S in
/-- A segment is not a point. -/
theorem gluedTail_ne_gluedHead : ∀ a : GluedEdge D E U, gluedTail a ≠ gluedHead a
  | .inl e => D.tail_ne_head e.1
  | .inr f => E.tail_ne_head f.1

/-- Each segment is followed by one segment. -/
theorem existsUnique_next : ∀ a : GluedEdge D E U,
    ∃! b : GluedEdge D E U, gluedTail b = gluedHead a := by
  rintro (⟨e, he⟩ | ⟨f, hf⟩)
  · by_cases hU : D.head e ∈ U
    · obtain ⟨⟨f, hf, hfe⟩, hno⟩ := S.outer_head e he hU
      refine ⟨.inr ⟨f, hf⟩, hfe, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) h
      · exact absurd h (hno e' he')
      · exact congrArg Sum.inr (Subtype.ext (E.tail_injective (Eq.trans h hfe.symm)))
    · obtain ⟨e', he'⟩ := (D.existsUnique_next e).exists
      refine ⟨.inl ⟨e', fun h => hU (he' ▸ h.1)⟩, he', ?_⟩
      rintro (⟨e'', he''⟩ | ⟨f', hf'⟩) h
      · exact congrArg Sum.inl (Subtype.ext (D.tail_injective (Eq.trans h he'.symm)))
      · exact absurd ((show E.tail f' = D.head e from h) ▸ hf'.1) hU
  · by_cases hU : E.head f ∈ interior U
    · obtain ⟨f', hf'⟩ := (E.existsUnique_next f).exists
      have hin : InDisc E U f' := (S.segment_inner f').resolve_right fun h =>
        eq_empty_iff_forall_notMem.1 h _ ⟨left_mem_segment ℝ _ _, hf' ▸ hU⟩
      refine ⟨.inr ⟨f', hin⟩, hf', ?_⟩
      rintro (⟨e, he⟩ | ⟨f'', hf''⟩) h
      · exact absurd ((show D.tail e = E.head f from h) ▸ hU)
          (S.notMem_interior he (left_mem_segment ℝ _ _))
      · exact congrArg Sum.inr (Subtype.ext (E.tail_injective (Eq.trans h hf'.symm)))
    · obtain ⟨⟨e, he, hef⟩, hno⟩ := S.inner_head f hf hU
      refine ⟨.inl ⟨e, he⟩, hef, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) h
      · exact congrArg Sum.inl (Subtype.ext (D.tail_injective (Eq.trans h hef.symm)))
      · exact absurd h (hno f' hf')

/-- Each segment is preceded by one segment. -/
theorem existsUnique_prev : ∀ a : GluedEdge D E U,
    ∃! b : GluedEdge D E U, gluedHead b = gluedTail a := by
  rintro (⟨e, he⟩ | ⟨f, hf⟩)
  · by_cases hU : D.tail e ∈ U
    · obtain ⟨⟨f, hf, hfe⟩, hno⟩ := S.outer_tail e he hU
      refine ⟨.inr ⟨f, hf⟩, hfe, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) h
      · exact absurd h (hno e' he')
      · exact congrArg Sum.inr (Subtype.ext (E.head_injective (Eq.trans h hfe.symm)))
    · obtain ⟨e', he'⟩ := (D.existsUnique_prev e).exists
      refine ⟨.inl ⟨e', fun h => hU (he' ▸ h.2)⟩, he', ?_⟩
      rintro (⟨e'', he''⟩ | ⟨f', hf'⟩) h
      · exact congrArg Sum.inl (Subtype.ext (D.head_injective (Eq.trans h he'.symm)))
      · exact absurd ((show E.head f' = D.tail e from h) ▸ hf'.2) hU
  · by_cases hU : E.tail f ∈ interior U
    · obtain ⟨f', hf'⟩ := (E.existsUnique_prev f).exists
      have hin : InDisc E U f' := (S.segment_inner f').resolve_right fun h =>
        eq_empty_iff_forall_notMem.1 h _ ⟨right_mem_segment ℝ _ _, hf' ▸ hU⟩
      refine ⟨.inr ⟨f', hin⟩, hf', ?_⟩
      rintro (⟨e, he⟩ | ⟨f'', hf''⟩) h
      · exact absurd ((show D.head e = E.tail f from h) ▸ hU)
          (S.notMem_interior he (right_mem_segment ℝ _ _))
      · exact congrArg Sum.inr (Subtype.ext (E.head_injective (Eq.trans h hf'.symm)))
    · obtain ⟨⟨e, he, hef⟩, hno⟩ := S.inner_tail f hf hU
      refine ⟨.inl ⟨e, he⟩, hef, ?_⟩
      rintro (⟨e', he'⟩ | ⟨f', hf'⟩) h
      · exact congrArg Sum.inl (Subtype.ext (D.head_injective (Eq.trans h hef.symm)))
      · exact absurd h (hno f' hf')

/-- The glued crossings join distinct segments. -/
theorem crossing_injective : Function.Injective (Sum.elim S.over S.under) := by
  have hl : Function.Injective (Fin.castLE S.outer.1) := Fin.castLE_injective _
  rintro ((x | j) | (x | j)) ((y | i) | (y | i)) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, over, under, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at h
  · rw [hl (Sum.inl_injective (D.crossing_injective (a₁ := .inl _) (a₂ := .inl _) h))]
  · exact absurd (D.crossing_injective (a₁ := .inl _) (a₂ := .inr _) h) Sum.inl_ne_inr
  · rw [S.injective (Sum.inl_injective (E.crossing_injective (a₁ := .inl _) (a₂ := .inl _) h))]
  · exact absurd (E.crossing_injective (a₁ := .inl _) (a₂ := .inr _) h) Sum.inl_ne_inr
  · exact absurd (D.crossing_injective (a₁ := .inr _) (a₂ := .inl _) h) Sum.inr_ne_inl
  · rw [hl (Sum.inr_injective (D.crossing_injective (a₁ := .inr _) (a₂ := .inr _) h))]
  · exact absurd (E.crossing_injective (a₁ := .inr _) (a₂ := .inl _) h) Sum.inr_ne_inl
  · rw [S.injective (Sum.inr_injective (E.crossing_injective (a₁ := .inr _) (a₂ := .inr _) h))]

/-- An outside segment and an inside one share ends only. -/
theorem meet_seam {e : Fin D.numEdges} (he : ¬InDisc D U e) {f : Fin E.numEdges}
    (hf : InDisc E U f) {x : ℝ × ℝ} (hx : x ∈ segment ℝ (D.tail e) (D.head e))
    (hx' : x ∈ segment ℝ (E.tail f) (E.head f)) :
    x ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)) ∧ x ∈ ({E.tail f, E.head f} : Set (ℝ × ℝ)) :=
  ⟨S.ends e he x hx (S.strictConvex.convex.segment_subset hf.1 hf.2 hx'),
    mem_of_mem_convexHull_of_notMem_interior S.strictConvex
      (insert_subset hf.1 (singleton_subset_iff.2 hf.2))
      (convexHull_pair (𝕜 := ℝ) (E.tail f) (E.head f) ▸ hx') (S.notMem_interior he hx)⟩

/-- Segments that form no glued crossing meet at ends only. -/
theorem meet : ∀ a b : GluedEdge D E U, a ≠ b →
    (∀ x, ¬(S.over x = a ∧ S.under x = b) ∧ ¬(S.over x = b ∧ S.under x = a)) →
    segment ℝ (gluedTail a) (gluedHead a) ∩ segment ℝ (gluedTail b) (gluedHead b) ⊆
      ({gluedTail a, gluedHead a} : Set (ℝ × ℝ)) ∩ {gluedTail b, gluedHead b} := by
  rintro (⟨e, he⟩ | ⟨f, hf⟩) (⟨e', he'⟩ | ⟨f', hf'⟩) hne hno
  · refine D.meet e e' (fun h => hne (congrArg Sum.inl (Subtype.ext h))) fun x => ?_
    by_cases hx : (x : ℕ) < m
    · refine ⟨fun h => (hno (.inl ⟨x, hx⟩)).1 ?_, fun h => (hno (.inl ⟨x, hx⟩)).2 ?_⟩ <;>
        exact ⟨congrArg Sum.inl (Subtype.ext h.1), congrArg Sum.inl (Subtype.ext h.2)⟩
    · obtain ⟨h1, h2⟩ := S.outer.2.2.2 x (not_lt.1 hx)
      exact ⟨fun h => he (h.1 ▸ h1), fun h => he (h.2 ▸ h2)⟩
  · exact fun x hx => S.meet_seam he hf' hx.1 hx.2
  · exact fun x hx => (S.meet_seam he' hf hx.2 hx.1).symm
  · refine E.meet f f' (fun h => hne (congrArg Sum.inr (Subtype.ext h))) fun x => ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, rfl⟩ := S.covers x (.inl (h.1 ▸ hf))
      exact (hno (.inr j)).1
        ⟨congrArg Sum.inr (Subtype.ext h.1), congrArg Sum.inr (Subtype.ext h.2)⟩
    · obtain ⟨j, rfl⟩ := S.covers x (.inl (h.1 ▸ hf'))
      exact (hno (.inr j)).2
        ⟨congrArg Sum.inr (Subtype.ext h.1), congrArg Sum.inr (Subtype.ext h.2)⟩

/-- The ends of a glued crossing. -/
def gluedCorners (x : Fin m ⊕ Fin k) : Set (ℝ × ℝ) :=
  {gluedTail (S.over x), gluedHead (S.over x), gluedTail (S.under x), gluedHead (S.under x)}

/-- A point of the rim that is an end of a segment inside and lies in the quadrilateral of a
crossing outside is a corner of it. -/
theorem mem_gluedCorners_outer (x : Fin m) {y : ℝ × ℝ}
    (hy : y ∈ convexHull ℝ (S.gluedCorners (.inl x))) {f : Fin E.numEdges} (hf : InDisc E U f)
    (hye : y ∈ ({E.tail f, E.head f} : Set (ℝ × ℝ))) (hny : y ∉ interior U) :
    y ∈ S.gluedCorners (.inl x) := by
  obtain ⟨e', -, he'⟩ : ∃ e', ¬InDisc D U e' ∧ y ∈ ({D.tail e', D.head e'} : Set (ℝ × ℝ)) := by
    rcases hye with rfl | rfl
    · obtain ⟨⟨e', he', h⟩, -⟩ := S.inner_tail f hf hny
      exact ⟨e', he', .inr h.symm⟩
    · obtain ⟨⟨e', he', h⟩, -⟩ := S.inner_head f hf hny
      exact ⟨e', he', .inl h.symm⟩
  by_cases ho : e' = D.overEdge (Fin.castLE S.outer.1 x)
  · subst ho
    rcases he' with h | h <;> simp_all [gluedCorners, gluedTail, gluedHead, over, under]
  by_cases hu : e' = D.underEdge (Fin.castLE S.outer.1 x)
  · subst hu
    rcases he' with h | h <;> simp_all [gluedCorners, gluedTail, gluedHead, over, under]
  exact (D.quad_edge _ e' ho hu ⟨hy, segment_pair_subset he'⟩).1

/-- A point in quadrilaterals of crossings on both sides is a corner of both. -/
theorem mem_gluedCorners_both (x : Fin m) (j : Fin k) {y : ℝ × ℝ}
    (hy : y ∈ convexHull ℝ (S.gluedCorners (.inl x)))
    (hy' : y ∈ convexHull ℝ (S.gluedCorners (.inr j))) :
    y ∈ S.gluedCorners (.inl x) ∩ S.gluedCorners (.inr j) := by
  have hny : y ∉ interior U := fun h =>
    eq_empty_iff_forall_notMem.1 (S.outer.2.2.1 (Fin.castLE S.outer.1 x) x.2) y ⟨hy, h⟩
  have hyc : y ∈ corners E (ι j) :=
    mem_of_mem_convexHull_of_notMem_interior S.strictConvex (S.corners_inner j) hy' hny
  obtain ⟨f, hf, hye⟩ : ∃ f, InDisc E U f ∧ y ∈ ({E.tail f, E.head f} : Set (ℝ × ℝ)) := by
    rcases hyc with h | h | h | h
    exacts [⟨_, (S.inDisc_inner j).1, .inl h⟩, ⟨_, (S.inDisc_inner j).1, .inr h⟩,
      ⟨_, (S.inDisc_inner j).2, .inl h⟩, ⟨_, (S.inDisc_inner j).2, .inr h⟩]
  exact ⟨S.mem_gluedCorners_outer x hy hf hye hny, hyc⟩

/-- The quadrilateral of a glued crossing meets other segments at ends only. -/
theorem quad_edge : ∀ (x : Fin m ⊕ Fin k) (a : GluedEdge D E U), a ≠ S.over x → a ≠ S.under x →
    convexHull ℝ (S.gluedCorners x) ∩ segment ℝ (gluedTail a) (gluedHead a) ⊆
      S.gluedCorners x ∩ {gluedTail a, gluedHead a} := by
  rintro (x | j) (⟨e, he⟩ | ⟨f, hf⟩) h1 h2 y ⟨hy, hy'⟩
  · exact D.quad_edge _ e (fun h => h1 (congrArg Sum.inl (Subtype.ext h)))
      (fun h => h2 (congrArg Sum.inl (Subtype.ext h))) ⟨hy, hy'⟩
  · have hny : y ∉ interior U := fun h =>
      eq_empty_iff_forall_notMem.1 (S.outer.2.2.1 (Fin.castLE S.outer.1 x) x.2) y ⟨hy, h⟩
    have hye : y ∈ ({E.tail f, E.head f} : Set (ℝ × ℝ)) :=
      mem_of_mem_convexHull_of_notMem_interior S.strictConvex
        (insert_subset hf.1 (singleton_subset_iff.2 hf.2))
        (convexHull_pair (𝕜 := ℝ) (E.tail f) (E.head f) ▸ hy') hny
    exact ⟨S.mem_gluedCorners_outer x hy hf hye hny, hye⟩
  · exact ⟨mem_of_mem_convexHull_of_notMem_interior S.strictConvex (S.corners_inner j) hy
        (S.notMem_interior he hy'),
      S.ends e he y hy' (convexHull_min (S.corners_inner j) S.strictConvex.convex hy)⟩
  · exact E.quad_edge _ f (fun h => h1 (congrArg Sum.inr (Subtype.ext h)))
      (fun h => h2 (congrArg Sum.inr (Subtype.ext h))) ⟨hy, hy'⟩

/-- The quadrilaterals of two glued crossings meet at common ends only. -/
theorem quad_quad : ∀ x x' : Fin m ⊕ Fin k, x ≠ x' →
    convexHull ℝ (S.gluedCorners x) ∩ convexHull ℝ (S.gluedCorners x') ⊆
      S.gluedCorners x ∩ S.gluedCorners x' := by
  rintro (x | j) (x' | j') hne y ⟨hy, hy'⟩
  · exact D.quad_quad _ _ (fun h => hne (congrArg Sum.inl (Fin.castLE_injective _ h))) ⟨hy, hy'⟩
  · exact S.mem_gluedCorners_both x j' hy hy'
  · exact (S.mem_gluedCorners_both x' j hy' hy).symm
  · exact E.quad_quad _ _ (fun h => hne (congrArg Sum.inr (S.injective h))) ⟨hy, hy'⟩

open Classical in
/-- The diagram with the segments of `D` outside the disc and of `E` in it. -/
abbrev glue : DrawnDiagram where
  numEdges := Fintype.card (GluedEdge D E U)
  tail e := gluedTail (edgeEquiv D E U e)
  head e := gluedHead (edgeEquiv D E U e)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := gluedTail_ne_gluedHead _
  existsUnique_next e := by
    obtain ⟨b, hb, hu⟩ := S.existsUnique_next (edgeEquiv D E U e)
    exact ⟨(edgeEquiv D E U).symm b, by simpa using hb,
      fun e' he' => (edgeEquiv D E U).eq_symm_apply.2 (hu _ he')⟩
  existsUnique_prev e := by
    obtain ⟨b, hb, hu⟩ := S.existsUnique_prev (edgeEquiv D E U e)
    exact ⟨(edgeEquiv D E U).symm b, by simpa using hb,
      fun e' he' => (edgeEquiv D E U).eq_symm_apply.2 (hu _ he')⟩
  colour_next _ _ _ := rfl
  numCrossings := m + k
  overEdge x := (edgeEquiv D E U).symm (S.over (finSumFinEquiv.symm x))
  underEdge x := (edgeEquiv D E U).symm (S.under (finSumFinEquiv.symm x))
  crossing_injective := by
    have h := (edgeEquiv D E U).symm.injective.comp (S.crossing_injective.comp
      ((finSumFinEquiv (m := m) (n := k)).symm.injective.sumMap
        (finSumFinEquiv (m := m) (n := k)).symm.injective))
    convert h using 1
    funext x
    rcases x with x | x <;> rfl
  crosses x := by
    simp only [Equiv.apply_symm_apply]
    generalize finSumFinEquiv.symm x = y
    rcases y with y | j
    exacts [D.crosses _, E.crosses _]
  meet e e' hne hno := S.meet _ _ ((edgeEquiv D E U).injective.ne hne) fun y => by
    obtain ⟨h1, h2⟩ := hno (finSumFinEquiv y)
    simp only [Equiv.symm_apply_apply, Equiv.symm_apply_eq] at h1 h2
    exact ⟨h1, h2⟩
  quad_edge x e h1 h2 := by
    simp only [Equiv.apply_symm_apply]
    exact S.quad_edge _ _ (fun h => h1 ((edgeEquiv D E U).eq_symm_apply.2 h))
      fun h => h2 ((edgeEquiv D E U).eq_symm_apply.2 h)
  quad_quad x x' hne := by
    simp only [Equiv.apply_symm_apply]
    exact S.quad_quad _ _ (finSumFinEquiv.symm.injective.ne hne)

/-- The segments in the disc are those of `E`. -/
theorem inDisc_glue_iff (e : Fin S.glue.numEdges) :
    InDisc S.glue U e ↔ ∃ f, edgeEquiv D E U e = .inr f := by
  show gluedTail (edgeEquiv D E U e) ∈ U ∧ gluedHead (edgeEquiv D E U e) ∈ U ↔ _
  rcases edgeEquiv D E U e with ⟨e', he'⟩ | ⟨f, hf⟩
  · exact ⟨fun h => absurd h he', by simp⟩
  · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => hf⟩

/-- The corners of the glued diagram are those of the two diagrams. -/
theorem corners_glue (x : Fin S.glue.numCrossings) :
    corners S.glue x = S.gluedCorners (finSumFinEquiv.symm x) := by
  simp only [corners, gluedCorners, Equiv.apply_symm_apply]

/-- The glued diagram fits the disc. -/
theorem fitsDisc : FitsDisc S.glue U m := by
  refine ⟨Nat.le_add_right m k, fun e => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [S.inDisc_glue_iff]
    show (∃ f, edgeEquiv D E U e = .inr f) ∨
      segment ℝ (gluedTail (edgeEquiv D E U e)) (gluedHead (edgeEquiv D E U e)) ∩ interior U = ∅
    rcases edgeEquiv D E U e with ⟨e', he'⟩ | f
    · exact .inr (eq_empty_iff_forall_notMem.2 fun y hy => S.notMem_interior he' hy.1 hy.2)
    · exact .inl ⟨f, rfl⟩
  · obtain ⟨y, rfl⟩ : ∃ y : Fin m, x = Fin.castAdd k y := ⟨⟨x, hx⟩, rfl⟩
    rw [S.corners_glue, finSumFinEquiv_symm_apply_castAdd]
    exact S.outer.2.2.1 (Fin.castLE S.outer.1 y) y.2
  · obtain ⟨y, rfl⟩ : ∃ y : Fin k, x = Fin.natAdd m y :=
      ⟨⟨x - m, by have := x.2; simp only [glue] at this; omega⟩,
        Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
    simp only [S.inDisc_glue_iff]
    simp [over, under]

/-- The glued diagram agrees with the outer one outside the disc. -/
theorem agreeOutside (hD : D.IsUncoloured) (hU : IsCompact U) (hint : (interior U).Nonempty) :
    AgreeOutside D S.glue U m := by
  refine ⟨S.strictConvex, hU, hint, hD, fun _ => rfl, S.outer, S.fitsDisc, ?_,
    fun x x' hxx hx => ?_⟩
  · ext p
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨(edgeEquiv D E U).symm (.inl ⟨e, he⟩), ?_, ?_⟩
      · simp [S.inDisc_glue_iff]
      · simp [gluedTail, gluedHead]
    · rintro ⟨e, he, rfl⟩
      rw [S.inDisc_glue_iff] at he
      show ∃ e', _ ∧ (gluedTail (edgeEquiv D E U e), gluedHead (edgeEquiv D E U e)) = _
      generalize edgeEquiv D E U e = a at he
      rcases a with ⟨e', he'⟩ | f
      · exact ⟨e', he', rfl⟩
      · exact absurd ⟨f, rfl⟩ he
  · obtain ⟨y, rfl⟩ : ∃ y : Fin m, x = Fin.castLE S.outer.1 y := ⟨⟨x, hx⟩, rfl⟩
    obtain rfl : x' = Fin.castAdd k y := Fin.ext hxx.symm
    simp [over, under, gluedTail, gluedHead]

/-- The glued diagram reaches the rim only where it leaves the disc. -/
theorem touchesRimAtEnds : TouchesRimAtEnds S.glue U := fun e he => by
  obtain ⟨⟨f, hf⟩, hef⟩ := (S.inDisc_glue_iff e).1 he
  show (gluedTail (edgeEquiv D E U e) ∈ interior U ∨ ∃ e', ¬InDisc S.glue U e' ∧
      gluedHead (edgeEquiv D E U e') = gluedTail (edgeEquiv D E U e)) ∧
    (gluedHead (edgeEquiv D E U e) ∈ interior U ∨ ∃ e', ¬InDisc S.glue U e' ∧
      gluedTail (edgeEquiv D E U e') = gluedHead (edgeEquiv D E U e))
  rw [hef]
  refine ⟨(em _).imp id fun h => ?_, (em _).imp id fun h => ?_⟩
  · obtain ⟨⟨e', he', h'⟩, -⟩ := S.inner_tail f hf h
    exact ⟨(edgeEquiv D E U).symm (.inl ⟨e', he'⟩), by simp [S.inDisc_glue_iff],
      by simpa [gluedTail, gluedHead] using h'⟩
  · obtain ⟨⟨e', he', h'⟩, -⟩ := S.inner_head f hf h
    exact ⟨(edgeEquiv D E U).symm (.inl ⟨e', he'⟩), by simp [S.inDisc_glue_iff],
      by simpa [gluedTail, gluedHead] using h'⟩

/-- Consecutive segments are apart if they are so on either side and the quadrilaterals of one
side do not reach the rim. -/
theorem crossingsApart (hD : CrossingsApart D) (hE : CrossingsApart E)
    (hrim : (∀ j, corners E (ι j) ⊆ interior U) ∨
      ∀ x : Fin D.numCrossings, (x : ℕ) < m → Disjoint (corners D x) U) :
    CrossingsApart S.glue := by
  have plainInl : ∀ (e : Fin D.numEdges) (he : ¬InDisc D U e), D.IsPlain e →
      S.glue.IsPlain ((edgeEquiv D E U).symm (.inl ⟨e, he⟩)) := fun e he hp x => by
    simp only [glue, ne_eq, (edgeEquiv D E U).symm.injective.eq_iff]
    rcases finSumFinEquiv.symm x with y | j
    · simpa [over, under] using hp (Fin.castLE S.outer.1 y)
    · simp [over, under]
  have plainInr : ∀ (f : Fin E.numEdges) (hf : InDisc E U f), E.IsPlain f →
      S.glue.IsPlain ((edgeEquiv D E U).symm (.inr ⟨f, hf⟩)) := fun f hf hp x => by
    simp only [glue, ne_eq, (edgeEquiv D E U).symm.injective.eq_iff]
    rcases finSumFinEquiv.symm x with y | j
    · simp [over, under]
    · simpa [over, under] using hp (ι j)
  have seam : ∀ (e : Fin D.numEdges), ¬InDisc D U e → ∀ (f : Fin E.numEdges), InDisc E U f →
      ∀ y ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ)), y ∈ ({E.tail f, E.head f} : Set (ℝ × ℝ)) →
      D.IsPlain e ∨ E.IsPlain f := by
    intro e he f hf y hy hy'
    have hny : y ∉ interior U := S.notMem_interior he (segment_pair_subset hy)
    have hyU : y ∈ U := by
      rcases hy' with rfl | rfl
      exacts [hf.1, hf.2]
    rcases hrim with hin | hout
    · have main : ∀ j, y ∈ corners E (ι j) → False := fun j hc => hny (hin j hc)
      refine .inr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨j, rfl⟩ := S.covers x (.inl (hx ▸ hf))
        exact main j (by subst hx; rcases hy' with rfl | rfl <;> simp [corners])
      · obtain ⟨j, rfl⟩ := S.covers x (.inr (hx ▸ hf))
        exact main j (by subst hx; rcases hy' with rfl | rfl <;> simp [corners])
    · have main : ∀ x : Fin D.numCrossings, D.overEdge x = e ∨ D.underEdge x = e → False := by
        intro x hx
        by_cases hlt : (x : ℕ) < m
        · refine disjoint_left.1 (hout x hlt) ?_ hyU
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [corners]
        · obtain ⟨h1, h2⟩ := S.outer.2.2.2 x (not_lt.1 hlt)
          rcases hx with rfl | rfl
          exacts [he h1, he h2]
      exact .inl fun x => ⟨fun hx => main x (.inl hx), fun hx => main x (.inr hx)⟩
  intro e e' h
  obtain ⟨a, rfl⟩ := (edgeEquiv D E U).symm.surjective e
  obtain ⟨b, rfl⟩ := (edgeEquiv D E U).symm.surjective e'
  simp only [Equiv.apply_symm_apply] at h
  rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact (hD a b h).imp (plainInl a ha) (plainInl b hb)
  · exact (seam a ha b hb (D.head a) (by simp) (.inl (Eq.symm h))).imp (plainInl a ha)
      (plainInr b hb)
  · exact (seam b hb a ha (D.tail b) (by simp) (.inr h)).symm.imp (plainInr a ha) (plainInl b hb)
  · exact (hE a b h).imp (plainInr a ha) (plainInr b hb)

end Seam

end FloerLinks.Adapted

end
