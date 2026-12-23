/-
The diagram of segments of a polygonal link with a well spread regular shadow.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.Diagram.PolygonLoop

/-!
# Drawing the shadow of a polygonal link

When no edge of a polygonal link is in two crossings of the shadow, no two neighbouring edges both
are, and the quadrilaterals of the crossings are free, the shadow is a diagram of segments with
the crossings apart.

## Main definitions and results

* `FloerLinks.Picture.IsDrawable v`: the conditions on the polygons.
* `FloerLinks.Picture.IsDrawable.drawing`: the diagram of segments.
* `FloerLinks.Picture.IsDrawable.crossing_spec`: what a crossing of it is.
-/

open Set GlFoam

open Diagram (polygonPoint polygonShadow polygonTurn)

noncomputable section

namespace FloerLinks.Picture

variable {k : ℕ} {m : Fin k → ℕ}

/-- The edge that follows an edge on its polygon. -/
def nextEdge (e : Σ j : Fin k, Fin (m j + 1)) : Σ j : Fin k, Fin (m j + 1) := ⟨e.1, e.2 + 1⟩

theorem nextEdge_injective : Function.Injective (nextEdge (m := m)) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  obtain ⟨rfl, h⟩ : j = j' ∧ HEq (i + 1) (i' + 1) := by simpa [nextEdge] using h
  rw [add_right_cancel (eq_of_heq h)]

variable (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))

/-- The shadow of the vertex at which an edge starts. -/
def shadowStart (e : Σ j : Fin k, Fin (m j + 1)) : ℝ × ℝ := polygonShadow (v e.1 e.2)

/-- The shadows of two different points of the polygons coincide. -/
def IsOverlap (p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ) : Prop :=
  p.2 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧ p ≠ q ∧
    polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)

/-- The quadrilateral of two crossing edges. -/
def crossingHull (e e' : Σ j : Fin k, Fin (m j + 1)) : Set (ℝ × ℝ) :=
  convexHull ℝ ({shadowStart v e, shadowStart v (nextEdge e), shadowStart v e',
    shadowStart v (nextEdge e')} : Set (ℝ × ℝ))

/-- The shadow of a polygonal link can be drawn as a diagram of segments with the crossings
apart. -/
structure IsDrawable : Prop where
  inj : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1)
  reg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
    ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0
  partner : ∀ p q p' q', IsOverlap v p q → IsOverlap v p' q' → p.1 = p'.1 → p = p' ∧ q = q'
  apart : ∀ p q p' q', IsOverlap v p q → IsOverlap v p' q' → p'.1 ≠ nextEdge p.1
  quad_edge : ∀ p q, IsOverlap v p q → ∀ f, f ≠ p.1 → f ≠ q.1 →
    crossingHull v p.1 q.1 ∩ segment ℝ (shadowStart v f) (shadowStart v (nextEdge f)) ⊆
      ({shadowStart v p.1, shadowStart v (nextEdge p.1), shadowStart v q.1,
        shadowStart v (nextEdge q.1)} : Set (ℝ × ℝ)) ∩
        {shadowStart v f, shadowStart v (nextEdge f)}
  quad_quad : ∀ p q p' q', IsOverlap v p q → IsOverlap v p' q' → p'.1 ≠ p.1 → p'.1 ≠ q.1 →
    Disjoint (crossingHull v p.1 q.1) (crossingHull v p'.1 q'.1)

variable {v}

/-- An overlap may be read in the other order. -/
theorem IsOverlap.symm {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (h : IsOverlap v p q) :
    IsOverlap v q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- The point of an edge at a position has as shadow the point of the segment at this position. -/
theorem shadow_polygonPoint (e : Σ j : Fin k, Fin (m j + 1)) (s : ℝ) :
    polygonShadow (polygonPoint v (e, s)) =
      AffineMap.lineMap (shadowStart v e) (shadowStart v (nextEdge e)) s := by
  simp only [polygonShadow, shadowStart, nextEdge, polygonPoint, Knot.polygonPath,
    AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, PiLp.add_apply, PiLp.smul_apply]

namespace IsDrawable

variable (hv : IsDrawable v)

/-- Two edges cross, the first above the second. -/
def IsCrossingPair (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (c : (Σ j : Fin k, Fin (m j + 1)) × Σ j : Fin k, Fin (m j + 1)) : Prop :=
  ∃ s s', IsOverlap v (c.1, s) (c.2, s') ∧
    polygonPoint v (c.2, s') 2 < polygonPoint v (c.1, s) 2

include hv

/-- The starts of the segments are different points. -/
theorem shadowStart_injective : Function.Injective (shadowStart v) := by
  intro e e' h
  by_contra hne
  have h0 := hv.reg (e, 0) ⟨mem_univ _, le_rfl, one_pos⟩ (e', 0) ⟨mem_univ _, le_rfl, one_pos⟩
    (fun he => hne (congrArg Prod.fst he))
    (by rw [shadow_polygonPoint, shadow_polygonPoint, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_zero, h])
  exact lt_irrefl _ h0.1

/-- No edge is vertical. -/
theorem shadowStart_next_ne (e : Σ j : Fin k, Fin (m j + 1)) :
    shadowStart v e ≠ shadowStart v (nextEdge e) := by
  intro h
  simp only [shadowStart, polygonShadow, nextEdge, Prod.mk.injEq] at h
  exact Diagram.shadow_edge_ne_zero hv.reg e.1 e.2 (by rw [h.1, h.2]; ring)

/-- The two edges of an overlap are different, and the shadows meet inside both. -/
theorem overlap_spec {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (h : IsOverlap v p q) :
    p.1 ≠ q.1 ∧ 0 < p.2 ∧ 0 < q.2 ∧ polygonTurn v p.1 q.1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := hv.reg p ⟨mem_univ _, h.1⟩ q ⟨mem_univ _, h.2.1⟩ h.2.2.1 h.2.2.2
  refine ⟨fun he => h2 ?_, h1,
    (hv.reg q ⟨mem_univ _, h.2.1⟩ p ⟨mem_univ _, h.1⟩ h.2.2.1.symm h.2.2.2.symm).1, h2⟩
  rw [he]
  unfold polygonTurn
  ring

/-- Of two crossing edges one is above the other. -/
theorem isCrossingPair_or {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ} (h : IsOverlap v p q) :
    IsCrossingPair v (p.1, q.1) ∨ IsCrossingPair v (q.1, p.1) := by
  rcases lt_trichotomy (polygonPoint v q 2) (polygonPoint v p 2) with hz | hz | hz
  · exact Or.inl ⟨p.2, q.2, h, hz⟩
  · refine absurd (hv.inj ⟨mem_univ _, h.1⟩ ⟨mem_univ _, h.2.1⟩ ?_) h.2.2.1
    exact Diagram.eq_of_vertProj_eq_of_apply_two_eq
      ((Prod.ext_iff.1 h.2.2.2).1 |> fun h0 => by
        ext a
        fin_cases a
        · simpa [Diagram.vertProj, polygonShadow] using h0
        · simpa [Diagram.vertProj, polygonShadow] using (Prod.ext_iff.1 h.2.2.2).2) hz.symm
  · exact Or.inr ⟨q.2, p.2, h.symm, hz⟩

/-- An edge is in one crossing at most, on one side. -/
theorem crossingPair_injective :
    Function.Injective (Sum.elim (fun c : {c // IsCrossingPair v c} => c.1.1)
      fun c : {c // IsCrossingPair v c} => c.1.2) := by
  rintro (⟨c, s, s', h, hz⟩ | ⟨c, s, s', h, hz⟩) (⟨d, t, t', g, gz⟩ | ⟨d, t, t', g, gz⟩) he <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at he
  · obtain ⟨h1, h2⟩ := hv.partner _ _ _ _ h g he
    exact congrArg Sum.inl
      (Subtype.ext (Prod.ext (congrArg Prod.fst h1 :) (congrArg Prod.fst h2 :)))
  · obtain ⟨h1, h2⟩ := hv.partner _ _ _ _ h g.symm he
    rw [← h1, ← h2] at gz
    exact absurd hz (not_lt.2 gz.le)
  · obtain ⟨h1, h2⟩ := hv.partner _ _ _ _ h.symm g he
    rw [← h1, ← h2] at gz
    exact absurd hz (not_lt.2 gz.le)
  · obtain ⟨h1, h2⟩ := hv.partner _ _ _ _ h.symm g.symm he
    exact congrArg Sum.inr
      (Subtype.ext (Prod.ext (congrArg Prod.fst h2 :) (congrArg Prod.fst h1 :)))

/-- Two edges that do not cross meet in common ends only. -/
theorem segment_inter_subset {e f : Σ j : Fin k, Fin (m j + 1)} (hne : e ≠ f)
    (h : ¬ IsCrossingPair v (e, f)) (h' : ¬ IsCrossingPair v (f, e)) :
    segment ℝ (shadowStart v e) (shadowStart v (nextEdge e)) ∩
      segment ℝ (shadowStart v f) (shadowStart v (nextEdge f)) ⊆
      ({shadowStart v e, shadowStart v (nextEdge e)} : Set (ℝ × ℝ)) ∩
        {shadowStart v f, shadowStart v (nextEdge f)} := by
  -- a point over a vertex of one edge is a vertex of the other
  have key : ∀ (g : Σ j : Fin k, Fin (m j + 1)) (w : Σ j : Fin k, Fin (m j + 1)),
      shadowStart v w ∈ segment ℝ (shadowStart v g) (shadowStart v (nextEdge g)) →
      shadowStart v w ∈ ({shadowStart v g, shadowStart v (nextEdge g)} : Set (ℝ × ℝ)) := by
    intro g w hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨s, hs, he⟩ := hw
    rcases hs.2.lt_or_eq with hlt | rfl
    · by_cases hgw : ((g, s) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) = (w, 0)
      · exact Or.inl (by rw [show g = w from congrArg Prod.fst hgw])
      · have := (hv.overlap_spec (v := v) (p := (g, s)) (q := (w, 0))
          ⟨⟨hs.1, hlt⟩, ⟨le_rfl, one_pos⟩, hgw,
            by rw [shadow_polygonPoint, shadow_polygonPoint, AffineMap.lineMap_apply_zero,
              he]⟩).2.2.1
        exact absurd this (lt_irrefl _)
    · rw [AffineMap.lineMap_apply_one] at he
      exact Or.inr he.symm
  intro x hx
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap] at hx
  obtain ⟨⟨s, hs, rfl⟩, t, ht, het⟩ := hx
  have hmem1 : AffineMap.lineMap (shadowStart v e) (shadowStart v (nextEdge e)) s ∈
      segment ℝ (shadowStart v f) (shadowStart v (nextEdge f)) := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, het⟩
  have hmem2 : AffineMap.lineMap (shadowStart v f) (shadowStart v (nextEdge f)) t ∈
      segment ℝ (shadowStart v e) (shadowStart v (nextEdge e)) := by
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, het.symm⟩
  rcases hs.2.lt_or_eq with hs1 | rfl
  · rcases ht.2.lt_or_eq with ht1 | rfl
    · have hpq : ((e, s) : (Σ j : Fin k, Fin (m j + 1)) × ℝ) ≠ (f, t) := fun hh =>
        hne (congrArg Prod.fst hh)
      rcases hv.isCrossingPair_or (p := (e, s)) (q := (f, t))
        ⟨⟨hs.1, hs1⟩, ⟨ht.1, ht1⟩, hpq, by rw [shadow_polygonPoint, shadow_polygonPoint, het]⟩ with
        hh | hh
      · exact absurd hh h
      · exact absurd hh h'
    · rw [AffineMap.lineMap_apply_one] at het hmem2
      rw [← het]
      exact ⟨key e _ hmem2, Or.inr rfl⟩
  · rw [AffineMap.lineMap_apply_one] at hmem1 ⊢
    exact ⟨Or.inr rfl, key f _ hmem1⟩

omit hv in
/-- The edges, numbered. -/
abbrev edgeAt (m : Fin k → ℕ) :
    Fin (Fintype.card (Σ j : Fin k, Fin (m j + 1))) ≃ Σ j : Fin k, Fin (m j + 1) :=
  (Fintype.equivFin _).symm

open Classical in
omit hv in
/-- The crossings, numbered. -/
abbrev crossingAt (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    Fin (Fintype.card {c // IsCrossingPair v c}) ≃ {c // IsCrossingPair v c} :=
  (Fintype.equivFin _).symm

open Classical in
/-- The shadow drawn as a diagram of segments, uncoloured, the over strand being the higher. -/
def drawing : DrawnDiagram where
  numEdges := Fintype.card (Σ j : Fin k, Fin (m j + 1))
  tail a := shadowStart v (edgeAt m a)
  head a := shadowStart v (nextEdge (edgeAt m a))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head _ := hv.shadowStart_next_ne _
  existsUnique_next a := ⟨(edgeAt m).symm (nextEdge (edgeAt m a)), by simp, fun b hb => by
    simp [← hv.shadowStart_injective hb]⟩
  existsUnique_prev a := by
    rcases h : edgeAt m a with ⟨j, i⟩
    have e : nextEdge (⟨j, i - 1⟩ : Σ j : Fin k, Fin (m j + 1)) = ⟨j, i⟩ := by simp [nextEdge]
    refine ⟨(edgeAt m).symm ⟨j, i - 1⟩, by simp [e], fun b hb => ?_⟩
    rw [Equiv.eq_symm_apply]
    apply nextEdge_injective
    rw [e]
    exact hv.shadowStart_injective hb
  colour_next _ _ _ := rfl
  numCrossings := Fintype.card {c // IsCrossingPair v c}
  overEdge c := (edgeAt m).symm (crossingAt v c).1.1
  underEdge c := (edgeAt m).symm (crossingAt v c).1.2
  crossing_injective := by
    rintro (a | a) (b | b) he <;> simp only [Sum.elim_inl, Sum.elim_inr,
      EmbeddingLike.apply_eq_iff_eq] at he
    · exact congrArg Sum.inl ((crossingAt v).injective (Sum.inl_injective
        (hv.crossingPair_injective (a₁ := .inl _) (a₂ := .inl _) he)))
    · exact absurd (hv.crossingPair_injective (a₁ := .inl (crossingAt v a))
        (a₂ := .inr (crossingAt v b)) he) Sum.inl_ne_inr
    · exact absurd (hv.crossingPair_injective (a₁ := .inr (crossingAt v a))
        (a₂ := .inl (crossingAt v b)) he) Sum.inr_ne_inl
    · exact congrArg Sum.inr ((crossingAt v).injective (Sum.inr_injective
        (hv.crossingPair_injective (a₁ := .inr _) (a₂ := .inr _) he)))
  crosses c := by
    obtain ⟨s, s', h, -⟩ := (crossingAt v c).2
    obtain ⟨-, h1, h2, hturn⟩ := hv.overlap_spec h
    simp only [Equiv.apply_symm_apply]
    refine ⟨?_, AffineMap.lineMap (shadowStart v (crossingAt v c).1.1)
      (shadowStart v (nextEdge (crossingAt v c).1.1)) s, ⟨?_, ?_⟩⟩
    · exact hturn
    · rw [openSegment_eq_image_lineMap]
      exact ⟨s, ⟨h1, h.1.2⟩, rfl⟩
    · rw [openSegment_eq_image_lineMap]
      exact ⟨s', ⟨h2, h.2.1.2⟩, by
        rw [← shadow_polygonPoint, ← shadow_polygonPoint]; exact h.2.2.2.symm⟩
  meet a b hab hc := by
    refine hv.segment_inter_subset ((edgeAt m).injective.ne hab) (fun h => ?_) fun h => ?_
    · exact (hc ((crossingAt v).symm ⟨_, h⟩)).1 (by simp)
    · exact (hc ((crossingAt v).symm ⟨_, h⟩)).2 (by simp)
  quad_edge c a ha ha' := by
    obtain ⟨s, s', h, -⟩ := (crossingAt v c).2
    simp only [Equiv.apply_symm_apply]
    exact hv.quad_edge _ _ h _ (fun he => ha ((Equiv.eq_symm_apply _).2 he))
      fun he => ha' ((Equiv.eq_symm_apply _).2 he)
  quad_quad c c' hne := by
    obtain ⟨s, s', h, -⟩ := (crossingAt v c).2
    obtain ⟨t, t', g, -⟩ := (crossingAt v c').2
    simp only [Equiv.apply_symm_apply]
    intro x hx
    exfalso
    refine Set.disjoint_left.1 (hv.quad_quad _ _ _ _ h g (fun he => hne ?_) fun he => ?_) hx.1 hx.2
    · exact (crossingAt v).injective (Sum.inl_injective
        (hv.crossingPair_injective (a₁ := .inl _) (a₂ := .inl _) he.symm))
    · exact absurd (hv.crossingPair_injective (a₁ := .inl (crossingAt v c'))
        (a₂ := .inr (crossingAt v c)) he) Sum.inl_ne_inr

/-- The drawing is uncoloured. -/
theorem drawing_uncoloured : hv.drawing.IsUncoloured := fun _ => rfl

/-- A crossing of the drawing is a pair of crossing edges, the higher over. -/
theorem crossing_spec (c : Fin hv.drawing.numCrossings) :
    IsCrossingPair v (edgeAt m (hv.drawing.overEdge c), edgeAt m (hv.drawing.underEdge c)) := by
  classical
  show IsCrossingPair v (edgeAt m ((edgeAt m).symm (crossingAt v c).1.1),
    edgeAt m ((edgeAt m).symm (crossingAt v c).1.2))
  simp only [Equiv.apply_symm_apply]
  exact (crossingAt v c).2

/-- The crossings of the drawing are apart. -/
theorem drawing_apart : FoamCat.CrossingsApart hv.drawing := by
  classical
  intro a b hab
  have hnext : edgeAt m b = nextEdge (edgeAt m a) := hv.shadowStart_injective hab
  have hover : ∀ x : Fin hv.drawing.numEdges, ¬ hv.drawing.IsPlain x →
      ∃ p q, IsOverlap v p q ∧ p.1 = edgeAt m x := by
    intro x hx
    simp only [DrawnDiagram.IsPlain, ne_eq, not_forall, not_and_or, not_not] at hx
    obtain ⟨c, hc⟩ := hx
    obtain ⟨s, s', h, -⟩ := hv.crossing_spec c
    rcases hc with hc | hc
    · exact ⟨_, _, h, by rw [← hc]⟩
    · exact ⟨_, _, h.symm, by rw [← hc]⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨p, q, h, hp⟩ := hover a hcon.1
  obtain ⟨p', q', h', hp'⟩ := hover b hcon.2
  exact hv.apart p q p' q' h h' (by rw [hp', hnext, hp])

end IsDrawable

end FloerLinks.Picture

end
