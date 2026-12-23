/-
Pieces of diagrams of segments and their gluing along convex discs.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Gluing pieces of diagrams

A piece of a diagram is a finite family of segments with some crossings that fulfils all
conditions on a diagram but those of being closed.  A piece outside a strictly convex disc and
one inside that meet only at common ends form a piece; a closed piece is a diagram.

## Main definitions and results

* `FloerLinks.MovePlacement.Piece`: pieces of diagrams.
* `FloerLinks.MovePlacement.Piece.ofDiagram`: some segments and crossings of a diagram.
* `FloerLinks.MovePlacement.Piece.glue`: two pieces on the two sides of a convex disc.
* `FloerLinks.MovePlacement.Piece.toDiagram`: a closed piece as a diagram.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.MovePlacement

/-- A finite family of segments with some crossings that meet as those of a diagram do. -/
structure Piece (ι κ : Type) where
  /-- Where a segment starts. -/
  tail : ι → ℝ × ℝ
  /-- Where a segment ends. -/
  head : ι → ℝ × ℝ
  /-- The over segment of a crossing. -/
  overEdge : κ → ι
  /-- The under segment of a crossing. -/
  underEdge : κ → ι
  tail_ne_head : ∀ e, tail e ≠ head e
  tail_injective : Function.Injective tail
  head_injective : Function.Injective head
  crossing_injective : Function.Injective (Sum.elim overEdge underEdge)
  crosses : ∀ c, det2 (head (overEdge c) - tail (overEdge c))
      (head (underEdge c) - tail (underEdge c)) ≠ 0 ∧
    (openSegment ℝ (tail (overEdge c)) (head (overEdge c)) ∩
      openSegment ℝ (tail (underEdge c)) (head (underEdge c))).Nonempty
  meet : ∀ e e', e ≠ e' →
    (∀ c, ¬(overEdge c = e ∧ underEdge c = e') ∧ ¬(overEdge c = e' ∧ underEdge c = e)) →
    segment ℝ (tail e) (head e) ∩ segment ℝ (tail e') (head e') ⊆
      ({tail e, head e} : Set (ℝ × ℝ)) ∩ {tail e', head e'}
  quad_edge : ∀ c e, e ≠ overEdge c → e ≠ underEdge c →
    convexHull ℝ ({tail (overEdge c), head (overEdge c), tail (underEdge c),
        head (underEdge c)} : Set (ℝ × ℝ)) ∩ segment ℝ (tail e) (head e) ⊆
      ({tail (overEdge c), head (overEdge c), tail (underEdge c), head (underEdge c)} :
        Set (ℝ × ℝ)) ∩ {tail e, head e}
  quad_quad : ∀ c c', c ≠ c' →
    convexHull ℝ ({tail (overEdge c), head (overEdge c), tail (underEdge c),
        head (underEdge c)} : Set (ℝ × ℝ)) ∩
      convexHull ℝ ({tail (overEdge c'), head (overEdge c'), tail (underEdge c'),
        head (underEdge c')} : Set (ℝ × ℝ)) ⊆
      ({tail (overEdge c), head (overEdge c), tail (underEdge c), head (underEdge c)} :
        Set (ℝ × ℝ)) ∩
        {tail (overEdge c'), head (overEdge c'), tail (underEdge c'), head (underEdge c')}

namespace Piece

variable {ι κ ι' κ' : Type}

/-- The four ends of a crossing. -/
def corners (P : Piece ι κ) (c : κ) : Set (ℝ × ℝ) :=
  {P.tail (P.overEdge c), P.head (P.overEdge c), P.tail (P.underEdge c), P.head (P.underEdge c)}

/-- The piece lies outside the interior of the disc. -/
def Outside (P : Piece ι κ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ e, segment ℝ (P.tail e) (P.head e) ∩ interior U = ∅) ∧
    ∀ c, convexHull ℝ (P.corners c) ∩ interior U = ∅

/-- The piece lies in the disc. -/
def Inside (P : Piece ι κ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ e, P.tail e ∈ U ∧ P.head e ∈ U

/-- The ends of segments of the piece. -/
def vertices (P : Piece ι κ) : Set (ℝ × ℝ) := range P.tail ∪ range P.head

/-- Some segments of a diagram and some crossings among them form a piece. -/
def ofDiagram (D : DrawnDiagram) (p : Fin D.numEdges → Prop) (f : κ → Fin D.numCrossings)
    (hf : Function.Injective f) (ho : ∀ c, p (D.overEdge (f c)))
    (hu : ∀ c, p (D.underEdge (f c)))
    (hp : ∀ c, p (D.overEdge c) → p (D.underEdge c) → ∃ k, f k = c) :
    Piece {e // p e} κ where
  tail e := D.tail e.1
  head e := D.head e.1
  overEdge c := ⟨_, ho c⟩
  underEdge c := ⟨_, hu c⟩
  tail_ne_head e := D.tail_ne_head e.1
  tail_injective _ _ h := Subtype.ext (D.tail_injective h)
  head_injective _ _ h := Subtype.ext (D.head_injective h)
  crossing_injective := by
    rintro (c | c) (c' | c') h <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (hf (Sum.inl_injective
        (D.crossing_injective (a₁ := .inl _) (a₂ := .inl _) h)))
    · exact absurd (D.crossing_injective (a₁ := .inl _) (a₂ := .inr _) h) Sum.inl_ne_inr
    · exact absurd (D.crossing_injective (a₁ := .inr _) (a₂ := .inl _) h) Sum.inr_ne_inl
    · exact congrArg Sum.inr (hf (Sum.inr_injective
        (D.crossing_injective (a₁ := .inr _) (a₂ := .inr _) h)))
  crosses c := D.crosses (f c)
  meet := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ hne hc
    refine D.meet e e' (fun h => hne (Subtype.ext h)) fun c => ⟨?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩
    · obtain ⟨k, rfl⟩ := hp c he he'
      exact (hc k).1 ⟨rfl, rfl⟩
    · obtain ⟨k, rfl⟩ := hp c he' he
      exact (hc k).2 ⟨rfl, rfl⟩
  quad_edge c e h₁ h₂ :=
    D.quad_edge (f c) e.1 (fun h => h₁ (Subtype.ext h)) fun h => h₂ (Subtype.ext h)
  quad_quad c c' h := D.quad_quad (f c) (f c') (hf.ne h)

/-- The corners of a crossing are vertices. -/
theorem corners_subset_vertices (Q : Piece ι κ) (c : κ) : Q.corners c ⊆ Q.vertices := by
  rintro x (rfl | rfl | rfl | rfl)
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]

/-- The corners of a crossing of an inner piece lie in the disc. -/
theorem corners_subset (Q : Piece ι κ) {U : Set (ℝ × ℝ)} (hQ : Q.Inside U) (c : κ) :
    Q.corners c ⊆ U := by
  rintro x (rfl | rfl | rfl | rfl)
  exacts [(hQ _).1, (hQ _).2, (hQ _).1, (hQ _).2]

section Glue

variable (P : Piece ι κ) (Q : Piece ι' κ') {U : Set (ℝ × ℝ)}

/-- An outer piece meets the hull of points of an inner one at most in these points. -/
theorem mem_of_mem_hull (hU : StrictConvex ℝ U) {S : Set (ℝ × ℝ)} (hS : S ⊆ U) {x : ℝ × ℝ}
    {T : Set (ℝ × ℝ)} (hT : T ∩ interior U = ∅) (hxT : x ∈ T) (hx : x ∈ convexHull ℝ S) :
    x ∈ S ∧ x ∉ interior U :=
  have hx' : x ∉ interior U := fun h => eq_empty_iff_forall_notMem.1 hT x ⟨hxT, h⟩
  ⟨mem_of_mem_convexHull_of_notMem_interior hU hS hx hx', hx'⟩

/-- The inner piece meets the outer one properly: its vertices on the rim lie on segments and
quadrilaterals of the outer one only as their ends. -/
def MeetsProperly (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ Q.vertices, x ∉ interior U →
    (∀ e, x ∈ segment ℝ (P.tail e) (P.head e) → x ∈ ({P.tail e, P.head e} : Set (ℝ × ℝ))) ∧
      ∀ c, x ∈ convexHull ℝ (P.corners c) → x ∈ P.corners c

/-- Two pieces on the two sides of a strictly convex disc form one piece, the crossings of the
outer one first. -/
def glue (hU : StrictConvex ℝ U) (hP : P.Outside U) (hQ : Q.Inside U)
    (hPQ : P.MeetsProperly Q U) (htail : ∀ e e', P.tail e ≠ Q.tail e')
    (hhead : ∀ e e', P.head e ≠ Q.head e') : Piece (ι ⊕ ι') (κ ⊕ κ') where
  tail := Sum.elim P.tail Q.tail
  head := Sum.elim P.head Q.head
  overEdge := Sum.map P.overEdge Q.overEdge
  underEdge := Sum.map P.underEdge Q.underEdge
  tail_ne_head := by rintro (e | e); exacts [P.tail_ne_head e, Q.tail_ne_head e]
  tail_injective := P.tail_injective.sumElim Q.tail_injective htail
  head_injective := P.head_injective.sumElim Q.head_injective hhead
  crossing_injective := by
    rintro ((c | c) | (c | c)) ((c' | c') | (c' | c')) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at h
    · rw [Sum.inl_injective (P.crossing_injective (a₁ := .inl _) (a₂ := .inl _) h)]
    · exact absurd (P.crossing_injective (a₁ := .inl _) (a₂ := .inr _) h) Sum.inl_ne_inr
    · rw [Sum.inl_injective (Q.crossing_injective (a₁ := .inl _) (a₂ := .inl _) h)]
    · exact absurd (Q.crossing_injective (a₁ := .inl _) (a₂ := .inr _) h) Sum.inl_ne_inr
    · exact absurd (P.crossing_injective (a₁ := .inr _) (a₂ := .inl _) h) Sum.inr_ne_inl
    · rw [Sum.inr_injective (P.crossing_injective (a₁ := .inr _) (a₂ := .inr _) h)]
    · exact absurd (Q.crossing_injective (a₁ := .inr _) (a₂ := .inl _) h) Sum.inr_ne_inl
    · rw [Sum.inr_injective (Q.crossing_injective (a₁ := .inr _) (a₂ := .inr _) h)]
  crosses := by rintro (c | c); exacts [P.crosses c, Q.crosses c]
  meet := by
    have key : ∀ e e', segment ℝ (P.tail e) (P.head e) ∩ segment ℝ (Q.tail e') (Q.head e') ⊆
        ({P.tail e, P.head e} : Set (ℝ × ℝ)) ∩ {Q.tail e', Q.head e'} := by
      rintro e e' x ⟨hx, hx'⟩
      rw [← convexHull_pair] at hx'
      obtain ⟨hmem, hint⟩ := mem_of_mem_hull hU
        (insert_subset (hQ e').1 (singleton_subset_iff.2 (hQ e').2)) (hP.1 e) hx hx'
      refine ⟨(hPQ x ?_ hint).1 e hx, hmem⟩
      rcases hmem with rfl | rfl
      exacts [.inl ⟨e', rfl⟩, .inr ⟨e', rfl⟩]
    rintro (e | e) (e' | e') hne hc <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · exact P.meet e e' (fun h => hne (congrArg _ h)) fun c =>
        ⟨fun h => (hc (.inl c)).1 ⟨congrArg _ h.1, congrArg _ h.2⟩,
          fun h => (hc (.inl c)).2 ⟨congrArg _ h.1, congrArg _ h.2⟩⟩
    · exact key e e'
    · rw [inter_comm, inter_comm ({Q.tail e, Q.head e} : Set (ℝ × ℝ))]
      exact key e' e
    · exact Q.meet e e' (fun h => hne (congrArg _ h)) fun c =>
        ⟨fun h => (hc (.inr c)).1 ⟨congrArg _ h.1, congrArg _ h.2⟩,
          fun h => (hc (.inr c)).2 ⟨congrArg _ h.1, congrArg _ h.2⟩⟩
  quad_edge := by
    rintro (c | c) (e | e) h₁ h₂ <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq] at h₁ h₂ ⊢
    · exact P.quad_edge c e h₁ h₂
    · rintro x ⟨hx, hx'⟩
      rw [← convexHull_pair] at hx'
      obtain ⟨hmem, hint⟩ := mem_of_mem_hull hU
        (insert_subset (hQ e).1 (singleton_subset_iff.2 (hQ e).2)) (hP.2 c) hx hx'
      refine ⟨(hPQ x ?_ hint).2 c hx, hmem⟩
      rcases hmem with rfl | rfl
      exacts [.inl ⟨e, rfl⟩, .inr ⟨e, rfl⟩]
    · rintro x ⟨hx, hx'⟩
      obtain ⟨hmem, hint⟩ := mem_of_mem_hull hU (Q.corners_subset hQ c) (hP.1 e) hx' hx
      exact ⟨hmem, (hPQ x (Q.corners_subset_vertices c hmem) hint).1 e hx'⟩
    · exact Q.quad_edge c e h₁ h₂
  quad_quad := by
    have key : ∀ c c', convexHull ℝ (P.corners c) ∩ convexHull ℝ (Q.corners c') ⊆
        P.corners c ∩ Q.corners c' := by
      rintro c c' x ⟨hx, hx'⟩
      obtain ⟨hmem, hint⟩ := mem_of_mem_hull hU (Q.corners_subset hQ c') (hP.2 c) hx hx'
      exact ⟨(hPQ x (Q.corners_subset_vertices c' hmem) hint).2 c hx, hmem⟩
    rintro (c | c) (c' | c') h <;> simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    · exact P.quad_quad c c' fun e => h (congrArg _ e)
    · exact key c c'
    · rintro x ⟨hx, hx'⟩
      exact (key c' c ⟨hx', hx⟩).symm
    · exact Q.quad_quad c c' fun e => h (congrArg _ e)

end Glue

/-- The piece is closed: where a segment ends one starts, and where one starts one ends. -/
def IsClosed (P : Piece ι κ) : Prop :=
  (∀ e, ∃ e', P.tail e' = P.head e) ∧ ∀ e, ∃ e', P.head e' = P.tail e

/-- A closed piece is an uncoloured diagram, its segments and crossings numbered as asked. -/
def toDiagram (P : Piece ι κ) (hP : P.IsClosed) {n k : ℕ} (e : ι ≃ Fin n) (f : κ ≃ Fin k) :
    DrawnDiagram where
  numEdges := n
  tail i := P.tail (e.symm i)
  head i := P.head (e.symm i)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head i := P.tail_ne_head _
  existsUnique_next i := by
    obtain ⟨x, hx⟩ := hP.1 (e.symm i)
    exact ⟨e x, by simpa using hx, fun j hj => by
      rw [← P.tail_injective (hj.trans hx.symm), Equiv.apply_symm_apply]⟩
  existsUnique_prev i := by
    obtain ⟨x, hx⟩ := hP.2 (e.symm i)
    exact ⟨e x, by simpa using hx, fun j hj => by
      rw [← P.head_injective (hj.trans hx.symm), Equiv.apply_symm_apply]⟩
  colour_next _ _ _ := rfl
  numCrossings := k
  overEdge c := e (P.overEdge (f.symm c))
  underEdge c := e (P.underEdge (f.symm c))
  crossing_injective := by
    have h := e.injective.comp (P.crossing_injective.comp
      (Sum.map_injective.2 ⟨f.symm.injective, f.symm.injective⟩))
    convert h using 1
    funext x
    rcases x with c | c <;> rfl
  crosses c := by simpa using P.crosses (f.symm c)
  meet i j hij hc := by
    refine P.meet _ _ (e.symm.injective.ne hij) fun c => ?_
    obtain ⟨c, rfl⟩ := f.symm.surjective c
    exact ⟨fun h => (hc c).1 ⟨e.eq_symm_apply.1 h.1, e.eq_symm_apply.1 h.2⟩,
      fun h => (hc c).2 ⟨e.eq_symm_apply.1 h.1, e.eq_symm_apply.1 h.2⟩⟩
  quad_edge c i h₁ h₂ := by
    simpa using P.quad_edge (f.symm c) (e.symm i) (fun h => h₁ (e.symm_apply_eq.1 h))
      fun h => h₂ (e.symm_apply_eq.1 h)
  quad_quad c c' h := by simpa using P.quad_quad _ _ (f.symm.injective.ne h)

end Piece

end FloerLinks.MovePlacement

end
