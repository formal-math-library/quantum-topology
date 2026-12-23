/-
Foams in a slab that need not be embedded.
-/
import Canon.LinkPoly.FoamEvaluation.Stack

/-!
# Slab foams

A slab foam from a web `Γ₀` to a web `Γ₁` is a decorated foam with vertices in the slab
`ℝ² × [0, 1]` that is the product of the two webs with an interval near the two planes and whose
facets follow each other by the right hand at the bindings that leave the planes.  It need not be
embedded.  So any pattern of gluing between the two webs gives one, whatever their places in the
plane, and it can still be stacked with foams between webs: the evaluation is defined for foams
that do not lie in space.

* `GlFoam.SlabFoam`: the structure.
* `GlFoam.FoamBetween.toSlab`: a foam between webs as a slab foam.
* `GlFoam.SlabFoam.exists_topSide`, `GlFoam.SlabFoam.exists_bottomSide`: the sides in the two
  planes.
-/

namespace GlFoam

open Triangulation

/-- A decorated foam in the slab that is a product near the two planes, right-handed at the
bindings that leave them, and with its boundary in them.  It need not be embedded. -/
structure SlabFoam (bottom top : PlaneWeb) extends DecoratedFoam ((ℝ × ℝ) × ℝ) where
  /-- The vertices lie in the slab. -/
  mem_slab : ∀ v ∈ points toFoam.vertex, v.2 ∈ Set.Icc (0 : ℝ) 1
  /-- Near the lower plane the foam is the product of the bottom web with an interval. -/
  lower_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, toFoam.HasLowerCollar bottom ε
  /-- Near the upper plane the foam is the product of the top web with an interval. -/
  upper_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, toFoam.HasUpperCollar top ε
  /-- The boundary lies in the two planes. -/
  boundary_mem_planes : ∀ s, IsBoundary toFoam.vertex s →
    ((tail toFoam.vertex s).2 = 0 ∧ (head toFoam.vertex s).2 = 0) ∨
      ((tail toFoam.vertex s).2 = 1 ∧ (head toFoam.vertex s).2 = 1)
  /-- At a binding that leaves one of the planes the facets follow each other by the right
  hand. -/
  rightHand : ∀ s, IsThick toFoam.vertex toFoam.prev s →
    (∃ v ∈ edge toFoam.vertex s, v.2 = 0 ∨ v.2 = 1) →
    RightHandOrder (tail toFoam.vertex s - head toFoam.vertex s)
      (toFoam.vertex s.1 (s.2 + 2) - head toFoam.vertex s)
      (toFoam.vertex (toFoam.prev s).1 ((toFoam.prev s).2 + 2) - head toFoam.vertex s)
      (toFoam.vertex (toFoam.prev (toFoam.prev s)).1 ((toFoam.prev (toFoam.prev s)).2 + 2) -
        head toFoam.vertex s)

/-- A foam between webs is a slab foam. -/
abbrev FoamBetween.toSlab {Γ₀ Γ₁ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) : SlabFoam Γ₀ Γ₁ where
  toDecoratedFoam := F.toDecoratedFoam
  mem_slab := F.mem_slab
  lower_collar := F.lower_collar
  upper_collar := F.upper_collar
  boundary_mem_planes := F.boundary_mem_planes
  rightHand s hs _ := F.embedded.2.2.2 s hs

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂)

/-- Every vertex of a slab foam lies in the slab. -/
theorem height_mem (t : Fin F.numTriangles) (k : Fin 3) :
    (F.vertex t k).2 ∈ Set.Icc (0 : ℝ) 1 :=
  F.mem_slab _ (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)

/-- Near the upper plane: every segment of the top web has one side there, directed along it,
and there are no other sides in the plane. No triangle lies in the plane. -/
theorem exists_topSide : ∃ top : Fin Γ₁.numEdges → Fin F.numTriangles × Fin 3,
    (∀ e, tail F.vertex (top e) = (Γ₁.tail e, 1) ∧ head F.vertex (top e) = (Γ₁.head e, 1) ∧
      F.thickness (F.toFoam.facet (top e).1) = Γ₁.thickness e) ∧
    (∀ s, (tail F.vertex s).2 = 1 → (head F.vertex s).2 = 1 → ∃ e, s = top e) ∧
    ∀ t, ∃ k, (F.vertex t k).2 ≠ 1 := by
  obtain ⟨ε, ⟨hε0, hε1⟩, fan, hfan, hcover⟩ := F.upper_collar
  choose hth r hr using hfan
  refine ⟨fun e => (fan (e, 0), r e 0), fun e => ⟨?_, ?_, hth e 0⟩, fun s h0 h1 => ?_, fun t => ?_⟩
  · have := hr e 0 0
    rw [zero_add] at this
    simpa [tail, collarFan] using this
  · have := hr e 0 1
    rw [add_comm] at this
    simpa [head, collarFan] using this
  · obtain ⟨⟨e, j⟩, he⟩ := hcover s.1 s.2 h0
    obtain ⟨k, hk⟩ : ∃ k, s.2 = k + r e j := ⟨s.2 - r e j, by omega⟩
    have e0 := hr e j k
    have e1 := hr e j (k + 1)
    rw [he, ← hk] at e0
    rw [he, show k + 1 + r e j = s.2 + 1 by omega] at e1
    simp only [tail, head, e0, e1] at h0 h1
    have : j = 0 ∧ k = 0 := by
      rw [collarFan_height] at h0 h1
      split_ifs at h0 h1 <;> first
        | (exfalso; linarith)
        | omega
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨e, Prod.ext he.symm (by simpa using hk)⟩
  · by_contra hno
    push Not at hno
    obtain ⟨⟨e, j⟩, he⟩ := hcover t 0 (hno 0)
    have := hno (2 + r e j)
    rw [← he, hr e j 2] at this
    rw [collarFan_height, if_pos rfl] at this
    linarith

/-- Near the lower plane: every segment of the bottom web has one side there, directed against
it, and there are no other sides in the plane. No triangle lies in the plane. -/
theorem exists_bottomSide : ∃ bot : Fin Γ₁.numEdges → Fin G.numTriangles × Fin 3,
    (∀ e, tail G.vertex (bot e) = (Γ₁.head e, 0) ∧ head G.vertex (bot e) = (Γ₁.tail e, 0) ∧
      G.thickness (G.toFoam.facet (bot e).1) = Γ₁.thickness e) ∧
    (∀ s, (tail G.vertex s).2 = 0 → (head G.vertex s).2 = 0 → ∃ e, s = bot e) ∧
    ∀ t, ∃ k, (G.vertex t k).2 ≠ 0 := by
  obtain ⟨ε, ⟨hε0, hε1⟩, fan, hfan, hcover⟩ := G.lower_collar
  choose hth r hr using hfan
  refine ⟨fun e => (fan (e, 0), r e 0), fun e => ⟨?_, ?_, hth e 0⟩, fun s h0 h1 => ?_, fun t => ?_⟩
  · have := hr e 0 0
    rw [zero_add] at this
    simpa [tail, collarFan] using this
  · have := hr e 0 1
    rw [add_comm] at this
    simpa [head, collarFan] using this
  · obtain ⟨⟨e, j⟩, he⟩ := hcover s.1 s.2 h0
    obtain ⟨k, hk⟩ : ∃ k, s.2 = k + r e j := ⟨s.2 - r e j, by omega⟩
    have e0 := hr e j k
    have e1 := hr e j (k + 1)
    rw [he, ← hk] at e0
    rw [he, show k + 1 + r e j = s.2 + 1 by omega] at e1
    simp only [tail, head, e0, e1] at h0 h1
    have : j = 0 ∧ k = 0 := by
      rw [collarFan_height] at h0 h1
      split_ifs at h0 h1 <;> first
        | (exfalso; linarith)
        | omega
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨e, Prod.ext he.symm (by simpa using hk)⟩
  · by_contra hno
    push Not at hno
    obtain ⟨⟨e, j⟩, he⟩ := hcover t 0 (hno 0)
    have := hno (2 + r e j)
    rw [← he, hr e j 2] at this
    rw [collarFan_height, if_pos rfl] at this
    linarith

/-- The vertices in the middle plane of a triangle of the lower foam are ends of one segment of
the common web. -/
theorem exists_segment_upper (t : Fin F.numTriangles) :
    (∀ k, (F.vertex t k).2 ≠ 1) ∨ ∃ e, ∀ k, (F.vertex t k).2 = 1 →
      (F.vertex t k).1 = Γ₁.tail e ∨ (F.vertex t k).1 = Γ₁.head e := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := F.upper_collar
  by_cases h : ∀ k, (F.vertex t k).2 ≠ 1
  · exact Or.inl h
  push Not at h
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨⟨e, j⟩, rfl⟩ := hfan' t k₀ hk₀
  refine Or.inr ⟨e, fun k hk => ?_⟩
  obtain ⟨-, r, hr⟩ := hfan e j
  have hk' := hr (k - r)
  rw [sub_add_cancel] at hk'
  rw [hk'] at hk ⊢
  have := hε.1
  rcases collarFan_cases (Γ₁.tail e) (Γ₁.head e) 1 (1 - ε) j (k - r) with ⟨h1, -⟩ | h2
  · exact h1
  · rw [h2] at hk; linarith

/-- The vertices in the middle plane of a triangle of the upper foam are ends of one segment of
the common web. -/
theorem exists_segment_lower (t : Fin G.numTriangles) :
    (∀ k, (G.vertex t k).2 ≠ 0) ∨ ∃ e, ∀ k, (G.vertex t k).2 = 0 →
      (G.vertex t k).1 = Γ₁.tail e ∨ (G.vertex t k).1 = Γ₁.head e := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := G.lower_collar
  by_cases h : ∀ k, (G.vertex t k).2 ≠ 0
  · exact Or.inl h
  push Not at h
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨⟨e, j⟩, rfl⟩ := hfan' t k₀ hk₀
  refine Or.inr ⟨e, fun k hk => ?_⟩
  obtain ⟨-, r, hr⟩ := hfan e j
  have hk' := hr (k - r)
  rw [sub_add_cancel] at hk'
  rw [hk'] at hk ⊢
  have := hε.1
  rcases collarFan_cases (Γ₁.head e) (Γ₁.tail e) 0 ε j (k - r) with ⟨h1, -⟩ | h2
  · exact h1.symm
  · rw [h2] at hk; linarith

/-- A slab foam from the empty web to itself is closed. -/
theorem isClosed_of_empty (F : SlabFoam PlaneWeb.empty PlaneWeb.empty) : F.toFoam.IsClosed := by
  intro s hs
  rcases F.boundary_mem_planes s hs with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨ε, -, fan, -, hfan⟩ := F.lower_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan s.1 s.2 h
    exact e.elim0
  · obtain ⟨ε, -, fan, -, hfan⟩ := F.upper_collar
    obtain ⟨⟨e, -⟩, -⟩ := hfan s.1 s.2 h
    exact e.elim0

end SlabFoam

end GlFoam
