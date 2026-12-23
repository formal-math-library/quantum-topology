import Canon.Lemmas.NormalSurfaces.OrbitCount.System
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# Edges of tetrahedra glued along a face

`NormalSurfaces.OrbitCount.EdgeGlued` relates oriented edges of tetrahedra of which some faces are
glued in pairs; the official `TetrahedralGluing.EdgeGlued` relates edges without orientation of
tetrahedra of which all faces are glued. For gluings of all faces the official relation is the other
one with the orientations forgotten, and both have the edges of the glued space as classes. For
every gluing, an oriented edge is glued to another exactly when each of its points is glued, in the
official sense `PartialGluing.Glued`, to the point that divides the other edge in the same ratio.

## Main results

* `Published2.Links.EdgeGlued.edgeGlued_iff`: the two relations, for gluings of all faces.
* `Published2.Links.EdgeGlued.edge_eq_iff`: the edges of the glued space.
* `Published2.Links.EdgeGlued.edgeGlued_iff_glued`: the relation in terms of points, for all
  gluings.
-/

open NormalSurfaces.OrbitCount TuraevViro Relation

namespace Published2.Links.EdgeGlued

variable {n : ℕ}

/-- **Edges glued along a face**, when all faces are glued: the official relation is that of
`NormalSurfaces.OrbitCount` with the orientations of the edges forgotten. -/
theorem edgeGlued_iff (g : TetrahedralGluing (Fin n)) {e e' : Edge n} (he : e.2.1 ≠ e.2.2)
    (he' : e'.2.1 ≠ e'.2.2) :
    g.EdgeGlued (e.1, tetrahedronEdge e.2.1 e.2.2 he) (e'.1, tetrahedronEdge e'.2.1 e'.2.2 he') ↔
      EdgeGlued g.toPartialGluing e e' ∨ EdgeGlued g.toPartialGluing e e'.flip := by
  obtain ⟨t, b, c⟩ := e
  obtain ⟨t', b', c'⟩ := e'
  simp only [TetrahedralGluing.EdgeGlued, EdgeGlued, TetrahedralGluing.toPartialGluing,
    tetrahedronEdge, Sym2.mem_iff, not_or, Sym2.map_mk, Sym2.eq_iff, Option.some.injEq,
    Prod.mk.injEq, Edge.flip]
  constructor
  · rintro ⟨a, ⟨hb, hc⟩, ht, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact Or.inl ⟨a, _, _, ⟨rfl, rfl⟩, hb, hc, ht.symm, h₁, h₂⟩
    · exact Or.inr ⟨a, _, _, ⟨rfl, rfl⟩, hb, hc, ht.symm, h₂, h₁⟩
  · rintro (⟨a, _, _, ⟨rfl, rfl⟩, hb, hc, ht, h₁, h₂⟩ | ⟨a, _, _, ⟨rfl, rfl⟩, hb, hc, ht, h₁, h₂⟩)
    · exact ⟨a, ⟨hb, hc⟩, ht.symm, Or.inl ⟨h₁, h₂⟩⟩
    · exact ⟨a, ⟨hb, hc⟩, ht.symm, Or.inr ⟨h₂, h₁⟩⟩

/-- Every edge of a tetrahedron has an orientation. -/
theorem exists_oriented (x : Fin n × TetrahedronEdge) :
    ∃ (e : Edge n) (he : e.2.1 ≠ e.2.2), x = (e.1, tetrahedronEdge e.2.1 e.2.2 he) := by
  obtain ⟨t, ⟨p, hp⟩⟩ := x
  induction p with
  | _ b c => exact ⟨(t, b, c), fun h => hp (Sym2.mk_isDiag_iff.2 h), rfl⟩

/-- Edges that are glued have different ends together. -/
theorem ne_iff_of_eqvGen {G : PartialGluing n} {e e' : Edge n} (h : EqvGen (EdgeGlued G) e e') :
    e.2.1 ≠ e.2.2 ↔ e'.2.1 ≠ e'.2.2 := by
  induction h with
  | rel e e' h =>
    obtain ⟨a, f, σ, -, -, -, rfl⟩ := h
    exact σ.injective.ne_iff.symm
  | refl e => exact .rfl
  | symm e e' _ ih => exact ih.symm
  | trans e d e' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The edges of the glued space**, when all faces are glued: two edges of tetrahedra become one
exactly when they name the same edge in the sense of `NormalSurfaces.OrbitCount.SameEdge`. -/
theorem edge_eq_iff (g : TetrahedralGluing (Fin n)) {e e' : Edge n} (he : e.2.1 ≠ e.2.2)
    (he' : e'.2.1 ≠ e'.2.2) :
    g.edge e.1 e.2.1 e.2.2 he = g.edge e'.1 e'.2.1 e'.2.2 he' ↔
      SameEdge g.toPartialGluing e e' := by
  constructor
  · intro h
    have key : ∀ x y, EqvGen g.EdgeGlued x y → ∀ e e' : Edge n, ∀ (he : e.2.1 ≠ e.2.2)
        (he' : e'.2.1 ≠ e'.2.2), x = (e.1, tetrahedronEdge e.2.1 e.2.2 he) →
        y = (e'.1, tetrahedronEdge e'.2.1 e'.2.2 he') → SameEdge g.toPartialGluing e e' := by
      intro x y h
      induction h with
      | rel x y h =>
        rintro e e' he he' rfl rfl
        exact ((edgeGlued_iff g he he').1 h).imp (.rel _ _) (.rel _ _)
      | refl x =>
        rintro ⟨t, b, c⟩ ⟨t', b', c'⟩ he he' rfl h
        simp only [tetrahedronEdge, Prod.mk.injEq, Subtype.mk.injEq, Sym2.eq_iff] at h
        obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
        exacts [.inl (.refl _), .inr (.refl _)]
      | symm x y _ ih => exact fun e e' he he' hx hy => (ih e' e he' he hy hx).symm
      | trans x y z _ _ ih₁ ih₂ =>
        intro e e' he he' hx hz
        obtain ⟨d, hd, hy⟩ := exists_oriented y
        exact (ih₁ e d he hd hx hy).trans (ih₂ d e' hd he' hy hz)
    exact key _ _ (Quot.eqvGen_exact h) e e' he he' rfl rfl
  · have key : ∀ e e' : Edge n, EqvGen (EdgeGlued g.toPartialGluing) e e' →
        ∀ (he : e.2.1 ≠ e.2.2) (he' : e'.2.1 ≠ e'.2.2),
        g.edge e.1 e.2.1 e.2.2 he = g.edge e'.1 e'.2.1 e'.2.2 he' := by
      intro e e' h
      induction h with
      | rel e e' h => exact fun he he' => Quot.sound ((edgeGlued_iff g he he').2 (.inl h))
      | refl e => exact fun _ _ => rfl
      | symm e e' _ ih => exact fun he he' => (ih he' he).symm
      | trans e d e' h _ ih₁ ih₂ =>
        exact fun he he' => (ih₁ he ((ne_iff_of_eqvGen h).1 he)).trans (ih₂ _ he')
    rintro (h | h)
    · exact key _ _ h he he'
    · refine (key _ _ h he he'.symm).trans (congrArg (Quot.mk _) ?_)
      exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)

/-- The point that divides an oriented edge of a tetrahedron in the ratio `s : 1 - s`. -/
def point (e : Edge n) (s : unitInterval) : Σ _ : Fin n, stdSimplex ℝ (Fin 4) :=
  ⟨e.1, AffineMap.lineMap (Pi.single e.2.1 1 : Fin 4 → ℝ) (Pi.single e.2.2 1) (s : ℝ),
    (convex_stdSimplex ℝ (Fin 4)).lineMap_mem (single_mem_stdSimplex ℝ _)
      (single_mem_stdSimplex ℝ _) s.2⟩

/-- Its barycentric coordinates. -/
theorem point_apply (e : Edge n) (s : unitInterval) (k : Fin 4) :
    ((point e s).2 : Fin 4 → ℝ) k =
      (if k = e.2.1 then 1 - (s : ℝ) else 0) + if k = e.2.2 then (s : ℝ) else 0 := by
  show AffineMap.lineMap (Pi.single e.2.1 1 : Fin 4 → ℝ) (Pi.single e.2.2 1) (s : ℝ) k = _
  simp [AffineMap.lineMap_apply_module, Pi.single_apply]

/-- **Edges glued along a face**, for every partial gluing: an oriented edge is glued to another
exactly when its points are glued, in the official sense, to the points dividing the other edge in
the same ratios. -/
theorem edgeGlued_iff_glued (G : PartialGluing n) (e e' : Edge n) :
    EdgeGlued G e e' ↔ ∀ s, G.Glued (point e s) (point e' s) := by
  constructor
  · rintro ⟨a, f, σ, h, hb, hc, rfl⟩ s
    refine ⟨a, f, σ, h, ?_, rfl, fun k => ?_⟩
    · rw [point_apply, if_neg hb, if_neg hc, add_zero]
    · simp only [point_apply, σ.injective.eq_iff]
  · intro h
    obtain ⟨a, f, σ, h, ha, hf, hσ⟩ := h ⟨1 / 3, by norm_num, by norm_num⟩
    have hb := hσ e.2.1
    have hc := hσ e.2.2
    rw [point_apply] at ha
    simp only [point_apply, if_true] at hb hc
    refine ⟨a, f, σ, h, fun hab => ?_, fun hac => ?_, Prod.ext hf.symm (Prod.ext ?_ ?_)⟩
    · rw [if_pos hab] at ha
      split_ifs at ha <;> norm_num at ha
    · rw [if_pos hac] at ha
      split_ifs at ha <;> norm_num at ha
    · by_contra hne
      rw [if_neg (Ne.symm hne)] at hb
      split_ifs at hb <;> norm_num at hb
    · by_contra hne
      rw [if_neg (Ne.symm hne)] at hc
      split_ifs at hc <;> norm_num at hc

end Published2.Links.EdgeGlued
