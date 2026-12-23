/-
Regions of named tetrahedra and pseudomanifolds with boundary.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.BoundaryTriangles
import Canon.Lemmas.Topology.TetrahedralGluing.Region
import Canon.Published2.Pseudomanifold.WithBoundary

/-!
# Regions of named tetrahedra

A region of the proofs is a finite set of tetrahedra, given by their vertices, together with
triangles, its ports, such that every triangle occurs twice or not at all.  This means that the
tetrahedra generate a pseudomanifold with boundary, and that the ports are the boundary triangles,
each of them once.

## Main statements

* `Published2.Links.GluingRegion.isRegion_iff`: regions are pseudomanifolds with boundary.
-/

open Finset Published2.Pseudomanifold Published2.SimplicialComplex TetrahedralGluing

namespace Published2.Links.GluingRegion

variable {U B : Type} [DecidableEq U] {F : Finset (Finset U)}

omit [DecidableEq U] in
/-- The facets of the complex that a set of tetrahedra generates are the tetrahedra. -/
theorem mem_facets_generatedBy (hF : ∀ s ∈ F, s.card = 4) {s : Finset U} :
    s ∈ PureComplex.facets (generatedBy (F : Set (Finset U))) 3 ↔ s ∈ F := by
  constructor
  · rintro ⟨⟨-, t, ht, hst⟩, hs⟩
    rwa [eq_of_subset_of_card_le hst (by rw [hF t ht, hs])]
  · exact fun hs => ⟨⟨card_pos.1 (by rw [hF s hs]; norm_num), s, hs, subset_rfl⟩, hF s hs⟩

/-- Tetrahedra generate a pseudomanifold with boundary exactly if each triangle lies in at most two
of them. -/
theorem isPseudomanifoldWithBoundary_iff (hF : ∀ s ∈ F, s.card = 4) :
    IsPseudomanifoldWithBoundary (generatedBy (F : Set (Finset U))) 3 ↔
      ∀ t : Finset U, t.card = 3 → (F.filter (t ⊆ ·)).card ≤ 2 := by
  have key (t : Finset U) : {s ∈ PureComplex.facets (generatedBy (F : Set (Finset U))) 3 |
      t ⊆ s}.encard = (F.filter (t ⊆ ·)).card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext s
    simp [mem_facets_generatedBy hF]
  constructor
  · intro h t ht
    rcases (F.filter (t ⊆ ·)).eq_empty_or_nonempty with h0 | ⟨s, hs⟩
    · simp [h0]
    · rw [mem_filter] at hs
      exact_mod_cast key t ▸ h.encard_facets_le t
        ⟨⟨s, (mem_facets_generatedBy hF).2 hs.1, hs.2⟩, ht⟩
  · refine fun h => ⟨fun s ⟨_, t, ht, hst⟩ => ⟨t, (mem_facets_generatedBy hF).2 ht, hst⟩, ?_⟩
    intro t ht
    rw [key]
    exact_mod_cast h t ht.2

/-- **Regions.**  Tetrahedra `F` with ports `w` are a region exactly if `F` generates a
pseudomanifold with boundary and the triangles of the ports are the boundary triangles, each of
them once. -/
theorem isRegion_iff [Fintype B] {w : B → Fin 4 → U} :
    IsRegion F w ↔ (∀ s ∈ F, s.card = 4) ∧
      IsPseudomanifoldWithBoundary (generatedBy (F : Set (Finset U))) 3 ∧
        Set.BijOn (portTriangle w) Set.univ
          (PureComplex.facets (boundary (generatedBy (F : Set (Finset U))) 3) 2) := by
  have hone (hw : ∀ b b', portTriangle w b = portTriangle w b' → b = b') (t : Finset U) :
      (univ.filter fun b => portTriangle w b = t).card ≤ 1 :=
    card_le_one.2 fun b hb b' hb' =>
      hw b b' ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm)
  have hpos (t : Finset U) :
      0 < (univ.filter fun b => portTriangle w b = t).card ↔ ∃ b, portTriangle w b = t := by
    simp [card_pos, Finset.Nonempty]
  have hb (hF : ∀ s ∈ F, s.card = 4) (t : Finset U) :
      t ∈ PureComplex.facets (boundary (generatedBy (F : Set (Finset U))) 3) 2 ↔
        t.card = 3 ∧ (F.filter (t ⊆ ·)).card = 1 :=
    (TriangleSurface.mem_boundaryTriangles_iff hF).symm.trans
      Canon.TriangleSurface.mem_boundaryTriangles
  constructor
  · intro h
    refine ⟨h.card_four, (isPseudomanifoldWithBoundary_iff h.card_four).2 fun t ht => ?_,
      fun b _ => (hb h.card_four _).2 ⟨h.card_port b, ?_⟩, fun b _ b' _ => h.port_injective b b',
      fun t ht => ?_⟩
    · have := h.degree t ht
      rw [triangleDegree] at this
      omega
    · have h1 := h.degree _ (h.card_port b)
      have h2 := hone h.port_injective (portTriangle w b)
      have h3 := (hpos (portTriangle w b)).2 ⟨b, rfl⟩
      rw [triangleDegree] at h1
      omega
    · obtain ⟨h3, h1⟩ := (hb h.card_four t).1 ht
      have := h.degree t h3
      rw [triangleDegree] at this
      exact ((hpos t).1 (by omega)).imp fun b hb => ⟨trivial, hb⟩
  · rintro ⟨hF, h, hw⟩
    have hinj (b b') (e : portTriangle w b = portTriangle w b') : b = b' :=
      hw.injOn trivial trivial e
    refine ⟨hF, fun b => ((hb hF _).1 (hw.mapsTo (Set.mem_univ b))).1, hinj, fun t ht => ?_⟩
    have h1 := (isPseudomanifoldWithBoundary_iff hF).1 h t ht
    have h2 := hone hinj t
    have h3 : (F.filter (t ⊆ ·)).card = 1 ↔ ∃ b, portTriangle w b = t :=
      ⟨fun h1 => (hw.surjOn ((hb hF t).2 ⟨ht, h1⟩)).imp fun b hb => hb.2,
        fun ⟨b, e⟩ => ((hb hF t).1 (e ▸ hw.mapsTo (Set.mem_univ b))).2⟩
    rw [← hpos] at h3
    rw [triangleDegree]
    omega

end Published2.Links.GluingRegion
