/-
The star of a vertex of a complex as a triangulated sphere.
-/
import Canon.Lemmas.SpineCalculus.Sweep.Steps
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Complement

/-!
# The star of a vertex

A sphere is the link of a vertex `v` when its triangles, edges and vertices are the tetrahedra,
faces and edges at `v`. A set of triangles with at most two boundary edges at each vertex is then
a set of tetrahedra along which `v` can be split.

## Main definitions and results

* `SpineCalculus.TetComplex.IsStarSphere`: a triangulated sphere is the link of a vertex.
* `SpineCalculus.TetComplex.IsStarSphere.isSplitSet`: the sets along which the vertex splits.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

variable {K : TetComplex} {v : K.Vertex}

variable (K v) in
/-- The triangles, edges and vertices of a sphere are the tetrahedra, faces and edges at `v` with
their incidences. -/
structure IsStarSphere (L : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v}
    {f : K.Face // K.IsFaceAt v f} {e : K.Edge // v ∈ K.ends e}) : Prop where
  /-- The sides of a tetrahedron at `v`. -/
  mem_sides : ∀ t f, f ∈ L.sides t ↔ ∃ a, K.vertex t.1 a ≠ v ∧ K.faceOf t.1 a = f.1
  /-- The edges at `v` of a face. -/
  mem_ends : ∀ f e, e ∈ L.ends f ↔ ∃ t a b c, K.faceOf t a = f.1 ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
    K.vertex t b = v ∧ K.edge t b c = e.1

variable {L : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v} {f : K.Face // K.IsFaceAt v f}
  {e : K.Edge // v ∈ K.ends e}} (hL : K.IsStarSphere v L)

/-- A set of tetrahedra at `v` as a set of tetrahedra. -/
abbrev starTets (X : Finset {t : K.Tet // ∃ i, K.vertex t i = v}) : Finset K.Tet :=
  X.map (Function.Embedding.subtype _)

include hL in
/-- A set of the star with at most two boundary edges at each vertex of the sphere is a split
set. -/
theorem IsStarSphere.isSplitSet {X : Finset {t : K.Tet // ∃ i, K.vertex t i = v}}
    (h : ∀ e, L.degree (L.cut X) e ≤ 2) : K.IsSplitSet v (starTets X) := by
  refine ⟨fun u hu => ?_, fun e => ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_map.1 hu
    exact t.2
  rcases (K.cutSectors v (starTets X) e).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · simp [h0]
  have he : v ∈ K.ends e := by
    obtain ⟨⟨-, hv, hpe⟩, -⟩ := mem_cutSectors.1 hp₀
    rw [← hpe, K.ends_edge _ _ _ (p₀.2.injective.ne (by decide : (0 : Fin 4) ≠ 2)), hv]
    exact Sym2.mem_mk_left _ _
  have key : ∀ p ∈ K.cutSectors v (starTets X) e, ∃ f ∈ (L.cut X).filter (⟨e, he⟩ ∈ L.ends ·),
      f.1 = K.faceOf p.1 (p.2 1) := by
    rintro ⟨p, P⟩ hp
    obtain ⟨⟨hpX, hv, hpe⟩, hout⟩ := mem_cutSectors.1 hp
    have h01 : P 0 ≠ P 1 := P.injective.ne (by decide)
    refine ⟨⟨_, (isFaceAt_faceOf _ _).2 ⟨_, h01, hv⟩⟩, mem_filter.2 ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨t, htX, rfl⟩ : ∃ t ∈ X, t.1 = p := by simpa using hpX
      rw [LinkSphere.mem_cut]
      refine card_eq_one.2 ⟨t, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨htX, ?_⟩, ?_⟩⟩
      · exact (hL.mem_sides _ _).2
          ⟨P 1, fun hh => h01 (K.vertex_injective _ (hv.trans hh.symm)), rfl⟩
      · intro t' ht'
        obtain ⟨ht'X, ht's⟩ := mem_filter.1 ht'
        obtain ⟨a, -, ha⟩ := (hL.mem_sides _ _).1 ht's
        rcases K.eq_or_eq_mate (x := (t.1, P 1)) (y := (t'.1, a)) ha with h' | h'
        · exact Subtype.ext (congrArg Prod.fst h')
        · exact absurd (mem_map_of_mem _ ht'X) ((congrArg Prod.fst h').symm ▸ hout)
    · exact (hL.mem_ends _ _).2 ⟨_, _, _, _, rfl, h01, P.injective.ne (by decide),
        P.injective.ne (by decide), hv, hpe⟩
  choose f hf hfeq using key
  refine le_trans ?_ (h ⟨e, he⟩)
  rw [LinkSphere.degree, ← card_attach]
  refine card_le_card_of_injOn (fun p => f p.1 p.2) (fun p _ => hf p.1 p.2) fun p _ q _ hpq => ?_
  obtain ⟨⟨u, P⟩, hp⟩ := p
  obtain ⟨⟨u', Q⟩, hq⟩ := q
  obtain ⟨⟨hu, hP0, hPe⟩, hPout⟩ := mem_cutSectors.1 hp
  obtain ⟨⟨hu', hQ0, hQe⟩, -⟩ := mem_cutSectors.1 hq
  have hface := ((hfeq _ hp).symm.trans (congrArg Subtype.val hpq)).trans (hfeq _ hq)
  rcases K.eq_or_eq_mate (x := (u, P 1)) (y := (u', Q 1)) hface.symm with h' | h'
  swap
  · exact absurd hu' ((congrArg Prod.fst h').symm ▸ hPout)
  obtain ⟨rfl, h1⟩ := Prod.mk.injEq .. ▸ h'
  have h0 : P 0 = Q 0 := K.vertex_injective u' (hP0.trans hQ0.symm)
  have h2 : P 2 = Q 2 := by
    have hh := congrArg K.ends (hPe.trans hQe.symm)
    rw [K.ends_edge _ _ _ (P.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
      K.ends_edge _ _ _ (Q.injective.ne (by decide : (0 : Fin 4) ≠ 2)), hP0, hQ0,
      Sym2.congr_right] at hh
    exact K.vertex_injective u' hh
  have key : ∀ P Q : Equiv.Perm (Fin 4), P 0 = Q 0 → P 1 = Q 1 → P 2 = Q 2 → P = Q := by decide
  exact Subtype.ext (Prod.ext rfl (key P Q h0 h1.symm h2))

/-- An edge at `v` lies on two different tetrahedra at `v`. -/
theorem exists_two_tets {e : K.Edge} (he : v ∈ K.ends e) :
    ∃ t u : {t : K.Tet // ∃ i, K.vertex t i = v}, t ≠ u ∧
      (∃ a b, a ≠ b ∧ K.vertex t.1 a = v ∧ K.edge t.1 a b = e) ∧
      ∃ a b, a ≠ b ∧ K.vertex u.1 a = v ∧ K.edge u.1 a b = e := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  rw [K.ends_edge t a b hab, Sym2.mem_iff] at he
  wlog h : v = K.vertex t a generalizing a b
  · rw [← K.edge_symm]
    exact this b a hab.symm (.inl (he.resolve_left h)) (he.resolve_left h)
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  have hρ := K.vertex_gluing (t, c)
  refine ⟨⟨t, a, h.symm⟩, ⟨_, _, (hρ a hca.symm).1.trans h.symm⟩,
    fun hh => K.mate_fst_ne (t, c) (congrArg Subtype.val hh).symm, ⟨a, b, hab, h.symm, rfl⟩,
    _, _, (K.gluing (t, c)).injective.ne hab, (hρ a hca.symm).1.trans h.symm,
    (hρ b hcb.symm).2 a hca.symm hab⟩

end TetComplex

end SpineCalculus

end
