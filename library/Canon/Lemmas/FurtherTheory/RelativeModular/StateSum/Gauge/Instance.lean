/-
The hypotheses of the sweep for the complex of an H-triangulation.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedTriangulation
import Canon.Lemmas.SpineCalculus.QuasiRegular.VertexSphere
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.StarSphere
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# The star of a vertex of an H-triangulation

The complex of an H-triangulation has two edges of the link at every vertex, and the link of a
vertex as incidences of the triangulation is one of the complex, as the sweep of the star of a
vertex needs.

## Main results

* `SpineCalculus.exists_two_linkEdges_toTetComplex`: the two edges of the link.
* `SpineCalculus.exists_isStarSphere_toTetComplex`: the star of a vertex is a triangulated
  sphere.
-/

open TuraevViro
open scoped Manifold Classical

noncomputable section

namespace SpineCalculus

section Rename

open Finset

variable {F E V F' E' V' : Type*} [DecidableEq F]

/-- A connected set renamed is connected. -/
theorem IsLinkedSet.map_equiv [DecidableEq F'] {r : F → F → Prop} {r' : F' → F' → Prop}
    {S : Finset F}
    (h : IsLinkedSet r S) (g : F ≃ F') (hr : ∀ a b, r a b → r' (g a) (g b)) :
    IsLinkedSet r' (S.map g.toEmbedding) := by
  intro C hC hne hne'
  obtain ⟨c, hc⟩ := hne
  obtain ⟨d, hd⟩ := hne'
  rw [Finset.mem_sdiff, Finset.mem_map_equiv] at hd
  obtain ⟨a, ha, b, hb, hab⟩ := h (C.map g.symm.toEmbedding)
    (fun x hx => by simpa using hC (by simpa using hx : g x ∈ C))
    ⟨g.symm c, by simpa using hc⟩ ⟨g.symm d, by simp [hd.1, hd.2]⟩
  rw [Finset.mem_map_equiv] at ha
  simp only [Finset.mem_sdiff, Finset.mem_map_equiv] at hb
  exact ⟨g a, ha, g b, by simpa using hb, hr a b hab⟩

variable [Fintype F] [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] {_ : Fintype F'}
  {_ : Fintype E'} {_ : Fintype V'} {_ : DecidableEq E'} {_ : DecidableEq V'}

/-- A sphere with its triangles, edges and vertices renamed. -/
def LinkSphere.renamed {_ : DecidableEq F'} (S : LinkSphere F E V) (gF : F ≃ F') (gE : E ≃ E')
    (gV : V ≃ V') :
    LinkSphere F' E' V' where
  sides t := (S.sides (gF.symm t)).map gE.toEmbedding
  ends e := (S.ends (gE.symm e)).map gV.toEmbedding
  card_ends e := by simp [S.card_ends]
  card_sides t := by simp [S.card_sides]
  sides_at t v := by
    simpa [filter_map, Function.comp_def] using S.sides_at (gF.symm t) (gV.symm v)
  two_triangles e := by
    rw [← S.two_triangles (gE.symm e)]
    exact card_equiv gF.symm fun t => by simp
  linked := by
    have h := S.linked.map_equiv
      (r' := fun t t' => ∃ e, e ∈ (S.sides (gF.symm t)).map gE.toEmbedding ∧
        e ∈ (S.sides (gF.symm t')).map gE.toEmbedding) gF
      fun a b ⟨e, h, h'⟩ => ⟨gE e, by simpa using h, by simpa using h'⟩
    simpa using h
  ring v := by
    have h := (S.ring (gV.symm v)).map_equiv
      (r' := fun t t' => ∃ e, e ∈ (S.sides (gF.symm t)).map gE.toEmbedding ∧
        e ∈ (S.sides (gF.symm t')).map gE.toEmbedding ∧
        v ∈ (S.ends (gE.symm e)).map gV.toEmbedding) gF
      fun a b ⟨e, h, h', hv⟩ =>
        ⟨gE e, by simpa using h, by simpa using h', by simpa using hv⟩
    convert h using 1
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv]
    exact ⟨fun ⟨e, h, h'⟩ => ⟨gE.symm e, h, h'⟩,
      fun ⟨e, h, h'⟩ => ⟨gE e, by simpa using h, by simpa using h'⟩⟩
  exists_edge v := by
    obtain ⟨e, he⟩ := S.exists_edge (gV.symm v)
    exact ⟨gE e, by simpa using he⟩
  euler := by
    rw [← Fintype.card_congr gF, ← Fintype.card_congr gE, ← Fintype.card_congr gV, S.euler]

/-- The sides in a renamed sphere. -/
theorem LinkSphere.mem_renamed_sides {_ : DecidableEq F'} {S : LinkSphere F E V}
    {gF : F ≃ F'} {gE : E ≃ E'}
    {gV : V ≃ V'} {t : F'} {e : E'} :
    e ∈ (S.renamed gF gE gV).sides t ↔ gE.symm e ∈ S.sides (gF.symm t) :=
  mem_map_equiv

/-- The ends in a renamed sphere. -/
theorem LinkSphere.mem_renamed_ends {_ : DecidableEq F'} {S : LinkSphere F E V}
    {gF : F ≃ F'} {gE : E ≃ E'}
    {gV : V ≃ V'} {e : E'} {v : V'} :
    v ∈ (S.renamed gF gE gV).ends e ↔ gV.symm v ∈ S.ends (gE.symm e) :=
  mem_map_equiv

end Rename

variable {M : Type} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

/-- A point at a corner is an end of an edge exactly when it is one of its ends as a point. -/
theorem mem_vertexEnds_iff {v : cornerSet H} {e : H.tri.Edge} :
    v ∈ vertexEnds H e ↔ v.1 ∈ edgeEnds H.quasiRegular e := by
  rw [← map_vertexEnds H e, Sym2.mem_map]
  exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, hw, hwv⟩ => Subtype.ext hwv ▸ hw⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- At every vertex of the complex of an H-triangulation two edges of the link end. -/
theorem exists_two_linkEdges_toTetComplex (hπ : H.tri.IsPositiveNumbering o π)
    (v : (toTetComplex H hπ).Vertex) :
    ∃ eS eN : (toTetComplex H hπ).Edge, v ∈ (toTetComplex H hπ).ends eS ∧
      v ∈ (toTetComplex H hπ).ends eN ∧ eS ≠ eN ∧
      ∀ e, e ∈ (toTetComplex H hπ).link ∧ v ∈ (toTetComplex H hπ).ends e ↔ e = eS ∨ e = eN := by
  obtain ⟨⟨t, a⟩, hv⟩ := v.2
  have h2 := H.two_edges t a (simplexPoint H.quasiRegular t ⟨_, single_mem_stdSimplex ℝ a⟩) rfl
  change {e ∈ H.linkEdges | cornerPoint H.quasiRegular t a ∈ H.tri.edgeSet e}.ncard = 2 at h2
  simp only [cornerPoint_mem_edgeSet_iff] at h2
  obtain ⟨eS, eN, hne, heq⟩ := Set.ncard_eq_two.1 h2
  have key : ∀ e, e ∈ H.linkEdges ∧ v ∈ vertexEnds H e ↔ e = eS ∨ e = eN := fun e => by
    rw [mem_vertexEnds_iff, ← hv]
    exact (Set.ext_iff.1 heq e).trans (by simp)
  exact ⟨eS, eN, ((key eS).2 (.inl rfl)).2, ((key eN).2 (.inr rfl)).2, hne, key⟩

/-- The star of a vertex of the complex of an H-triangulation is a triangulated sphere. -/
theorem exists_isStarSphere_toTetComplex [T2Space M] (hπ : H.tri.IsPositiveNumbering o π)
    (v : (toTetComplex H hπ).Vertex) : ∃ L, (toTetComplex H hπ).IsStarSphere v L := by
  set S := vertexSphere H.quasiRegular v.1 (by obtain ⟨⟨t, a⟩, h⟩ := v.2; exact ⟨t, a, h⟩)
  have hvertex : ∀ t i, (toTetComplex H hπ).vertex t i = v ↔
      cornerPoint H.quasiRegular t (π t i) = v.1 := fun t i =>
    Subtype.ext_iff
  have hT : ∀ t : H.tri.Tet, (∃ a, cornerPoint H.quasiRegular t a = v.1) ↔
      ∃ i, (toTetComplex H hπ).vertex t i = v := fun t => by
    simp only [hvertex]
    exact (π t).surjective.exists
  have hF : ∀ f : H.tri.Face,
      IsConeFace H.quasiRegular v.1 f ↔ (toTetComplex H hπ).IsFaceAt v f := fun f => by
    set s := H.tri.side (f, false)
    show (∃ b, b ≠ s.2 ∧ cornerPoint H.quasiRegular s.1 b = v.1) ↔
      ∃ b, b ≠ (π s.1).symm s.2 ∧ (toTetComplex H hπ).vertex s.1 b = v
    rw [(π s.1).surjective.exists]
    refine exists_congr fun b => and_congr ?_ (hvertex _ _).symm
    exact (not_congr (Equiv.eq_symm_apply _)).symm
  refine ⟨S.renamed (Equiv.subtypeEquivRight hT) (Equiv.subtypeEquivRight hF)
    (Equiv.subtypeEquivRight fun e => mem_vertexEnds_iff.symm),
    ⟨fun t f => ?_, fun f e => ?_⟩⟩
  · rw [LinkSphere.mem_renamed_sides, vertexSphere_sides, mem_coneSides]
    obtain ⟨a₀, ha₀⟩ := (hT t.1).2 t.2
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨(π t.1).symm i, ?_, ?_⟩
      · rw [ne_eq, hvertex, Equiv.apply_symm_apply, ← ha₀]
        exact fun h => ne_of_side_eq ha₀ hi (cornerPoint_injective _ _ h).symm
      · show (H.tri.side.symm (t.1, π t.1 ((π t.1).symm i))).1 = f.1
        rw [Equiv.apply_symm_apply]
        exact hi
    · rintro ⟨a, -, ha⟩
      exact ⟨π t.1 a, ha⟩
  · rw [LinkSphere.mem_renamed_ends, vertexSphere_ends]
    constructor
    · intro h
      obtain ⟨a₀, hne, ha₀⟩ := (hF f.1).2 f.2
      obtain ⟨b, hbi, hba, hb⟩ := (mem_coneEnds_iff ha₀ (i := (H.tri.side (f.1, false)).2)
        (f := (Equiv.subtypeEquivRight hF).symm f)
        (show (H.tri.side.symm (H.tri.side (f.1, false))).1 = f.1 by simp)).1 h
      set s := H.tri.side (f.1, false)
      refine ⟨s.1, (π s.1).symm s.2, (π s.1).symm a₀, (π s.1).symm b, ?_,
        (π s.1).symm.injective.ne hne, (π s.1).symm.injective.ne hbi,
        (π s.1).symm.injective.ne hba.symm, ?_, ?_⟩
      · show (H.tri.side.symm (s.1, π s.1 ((π s.1).symm s.2))).1 = f.1
        simp [s]
      · rw [hvertex, Equiv.apply_symm_apply, ha₀]
      · show edgeOf H.tri s.1 (π s.1 ((π s.1).symm a₀)) (π s.1 ((π s.1).symm b)) = e.1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hb
    · rintro ⟨t, a, b, c, hta, -, hca, hbc, hbv, hbe⟩
      exact (mem_coneEnds_iff ((hvertex t b).1 hbv) (i := π t a)
        (f := (Equiv.subtypeEquivRight hF).symm f) hta).2
        ⟨π t c, (π t).injective.ne hca, (π t).injective.ne hbc.symm, hbe⟩

end SpineCalculus
