/-
The ideal vertices on the boundary curve of a product disc.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DiscGraph
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.FaceChart
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.ProductCurve
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Jordan.Ladder

/-!
# The ideal vertices of a product disc

The boundary curve of an essential product disc consists of two arcs between ideal vertices.  They
run in different shaded faces: a curve in one closed face, which is a disc, bounds a part of the
open face, and the product disc would be parallel to it.  So the same two shaded faces meet at both
ideal vertices.  Isotopies that keep the shaded part of the surface fix the ideal vertices, because
these are the points of the shaded part near which there are white faces.

## Main results

* `FurtherTheory.MapSurface.IsProductCurve.exists_arcs`: the two arcs.
* `FurtherTheory.MapSurface.IsProductCurve.exists_joins`: the two ideal vertices are joined in the
  graph of product discs.
* `FurtherTheory.MapSurface.apply_vertex_eq`: isotopies fix the ideal vertices.
-/

open Metric Set Topology Jordan

namespace FurtherTheory.MapSurface

/-- A connected set in the union of disjoint open sets lies in one of them. -/
theorem exists_subset_of_subset_iUnion {Y ι : Type*} [TopologicalSpace Y] {F : ι → Set Y}
    (hF : ∀ i, IsOpen (F i)) (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) {S : Set Y}
    (hS : IsConnected S) (h : S ⊆ ⋃ i, F i) : ∃ i, S ⊆ F i := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx)
  refine ⟨i, hS.isPreconnected.subset_left_of_subset_union (hF i)
    (isOpen_biUnion fun j (_ : j ≠ i) => hF j)
    (disjoint_iUnion₂_right.2 fun j hj => hd _ _ (Ne.symm hj)) (fun y hy => ?_) ⟨x, hx, hi⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h hy)
  by_cases hij : j = i
  exacts [Or.inl (hij ▸ hj), Or.inr (mem_biUnion hij hj)]

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}

/-- A product curve consists of two arcs between two ideal vertices, which run in different shaded
faces. -/
theorem IsProductCurve.exists_arcs (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    {c : Set (Surface (medialMap Q))} (hc : IsProductCurve c) {u v : IdealVertex}
    (h : Joins c s(u, v)) : u ≠ v ∧ ∃ d d' : IdealEdge, Q.edge d = u ∧ Q.edge d' = v ∧
      Q.vert d = Q.vert d' ∧ Q.vert (Q.flip d) = Q.vert (Q.flip d') ∧
      ∃ α β : Set (Surface (medialMap Q)), c = α ∪ β ∧
        IsArc α (vertex (medialMap Q) u) (vertex (medialMap Q) v) ∧
        IsArc β (vertex (medialMap Q) u) (vertex (medialMap Q) v) ∧
        α \ {vertex (medialMap Q) u, vertex (medialMap Q) v} ⊆
          openFace (medialMap Q) (.inr (Q.vert d)) ∧
        β \ {vertex (medialMap Q) u, vertex (medialMap Q) v} ⊆
          openFace (medialMap Q) (.inr (Q.vert (Q.flip d))) := by
  have huv : u ≠ v := by
    rintro rfl
    have : {x | vertex (medialMap Q) x ∈ c} = {u} := by
      ext x
      exact (h x).trans (by simp)
    simpa [this] using hc.ncard_eq
  obtain ⟨α, β, hα, hβ, hαβ, -⟩ := hc.isJordanCurve.exists_isArc_union_eq
    ((h u).2 (Sym2.mem_mk_left _ _)) ((h v).2 (Sym2.mem_mk_right _ _))
    ((vertex_injective _).ne huv)
  set p := vertex (medialMap Q) u with hp
  set q := vertex (medialMap Q) v with hq
  -- each of the two arcs runs in one shaded face
  have key {γ : Set (Surface (medialMap Q))} (hγ : IsArc γ p q) (hγc : γ ⊆ c) :
      ∃ F, γ \ {p, q} ⊆ openFace (medialMap Q) (.inr F) := by
    refine exists_subset_of_subset_iUnion (fun F => isOpen_openFace _ _)
      (fun F F' hF => disjoint_openFace _ (Sum.inr_injective.ne hF))
      ⟨closure_nonempty_iff.1 ⟨p, hγ.left_mem_closure_diff⟩, hγ.isPreconnected_diff⟩ ?_
    rintro x ⟨hx, hx'⟩
    refine ((shadedPart_eq _).le (hc.subset_shadedPart (hγc hx))).resolve_left ?_
    rintro ⟨w, rfl⟩
    exact hx' ((Sym2.mem_iff.1 ((h w).1 (hγc hx))).imp (congrArg _) (congrArg _))
  obtain ⟨F, hF⟩ := key hα (subset_union_left.trans hαβ.le)
  obtain ⟨F', hF'⟩ := key hβ (subset_union_right.trans hαβ.le)
  have hcl {γ S : Set (Surface (medialMap Q))} (hγ : IsArc γ p q) (h : γ \ {p, q} ⊆ S) :
      p ∈ closure S ∧ q ∈ closure S ∧ γ ⊆ closure S := by
    have hp := closure_mono h hγ.left_mem_closure_diff
    have hq := closure_mono h hγ.right_mem_closure_diff
    refine ⟨hp, hq, fun x hx => ?_⟩
    by_cases hx' : x ∈ ({p, q} : Set _)
    · rcases hx' with rfl | rfl
      exacts [hp, hq]
    · exact subset_closure (h ⟨hx, hx'⟩)
  obtain ⟨hpF, hqF, hαF⟩ := hcl hα hF
  obtain ⟨hpF', hqF', hβF'⟩ := hcl hβ hF'
  -- the two faces are different: the curve does not bound a part of a shaded face
  have hFF' : F ≠ F' := by
    rintro rfl
    obtain ⟨d, rfl⟩ := Q.vert_surjective F
    obtain ⟨χ, hχ, hχo, hχr, -⟩ := exists_faceChart hne d
    obtain ⟨b, hb, hbF⟩ := hc.isJordanCurve.exists_connectedComponentIn_subset hχ
      (hχo ▸ isOpen_openFace _ _) (hχr ▸ hαβ.ge.trans (union_subset hαF hβF'))
    obtain ⟨x, hx, hxW⟩ := hc.inter_nonempty b hb
    obtain ⟨W, hxW⟩ := mem_iUnion.1 hxW
    exact (disjoint_openFace _ Sum.inl_ne_inr).le_bot ⟨hxW, hχo.le (hbF hx)⟩
  obtain ⟨d, rfl, rfl, rfl⟩ := exists_edge_of_corners hFF' ((vertex_mem_closure_iff _).1 hpF)
    ((vertex_mem_closure_iff _).1 hpF')
  obtain ⟨d', rfl, hd', hd''⟩ := exists_edge_of_corners hFF' ((vertex_mem_closure_iff _).1 hqF)
    ((vertex_mem_closure_iff _).1 hqF')
  exact ⟨huv, d, d', rfl, rfl, hd'.symm, hd''.symm, α, β, hαβ.symm, hα, hβ, hF, hF'⟩

/-- A product curve passes through two ideal vertices at which the same two shaded faces meet. -/
theorem IsProductCurve.exists_joins (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    {c : Set (Surface (medialMap Q))} (hc : IsProductCurve c) :
    ∃ s ∈ (discGraph Q).edgeSet, Joins c s := by
  obtain ⟨u, v, -, h⟩ := ncard_eq_two.1 hc.ncard_eq
  have hj : Joins c s(u, v) := fun x => (Set.ext_iff.1 h x).trans Sym2.mem_iff.symm
  obtain ⟨huv, d, d', hd, hd', h₁, h₂, -⟩ := hc.exists_arcs hne hj
  exact ⟨s(u, v), ⟨huv, d, d', hd, hd', h₁, h₂, hne d⟩, hj⟩

/-- Isotopies that keep the shaded part fix the ideal vertices. -/
theorem apply_vertex_eq (g : unitInterval → Surface (medialMap Q) ≃ₜ Surface (medialMap Q))
    (hg : Continuous fun p : unitInterval × Surface (medialMap Q) => g p.1 p.2)
    (h0 : g 0 = Homeomorph.refl _)
    (hP : ∀ t, g t '' shadedPart (medialMap Q) = shadedPart (medialMap Q)) (v : IdealVertex) :
    g 1 (vertex (medialMap Q) v) = vertex (medialMap Q) v := by
  -- the ideal vertices are the points of the shaded part that are no inner points of it
  have hint : range (vertex (medialMap Q)) =
      shadedPart (medialMap Q) \ interior (shadedPart (medialMap Q)) := by
    rw [shadedPart_eq]
    refine Subset.antisymm ?_ fun x ⟨hx, hx'⟩ => hx.resolve_right fun h => hx'
      (interior_maximal subset_union_right (isOpen_iUnion fun F => isOpen_openFace _ _) h)
    rintro _ ⟨v, rfl⟩
    refine ⟨Or.inl ⟨v, rfl⟩, fun h => ?_⟩
    have hv : vertex (medialMap Q) v ∉ ⋃ F, openFace (medialMap Q) (.inr F) := fun h =>
      (mem_iUnion.1 h).elim fun F => vertex_notMem_openFace _ _ _
    obtain ⟨x, hx, hxW⟩ := mem_closure_iff.1 (mem_closure_whitePart hv) _ isOpen_interior h
    obtain ⟨W, hxW⟩ := mem_iUnion.1 hxW
    rcases interior_subset hx with ⟨w, rfl⟩ | hx
    · exact vertex_notMem_openFace _ _ _ hxW
    · obtain ⟨F, hxF⟩ := mem_iUnion.1 hx
      exact (disjoint_openFace _ Sum.inl_ne_inr).le_bot ⟨hxW, hxF⟩
  have hgt (t) : g t '' range (vertex (medialMap Q)) = range (vertex (medialMap Q)) := by
    rw [hint, image_sdiff (g t).injective, (g t).image_interior, hP]
  -- they are finitely many, so they do not move
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  obtain ⟨y, -, hy⟩ := (isPreconnected_univ (α := unitInterval)).eqOn_const_of_mapsTo
    (finite_range (vertex (medialMap Q))).isDiscrete (f := fun t => g t (vertex (medialMap Q) v))
    (hg.comp (by fun_prop : Continuous fun t => (t, vertex (medialMap Q) v))).continuousOn
    (fun t _ => (hgt t).le ⟨_, ⟨v, rfl⟩, rfl⟩) ⟨_, v, rfl⟩
  refine (hy (mem_univ 1)).trans ((hy (mem_univ 0)).symm.trans ?_)
  show g 0 _ = _
  rw [h0]
  rfl

end FurtherTheory.MapSurface
