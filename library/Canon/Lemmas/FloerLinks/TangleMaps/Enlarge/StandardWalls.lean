/-
A realisation of a piece with standard walls outside.
-/
import Canon.Lemmas.FloerLinks.RootValue.RealisedEuler
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanCollars
import Canon.Lemmas.FloerLinks.TraceFacets
import Canon.Lemmas.FloerLinks.TraceUnique

/-!
# Standard walls of a realisation

When the triangles of the piece with standard walls have the shapes at edges and the laws at
points that a foam in space has, they are a foam with the points of the given one; a decoration
goes to the facets that share inner points, so the piece with its dots is realised by it.

## Main definitions

* `FloerLinks.TangleMaps.WallFrame.fanBetween`: the undecorated foam.

## Main results

* `FloerLinks.TangleMaps.WallFrame.exists_standardWalls_of`: **the realisation.**
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine FloerLinks.Trace

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

/-- A triangle one of whose sides is covered by parts of it is covered by theirs. -/
theorem exists_mem_of_cover {P Q C x : (ℝ × ℝ) × ℝ} {S : Set ((ℝ × ℝ) × ℝ)}
    (hx : x ∈ convexHull ℝ {P, Q, C}) (hS : segment ℝ P Q ⊆ S) :
    ∃ y ∈ S, x ∈ segment ℝ y C := by
  rw [show ({P, Q, C} : Set ((ℝ × ℝ) × ℝ)) = insert C {P, Q} by grind,
    convexHull_insert (insert_nonempty P {Q}), mem_convexJoin] at hx
  obtain ⟨a, ha, y, hy, hxy⟩ := hx
  rw [mem_singleton_iff] at ha
  subst ha
  rw [convexHull_pair] at hy
  exact ⟨y, hS hy, segment_symm ℝ a y ▸ hxy⟩

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- **The rectangles are covered.** -/
theorem exists_cell_of_box {x : (ℝ × ℝ) × ℝ} {e : Fin Γ.numEdges}
    (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (hx : x.1 ∈ segment ℝ (Γ.tail e) (Γ.head e))
    (hz : x.2 ∈ Icc (0 : ℝ) 1) :
    ∃ c : FanCell U W ε ε', x ∈ convexHull ℝ (range (cellVertex U W ε ε' c)) := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 3,
      x.2 ∈ Icc (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ) := by
    rcases le_total x.2 ε with h₁ | h₁
    · exact ⟨0, hz.1, h₁⟩
    rcases le_total x.2 (1 - ε') with h₂ | h₂
    · exact ⟨1, h₁, h₂⟩
    · exact ⟨2, h₂, hz.2⟩
  set a := Γ.tail e
  set b := Γ.head e
  set lo := wallLevel ε ε' l.castSucc
  set hi := wallLevel ε ε' l.succ
  set C := layerCentre a b lo hi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan a b lo hi (show x ∈ _ from
    ⟨hx, by rw [segment_eq_Icc (hl.1.trans hl.2)]; exact hl⟩))
  have cell : ∀ {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)},
      s ∈ wallSides (localPieces U W) ε ε' a b l → ∀ {y : (ℝ × ℝ) × ℝ},
      y ∈ segment ℝ s.1 s.2 → x ∈ segment ℝ y C →
      ∃ c : FanCell U W ε ε', x ∈ convexHull ℝ (range (cellVertex U W ε ε' c)) := by
    intro s hs y hy hxy
    let c : FanCell U W ε ε' := ⟨(⟨e, he⟩, l), s, hs⟩
    have hk : ∀ k, cellVertex U W ε ε' c k ∈ convexHull ℝ (range (cellVertex U W ε ε' c)) :=
      fun k => subset_convexHull ℝ _ (mem_range_self k)
    exact ⟨c, (convex_convexHull ℝ _).segment_subset
      ((convex_convexHull ℝ _).segment_subset (hk 0) (hk 1) hy) (hk 2) hxy⟩
  have side : ∀ {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)},
      s ∈ wallSides (localPieces U W) ε ε' a b l → x ∈ convexHull ℝ {s.1, s.2, C} →
      ∃ c : FanCell U W ε ε', x ∈ convexHull ℝ (range (cellVertex U W ε ε' c)) := fun hs hx' =>
    let ⟨_, hy, hxy⟩ := exists_mem_of_cover hx' subset_rfl
    cell hs hy hxy
  have upright : ∀ {p : ℝ × ℝ}, (p = a ∨ p = b) → x ∈ convexHull ℝ {(p, lo), (p, hi), C} →
      ∃ c : FanCell U W ε ε', x ∈ convexHull ℝ (range (cellVertex U W ε ε' c)) := by
    intro p hp hx'
    obtain ⟨y, hy, hxy⟩ := exists_mem_of_cover hx' subset_rfl
    rw [← Prod.image_mk_segment_right, segment_eq_Icc (hl.1.trans hl.2)] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨z, hzS, hwz⟩ := (h.layerSteps_isChain (p := p) (e := e) (PlaneWeb.mem_segmentsThrough.2
      (hp.imp Eq.symm Eq.symm)) he l).cover w hw
    rcases hp with rfl | rfl
    · refine cell (s := ((a, z.1), (a, z.2))) (Or.inl (Or.inr ⟨z, hzS, rfl⟩)) ?_ hxy
      rw [← Prod.image_mk_segment_right, segment_eq_Icc (hwz.1.trans hwz.2)]
      exact ⟨w, hwz, rfl⟩
    · refine cell (s := ((b, z.2), (b, z.1))) (Or.inr ⟨z, hzS, rfl⟩) ?_ hxy
      rw [segment_symm, ← Prod.image_mk_segment_right, segment_eq_Icc (hwz.1.trans hwz.2)]
      exact ⟨w, hwz, rfl⟩
  have three : ∀ P Q, range (collarFan a b lo hi j) ⊆ {P, Q, C} → x ∈ convexHull ℝ {P, Q, C} :=
    fun _ _ hsub => convexHull_mono hsub hj
  fin_cases j
  · exact side (s := ((b, lo), (a, lo))) (Or.inl (Or.inl (Or.inl rfl))) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))
  · exact upright (Or.inr rfl) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))
  · exact side (s := ((a, hi), (b, hi))) (Or.inl (Or.inl (Or.inr rfl))) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))
  · exact upright (Or.inl rfl) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))

/-- A cell lies in the walls. -/
theorem cell_subset_walls (c : FanCell U W ε ε') :
    convexHull ℝ (range (cellVertex U W ε ε' c)) ⊆
      (webSupport Γ \ interior U) ×ˢ Icc (0 : ℝ) 1 := fun x hx => by
  obtain ⟨h₁, h₂⟩ := h.cell_mem_box c hx
  exact ⟨⟨mem_iUnion.2 ⟨_, h₁⟩, h.rim.notMem_interior c.1.1.2 h₁⟩,
    (h.wallLevel_mem _).1.trans h₂.1, h₂.2.trans (h.wallLevel_mem _).2⟩

variable (hshape : ∀ s, EdgeShape (fanVertex U W ε ε') (fanLabel U W ε ε') s)
  (hlaws : ∀ v ∈ points (fanVertex U W ε ε'),
    (IsInteriorLink (linkGraph (fanVertex U W ε ε') v) ∨
        IsBoundaryLink (linkGraph (fanVertex U W ε ε') v)) ∧
      IsCompatibleAt (fanVertex U W ε ε') (rightHandNext (fanVertex U W ε ε')) v)

/-- The foam without decorations. -/
def fanFoam : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := fanSize U W ε ε'
  vertex := fanVertex U W ε ε'
  prev := rightHandNext (fanVertex U W ε ε')
  vertex_injective := h.fan_vertex_injective
  triangle_injective := h.fan_triangle_injective
  sides_le := sides_le_of_edgeShape hshape
  regular_opposite := regular_opposite_of_edgeShape hshape
  prev_of_not_binding _ hs := rightHandNext_of_not_binding hs
  prev_of_binding := next_of_binding_of_edgeShape h.fan_vertex_injective hshape
  exists_thick := exists_thick_of_edgeShape h.fan_vertex_injective hshape
  thickness := Quot.lift (fanLabel U W ε ε') (label_eq_of_edgeShape hshape)
  thickness_pos f := by
    induction f using Quot.ind with
    | _ t =>
      show 0 < fanLabel U W ε ε' t
      rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanLabel_index]
      exacts [W.thickness_pos _, Γ.thickness_pos _]
  flow s hs := (thick_of_edgeShape h.fan_vertex_injective hshape s hs).1
  link v hv := (hlaws v hv).1
  compatible v hv := (hlaws v hv).2

/-- It lies in space as drawn. -/
theorem fanFoam_isEmbedded : (h.fanFoam hshape hlaws).IsEmbedded id :=
  ⟨Function.injective_id.injOn, h.fan_affineIndependent, fun t t' => (h.fan_inter t t').trans
      (by rw [image_id]; exact subset_rfl),
    fun s hs => (thick_of_edgeShape h.fan_vertex_injective hshape s hs).2⟩

/-- **The undecorated foam with standard walls.** -/
def fanBetween : FoamBetween Γ Γ' where
  toFoam := h.fanFoam hshape hlaws
  decoration _ := 1
  embedded := h.fanFoam_isEmbedded hshape hlaws
  mem_slab := fun v hv => by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact h.fan_mem_slab t k
  lower_collar := ⟨ε, ⟨h.pos, by linarith [h.room, h.posTop]⟩, h.exists_lower_fan⟩
  upper_collar := ⟨ε', ⟨h.posTop, by linarith [h.room, h.pos]⟩, h.exists_upper_fan⟩
  boundary_mem_planes := boundary_of_edgeShape hshape

/-- Over the set it has the triangles of the piece. -/
theorem localPieces_fanBetween :
    localPieces U (h.fanBetween hshape hlaws) = localPieces U W := by
  ext p
  constructor
  · rintro ⟨t, r, hall, e, e'⟩
    change Fin (fanSize U W ε ε') at t
    change ∀ i, (fanVertex U W ε ε' t i).1 ∈ U at hall
    change p.1 = (fun i => fanVertex U W ε ε' t (i + r)) at e
    change p.2 = fanLabel U W ε ε' t at e'
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · rw [fanVertex_index] at e
      rw [fanLabel_index] at e'
      exact ⟨u.1, r, u.2, e, e'⟩
    · obtain ⟨k, hk⟩ := h.cell_not_local c
      rw [fanVertex_index] at hall
      exact absurd (hall k) hk
  · rintro ⟨t, r, hall, e, e'⟩
    refine ⟨fanIndex U W ε ε' (.inl ⟨t, hall⟩), r, fun i => ?_, ?_, ?_⟩
    · show (fanVertex U W ε ε' _ i).1 ∈ U
      rw [fanVertex_index]
      exact hall i
    · show p.1 = fun i => fanVertex U W ε ε' _ (i + r)
      rw [fanVertex_index]
      exact e
    · show p.2 = fanLabel U W ε ε' _
      rw [fanLabel_index]
      exact e'

/-- In all it has those and the standard walls over the segments that leave the set. -/
theorem localPieces_univ_fanBetween :
    localPieces univ (h.fanBetween hshape hlaws) = localPieces U W ∪
      ⋃ e ∈ {e : Fin Γ.numEdges | Γ.tail e ∉ U ∨ Γ.head e ∉ U},
        wallPieces (localPieces U W) ε ε' (Γ.tail e, Γ.head e, Γ.thickness e) := by
  ext p
  constructor
  · rintro ⟨t, r, -, e, e'⟩
    change Fin (fanSize U W ε ε') at t
    change p.1 = (fun i => fanVertex U W ε ε' t (i + r)) at e
    change p.2 = fanLabel U W ε ε' t at e'
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩
    all_goals
      rw [fanVertex_index] at e
      rw [fanLabel_index] at e'
    · exact .inl ⟨u.1, r, u.2, e, e'⟩
    · exact .inr (mem_iUnion₂.2
        ⟨c.1.1.1, c.1.1.2, e', _, mem_iUnion.2 ⟨c.1.2, _, c.2.2, rfl⟩, r, e⟩)
  · rintro (hp | hp)
    · rw [← h.localPieces_fanBetween hshape hlaws] at hp
      obtain ⟨t, r, -, e, e'⟩ := hp
      exact ⟨t, r, fun _ => trivial, e, e'⟩
    · obtain ⟨e, he, e', v, hv, r, hr⟩ := mem_iUnion₂.1 hp
      obtain ⟨l, hl⟩ := mem_iUnion.1 hv
      obtain ⟨s, hs, rfl⟩ := hl
      refine ⟨fanIndex U W ε ε' (.inr ⟨(⟨e, he⟩, l), s, hs⟩), r, fun _ => trivial, ?_, ?_⟩
      · show p.1 = fun i => fanVertex U W ε ε' _ (i + r)
        rw [fanVertex_index]
        exact hr
      · show p.2 = fanLabel U W ε ε' _
        rw [fanLabel_index]
        exact e'

/-- It is walls outside. -/
theorem isRealizedBy_fanBetween :
    LocalTerm.IsRealizedBy ((1, localPieces U W, []) : LocalTerm N) U
      (h.fanBetween hshape hlaws) := by
  refine ⟨(h.localPieces_fanBetween hshape hlaws).symm, fun t ht => ?_, fun x hx => ?_,
    by simp [LocalTerm.dots], ⟨fun k => k.elim0, fun k => k.elim0, fun f => ?_⟩⟩
  · change Fin (fanSize U W ε ε') at t
    change ∃ i, (fanVertex U W ε ε' t i).1 ∉ U at ht
    show convexHull ℝ (range (fanVertex U W ε ε' t)) ⊆ _
    rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at ht ⊢
    · exact absurd (u.2 ht.choose) ht.choose_spec
    · exact h.cell_subset_walls c
  · obtain ⟨⟨hxw, hxU⟩, hz⟩ := hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hxw
    have hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U :=
      not_and_or.1 fun hb => hxU (h.strict.convex.segment_subset hb.1 hb.2 he)
    obtain ⟨c, hc⟩ := h.exists_cell_of_box hout he hz
    refine mem_iUnion.2 ⟨fanIndex U W ε ε' (.inr c), ?_⟩
    show x ∈ convexHull ℝ (range (fanVertex U W ε ε' _))
    rw [fanVertex_index]
    exact hc
  · exact (Finset.prod_eq_one fun k _ => k.elim0).symm

include hshape hlaws in
/-- **A realisation with standard walls.** -/
theorem exists_standardWalls_of {T : LocalTerm N} (hT : T.IsRealizedBy U W) :
    ∃ V : FoamBetween Γ Γ', T.IsRealizedBy U V ∧
      localPieces Set.univ V = localPieces U W ∪
        ⋃ e ∈ {e : Fin Γ.numEdges | Γ.tail e ∉ U ∨ Γ.head e ∉ U},
          wallPieces (localPieces U W) ε ε' (Γ.tail e, Γ.head e, Γ.thickness e) := by
  classical
  set V := h.fanBetween hshape hlaws
  have hV₀ : LocalTerm.IsRealizedBy ((1, T.pieces, []) : LocalTerm N) U V := by
    rw [show T.pieces = localPieces U W from hT.1]
    exact h.isRealizedBy_fanBetween hshape hlaws
  have hsupp : foamSupport W = foamSupport V :=
    (RootValue.foamSupport_of_isRealizedBy h.strict hT).trans
      (RootValue.foamSupport_of_isRealizedBy h.strict hV₀).symm
  have S : SamePolyhedron W.toFoam V.toFoam :=
    ⟨.of_isEmbedded W.embedded, .of_isEmbedded V.embedded, hsupp⟩
  obtain ⟨hTp, -, -, hdot, site, hsite, -⟩ := id hT
  have hdots : ∀ j : Fin T.dots.length, T.dots[j].1 ∈ foamSupport V ∧
      ∀ t, T.dots[j].1 ∈ convexHull ℝ (range (V.vertex t)) →
        V.toFoam.facet t = S.facetEquiv (site j) := fun j => by
    refine ⟨hsupp ▸ (hsite j).1, fun t ht => ?_⟩
    have hlocal : ∀ i, (V.vertex t i).1 ∈ U := by
      by_contra hn
      exact (hV₀.2.1 t (not_forall.1 hn) ht).1.2 (hdot _ (List.getElem_mem j.2))
    have hmem : (V.vertex t, V.thickness (V.toFoam.facet t)) ∈ T.pieces := by
      rw [show T.pieces = _ from hV₀.1]
      exact ⟨t, 0, hlocal, funext fun i => by rw [add_zero], rfl⟩
    rw [hTp] at hmem
    obtain ⟨u, r, -, e, -⟩ := hmem
    have hr : ∀ k, W.vertex u (k + r) = V.vertex t k := fun k => (congrFun e k).symm
    have hc : (∑ i : Fin 3, (1 / 3 : ℝ) • V.vertex t i) ∈ inner W.vertex u :=
      mem_inner_rotate hr (fun _ => by norm_num) (by simp)
    have m : Meets W.vertex V.vertex u t :=
      ⟨_, hc, ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp, rfl⟩⟩
    rw [← (hsite j).2 u (convexHull_mono (range_subset_iff.2 fun i =>
      show V.vertex t i ∈ range (W.vertex u) from ⟨i + r, hr i⟩) ht),
      S.facetEquiv_facet m]
  let D : DecoratedFoam ((ℝ × ℝ) × ℝ) :=
    { toFoam := V.toFoam
      decoration := fun f => ∏ j ∈ Finset.univ.filter fun j => S.facetEquiv (site j) = f,
        ⟨MvPolynomial.esymm (Fin (V.toFoam.thickness f)) ℤ T.dots[j].2,
          MvPolynomial.esymm_isSymmetric _ _ _⟩ }
  let V' : FoamBetween Γ Γ' :=
    { toDecoratedFoam := D
      embedded := V.embedded
      mem_slab := V.mem_slab
      lower_collar := V.lower_collar
      upper_collar := V.upper_collar
      boundary_mem_planes := V.boundary_mem_planes }
  refine ⟨V', ⟨hV₀.1, hV₀.2.1, hV₀.2.2.1, hdot, fun j => S.facetEquiv (site j), hdots,
    fun f => ?_⟩, h.localPieces_univ_fanBetween hshape hlaws⟩
  refine (SubmonoidClass.coe_finsetProd _ _).trans ?_
  rfl

end WallFrame

end FloerLinks.TangleMaps

end
