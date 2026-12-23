import Canon.Lemmas.Links.Proofs.BarNatan.HoleSmoothings
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramCobordism
import Canon.Other.Proofs.LinkHomology.BarNatan.SideBySide

/-!
# Cobordisms in the holes of a planar diagram

Cobordisms placed into the cylinders over the holes of a planar diagram are joined by curtains over
its arcs. The library forms the result in two ways: `BarNatan.ArcDiagram.map` records which ports
lie on one component and its genus, and `Canon.ArcCode.fillCobordism` glues the components, each
with its boundary and its Euler characteristic. The two cobordisms have the same components.

## Main results

* `Published.Links.HoleCobordisms.fillCobordism_components`: the components are the same.
-/

open Function Canon BarNatan.ArcDiagram SharedLemmasB.CobordismsWithEnds
open Published.Links.PlanarArcDiagram Published.Links.HoleSmoothings
open Canon.BarNatan (ComponentData Atom amalgamate atomMap)
open BarNatan (Port)

namespace Published.Links.HoleCobordisms

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (O O' : ∀ i, BarNatan.Smoothing (k i))

/-- The ports of the cobordism in the big cylinder, as pieces of its boundary. -/
noncomputable def outAtom : Port ((wiring D).smoothing O) ((wiring D).smoothing O') ≃
    Atom (D.fillSmoothing (others O)) (D.fillSmoothing (others O')) :=
  (portAtom _ _).trans
    ((circleEquiv D O).sumCongr ((circleEquiv D O').sumCongr (Equiv.refl (Fin l))))

/-- The place of a port on the boundary or in a hole, as a label of the glued surface. -/
noncomputable def label : (wiring D).MapVertex O O' → D.FillLabel (others O) (others O')
  | .inl x => .inl (outAtom D O O' x)
  | .inr ⟨i, p⟩ => D.holeLabel (others O) (others O') i (portAtom (O i) (O' i) p)

/-- A place with a given label. -/
noncomputable def vertex : D.FillLabel (others O) (others O') → (wiring D).MapVertex O O'
  | .inl a => .inl ((outAtom D O O').symm a)
  | .inr ⟨i, p⟩ => .inr ⟨i, .inl p⟩

theorem label_vertex (a : D.FillLabel (others O) (others O')) :
    label D O O' (vertex D O O' a) = a := by
  rcases a with a | ⟨i, p⟩
  · exact congrArg Sum.inl ((outAtom D O O').apply_symm_apply a)
  · rfl

variable {O O'} (C : ∀ i, BarNatan.Cobordism (O i) (O' i))

/-- Every place lies on the component of the place chosen for its label. -/
theorem mapGlue_vertex_label (u : (wiring D).MapVertex O O') :
    ((wiring D).mapGlue C).r u (vertex D O O' (label D O O' u)) := by
  rcases u with x | ⟨i, p | c | c⟩
  · rw [label, vertex, Equiv.symm_apply_apply]
    exact ((wiring D).mapGlue C).refl _
  · exact ((wiring D).mapGlue C).refl _
  · exact ((wiring D).mapGlue C).symm (.rel _ _ (.inr <| .inr <| .inr <| .inl ⟨i, c, rfl, rfl⟩))
  · exact ((wiring D).mapGlue C).symm
      (.rel _ _ (.inr <| .inr <| .inr <| .inr <| .inl ⟨i, c, rfl, rfl⟩))

/-- Places with one label lie on one component. -/
theorem mapGlue_of_label_eq {u v : (wiring D).MapVertex O O'}
    (h : label D O O' u = label D O O' v) : ((wiring D).mapGlue C).r u v :=
  ((wiring D).mapGlue C).trans (mapGlue_vertex_label D C u)
    (h ▸ ((wiring D).mapGlue C).symm (mapGlue_vertex_label D C v))

/-- The label of the vertical line over a marked point. -/
theorem label_endVertex (x : ArcCode.Point k l) :
    label D O O' ((wiring D).endVertex O O' (pointEquiv k l x)) =
      D.pointLabel (others O) (others O') x := by
  rcases x with ⟨i, p⟩ | q <;> rfl

theorem label_seamVertex (z : Place k l) : label D O O' ((wiring D).seamVertex O O' z) =
    D.pointLabel (others O) (others O') (point z) := by
  rcases z with x | ⟨i, p | y⟩
  · obtain ⟨x, rfl⟩ := (pointEquiv k l).surjective x
    rw [point, Equiv.symm_apply_apply]
    exact label_endVertex D x
  · rfl
  · exact y.1.elim0

/-- The pieces with boundary from which the surface is glued. -/
def pieces : Multiset (ComponentData (D.FillLabel (others O) (others O'))) :=
  D.holePieces (others O) (others O') (fun i => openPieces (C i)) +
    D.joiningPieces (others O) (others O')

/-- The closed pieces of the surface. -/
def closedHolePieces : Multiset (ComponentData (D.FillLabel (others O) (others O'))) :=
  D.holePieces (others O) (others O') fun i => closedPieces (C i)

theorem mem_holePieces {F : ∀ i, Multiset (ComponentData (Atom (others O i) (others O' i)))}
    {p : ComponentData (D.FillLabel (others O) (others O'))} :
    p ∈ D.holePieces (others O) (others O') F ↔
      ∃ i, ∃ q ∈ F i, q.map (D.holeLabel (others O) (others O') i) = p := by
  simp [ArcCode.holePieces]

theorem gluingPieces_eq : D.gluingPieces (fun i => toOther (C i)) =
    closedHolePieces D C + pieces D C := by
  rw [ArcCode.gluingPieces, closedHolePieces, pieces, ← add_assoc]
  refine congrArg (· + _) ?_
  simp only [ArcCode.holePieces, ← Multiset.bind_add, ← Multiset.map_add]
  exact Multiset.bind_congr fun i _ => congrArg _ (add_comm _ _)

theorem closedHolePieces_empty : ∀ p ∈ closedHolePieces D C, ¬p.boundary.Nonempty := by
  intro p hp
  obtain ⟨i, q, hq, rfl⟩ := (mem_holePieces D).1 hp
  exact fun h => closedPieces_empty (C i) q hq (Finset.image_nonempty.1 h)

/-- A piece with boundary lies on the component of one place. -/
theorem exists_anchor {p : ComponentData (D.FillLabel (others O) (others O'))}
    (hp : p ∈ pieces D C) :
    ∃ w, ∀ a ∈ p.boundary, ∃ u, label D O O' u = a ∧ ((wiring D).mapGlue C).r w u := by
  rcases Multiset.mem_add.1 hp with h | h
  · obtain ⟨i, q, hq, rfl⟩ := (mem_holePieces D).1 h
    obtain ⟨x, rfl⟩ := (mem_openPieces (C i)).1 hq
    refine ⟨(wiring D).holePort O O' i x, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨(wiring D).holePort O O' i y, rfl,
      .rel _ _ (.inl ⟨i, x, y, rfl, rfl, (C i).mem_cls.1 hy⟩)⟩
  · rcases D.mem_joiningPieces.1 h with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨L, rfl⟩ | ⟨L, rfl⟩
    · refine ⟨(wiring D).endVertex O O' (pointEquiv k l x), fun a ha => ?_⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
      refine ⟨_, label_endVertex D y, ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ((wiring D).mapGlue C).refl _
      · rw [Finset.mem_singleton.1 hy, ← wiring_pair]
        exact .rel _ _ (.inr <| .inl ⟨_, rfl, rfl⟩)
    · refine ⟨(wiring D).botLoop O O' (.inl c), fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨_, rfl, ((wiring D).mapGlue C).refl _⟩
      · rw [Finset.mem_singleton.1 ha]
        exact ⟨(wiring D).topLoop O O' (.inl c), rfl, .rel _ _ (.inr <| .inr <| .inl ⟨c, rfl, rfl⟩)⟩
    · obtain ⟨γ, rfl⟩ := (loopEquiv D O).surjective L
      refine ⟨(wiring D).botLoop O O' (.inr (.inr γ)), fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨_, rfl, ((wiring D).mapGlue C).refl _⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨_, label_endVertex D x, .rel _ _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl
          ⟨γ, place x, (mem_loopPoints_loopOf D O γ x).1 hx, rfl, rfl⟩)⟩
    · obtain ⟨γ, rfl⟩ := (loopEquiv D O').surjective L
      refine ⟨(wiring D).topLoop O O' (.inr (.inr γ)), fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨_, rfl, ((wiring D).mapGlue C).refl _⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨_, label_endVertex D x, .rel _ _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
          .inl ⟨γ, place x, (mem_loopPoints_loopOf D O' γ x).1 hx, rfl, rfl⟩)⟩

/-- The labels of a piece with boundary lie on one component. -/
theorem mapGlue_of_mem_piece {p : ComponentData (D.FillLabel (others O) (others O'))}
    (hp : p ∈ pieces D C) {u v : (wiring D).MapVertex O O'}
    (hu : label D O O' u ∈ p.boundary) (hv : label D O O' v ∈ p.boundary) :
    ((wiring D).mapGlue C).r u v := by
  obtain ⟨w, hw⟩ := exists_anchor D C hp
  obtain ⟨u', hu', h⟩ := hw _ hu
  obtain ⟨v', hv', h'⟩ := hw _ hv
  exact ((wiring D).mapGlue C).trans (mapGlue_of_label_eq D C hu'.symm)
    (((wiring D).mapGlue C).trans (((wiring D).mapGlue C).symm h)
      (((wiring D).mapGlue C).trans h' (mapGlue_of_label_eq D C hv')))

/-- Every label lies on a piece with boundary. -/
theorem exists_piece_mem (a : D.FillLabel (others O) (others O')) :
    ∃ p ∈ pieces D C, a ∈ p.boundary := by
  suffices h : ∃ p ∈ D.gluingPieces (fun i => toOther (C i)), a ∈ p.boundary by
    obtain ⟨p, hp, ha⟩ := h
    rw [gluingPieces_eq, Multiset.mem_add] at hp
    exact ⟨p, hp.resolve_left fun h => closedHolePieces_empty D C p h ⟨a, ha⟩, ha⟩
  rcases a with a | x
  · obtain ⟨P, hP, haP⟩ := Multiset.countP_pos.1
      ((D.countP_fillComponents (fun i => toOther (C i)) a).symm ▸ Nat.one_pos)
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hP
    exact BarNatan.exists_mem_amalgamate_iff.1
      ⟨Q, hQ, (ComponentData.mem_comap_boundary _).1 haP⟩
  · obtain ⟨p, hp, h, -⟩ := D.exists_piece_of_point (fun i => toOther (C i)) (.inl x)
    exact ⟨p, hp, h⟩

theorem pieces_nonempty : ∀ p ∈ pieces D C, p.boundary.Nonempty := by
  intro p hp
  rcases Multiset.mem_add.1 hp with h | h
  · obtain ⟨i, q, hq, rfl⟩ := (mem_holePieces D).1 h
    exact (openPieces_nonempty (C i) q hq).image _
  · rcases D.mem_joiningPieces.1 h with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨L, rfl⟩ | ⟨L, rfl⟩
    exacts [(Finset.insert_nonempty _ _).image _, Finset.insert_nonempty _ _,
      Finset.insert_nonempty _ _, Finset.insert_nonempty _ _]

/-- A glued component contains all places of the components of its labels. -/
theorem label_mem_iff_of_mapGlue {Q : ComponentData (D.FillLabel (others O) (others O'))}
    (hQ : Q ∈ amalgamate (pieces D C)) {u v : (wiring D).MapVertex O O'}
    (h : ((wiring D).mapGlue C).r u v) :
    label D O O' u ∈ Q.boundary ↔ label D O O' v ∈ Q.boundary := by
  have hQ' : Q ∈ amalgamate (D.gluingPieces fun i => toOther (C i)) := by
    rw [gluingPieces_eq, BarNatan.amalgamate_add_of_empty _ (closedHolePieces_empty D C)]
    exact Multiset.mem_add.2 (.inr hQ)
  have share {p : ComponentData (D.FillLabel (others O) (others O'))} (hp : p ∈ pieces D C)
      {a b : D.FillLabel (others O) (others O')} (ha : a ∈ p.boundary) (hb : b ∈ p.boundary) :
      a ∈ Q.boundary ↔ b ∈ Q.boundary :=
    ⟨BarNatan.mem_boundary_of_share hQ hp ha hb, BarNatan.mem_boundary_of_share hQ hp hb ha⟩
  have join {p : ComponentData (D.FillLabel (others O) (others O'))}
      (hp : p ∈ D.joiningPieces (others O) (others O')) : p ∈ pieces D C :=
    Multiset.mem_add.2 (.inr hp)
  have rim (U : ∀ i, Canon.BarNatan.Smoothing (k i)) (hU : U = others O ∨ U = others O')
      (q q' : Fin l) (hq : q' = D.rimEnd U q) :
      label D O O' ((wiring D).outPort O O' (.inl q)) ∈ Q.boundary ↔
        label D O O' ((wiring D).outPort O O' (.inl q')) ∈ Q.boundary := by
    have h (q : Fin l) (h : .inr q ∈ D.componentPoints Q) :
        .inr (D.rimEnd U q) ∈ D.componentPoints Q :=
      D.rimPartner_mem_componentPoints hQ' hU h
    subst hq
    refine (D.mem_componentPoints (x := .inr q)).symm.trans
      (Iff.trans ⟨h q, fun h' => ?_⟩ (D.mem_componentPoints (x := .inr (D.rimEnd U q))))
    simpa only [D.rimEnd_rimEnd] using h _ h'
  induction h with
  | rel u v h =>
    rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨z, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨i, c, rfl, rfl⟩ |
      ⟨i, c, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ |
      ⟨q, rfl, rfl⟩
    · exact share (Multiset.mem_add.2 (.inl ((mem_holePieces D (F := fun i => openPieces (C i))).2
          ⟨i, _, (mem_openPieces (C i)).2 ⟨p, rfl⟩, rfl⟩)))
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ((C i).mem_cls.2 ((C i).rel.refl p))))
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ((C i).mem_cls.2 h)))
    · obtain ⟨x, rfl⟩ := (pointEquiv k l).surjective z
      rw [wiring_pair, label_endVertex, label_endVertex]
      exact share (join (D.mem_joiningPieces.2 (.inl ⟨x, rfl⟩))) (by simp) (by simp)
    · exact share (join (D.mem_joiningPieces.2 (.inr <| .inl ⟨c, rfl⟩)))
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Iff.rfl
    · exact Iff.rfl
    · rw [label_seamVertex]
      exact share (join (D.mem_joiningPieces.2 (.inr <| .inr <| .inl ⟨loopEquiv D O γ, rfl⟩)))
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          ((mem_loopPoints_loopOf D O γ _).2 ((Quotient.sound
            ((curves D O).symm (curves_place_point D O z))).trans hz))))
    · rw [label_seamVertex]
      exact share (join (D.mem_joiningPieces.2 (.inr <| .inr <| .inr ⟨loopEquiv D O' γ, rfl⟩)))
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          ((mem_loopPoints_loopOf D O' γ _).2 ((Quotient.sound
            ((curves D O').symm (curves_place_point D O' z))).trans hz))))
    · exact rim (others O) (.inl rfl) q _ (pair_eq D O q)
    · exact rim (others O') (.inr rfl) q _ (pair_eq D O' q)
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

theorem degree_joiningPiece {p : ComponentData (D.FillLabel (others O) (others O'))}
    (hp : p ∈ D.joiningPieces (others O) (others O')) : p.degree = 0 ∧ p.dots = 0 := by
  rcases D.mem_joiningPieces.1 hp with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ⟨L, rfl⟩ | ⟨L, rfl⟩ <;>
    exact ⟨rfl, rfl⟩

theorem label_mem_image_iff {u v : (wiring D).MapVertex O O'} :
    label D O O' v ∈ ((wiring D).mapCls C u).image (label D O O') ↔
      ((wiring D).mapGlue C).r u v := by
  refine Finset.mem_image.trans ⟨fun ⟨w, hw, h⟩ => ?_, fun h => ⟨v, ?_, rfl⟩⟩
  · exact ((wiring D).mapGlue C).trans (((wiring D).mem_mapCls C).1 hw) (mapGlue_of_label_eq D C h)
  · exact ((wiring D).mem_mapCls C).2 h

/-- The component on a class of places, with its weight as degree. -/
noncomputable def gluedPiece (K : Finset ((wiring D).MapVertex O O')) :
    ComponentData (D.FillLabel (others O) (others O')) :=
  ⟨K.image (label D O O'), (wiring D).mapWeight C K, 0⟩

theorem mapCls_eq_iff {u v : (wiring D).MapVertex O O'} :
    (wiring D).mapCls C u = (wiring D).mapCls C v ↔ ((wiring D).mapGlue C).r u v := by
  refine ⟨fun h => ((wiring D).mem_mapCls C).1 (h ▸ ((wiring D).mem_mapCls C).2
    (((wiring D).mapGlue C).refl _)), fun h => Finset.ext fun w => ?_⟩
  rw [mem_mapCls, mem_mapCls]
  exact ⟨((wiring D).mapGlue C).trans (((wiring D).mapGlue C).symm h),
    ((wiring D).mapGlue C).trans h⟩

/-- The glued components with boundary are the classes of places, with their weights. -/
theorem amalgamate_pieces : amalgamate (pieces D C) =
    (Finset.univ.image ((wiring D).mapCls C)).val.map (gluedPiece D C) := by
  classical
  refine BarNatan.eq_of_forall_mem (fun a => BarNatan.countP_amalgamate (exists_piece_mem D C a))
    (fun a => ?_) (fun p hp => BarNatan.nonempty_of_mem_amalgamate (pieces_nonempty D C) hp) ?_ ?_
  · obtain ⟨u, rfl⟩ : ∃ u, label D O O' u = a := ⟨_, label_vertex D O O' a⟩
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
    refine ⟨(wiring D).mapCls C u, Finset.ext fun K =>
      Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_singleton.symm)⟩
    constructor
    · rintro ⟨hK, h⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hK
      exact (mapCls_eq_iff D C).2 ((label_mem_image_iff D C).1 h)
    · rintro rfl
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
        (label_mem_image_iff D C).2 (((wiring D).mapGlue C).refl _)⟩
  · intro p hp
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨_, (label_mem_image_iff D C).2 (((wiring D).mapGlue C).refl u)⟩
  intro Q hQ
  obtain ⟨a, ha⟩ := BarNatan.nonempty_of_mem_amalgamate (pieces_nonempty D C) hQ
  obtain ⟨u, rfl⟩ : ∃ u, label D O O' u = a := ⟨_, label_vertex D O O' a⟩
  have hmem (v : (wiring D).MapVertex O O') :
      label D O O' v ∈ Q.boundary ↔ ((wiring D).mapGlue C).r u v := by
    refine ⟨fun hv => ?_, fun h => (label_mem_iff_of_mapGlue D C hQ h).1 ha⟩
    refine (mapCls_eq_iff D C).1 (Finset.ext fun w => ?_)
    have := BarNatan.label_eq_of_mem_amalgamate
      (fun b => decide (w ∈ (wiring D).mapCls C (vertex D O O' b))) (fun p hp b hb b' hb' => ?_)
      hQ ha hv
    · rw [decide_eq_decide] at this
      rwa [(mapCls_eq_iff D C).2 (mapGlue_vertex_label D C u),
        (mapCls_eq_iff D C).2 (mapGlue_vertex_label D C v)]
    · refine congrArg (fun K => decide (w ∈ K)) ((mapCls_eq_iff D C).2
        (mapGlue_of_mem_piece D C hp ?_ ?_))
      · rwa [label_vertex]
      · rwa [label_vertex]
  refine Multiset.mem_map.2 ⟨(wiring D).mapCls C u,
    Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩, ?_⟩
  have hQeq := BarNatan.eq_sum_filter_meets (pieces_nonempty D C) hQ
  refine ComponentData.ext (Finset.ext fun b => ?_) ?_ ?_
  · obtain ⟨v, rfl⟩ : ∃ v, label D O O' v = b := ⟨_, label_vertex D O O' b⟩
    exact (label_mem_image_iff D C).trans (hmem v).symm
  · have hmeets (i) (x : Port (O i) (O' i)) : ComponentData.Meets
        ((piece (O i) (O' i) ((C i).cls x) ((C i).genus x)).map
          (D.holeLabel (others O) (others O') i)) Q ↔
        (wiring D).holePort O O' i x ∈ (wiring D).mapCls C u := by
      have hrel {y : Port (O i) (O' i)} (h : (C i).rel.r x y) : ((wiring D).mapGlue C).r
          ((wiring D).holePort O O' i x) ((wiring D).holePort O O' i y) :=
        .rel _ _ (.inl ⟨i, x, y, rfl, rfl, h⟩)
      rw [ComponentData.meets_iff, mem_mapCls]
      constructor
      · rintro ⟨b, hb, hbQ⟩
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
        exact ((wiring D).mapGlue C).trans ((hmem ((wiring D).holePort O O' i y)).1 hbQ)
          (((wiring D).mapGlue C).symm (hrel ((C i).mem_cls.1 hy)))
      · intro h
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          ((C i).mem_cls.2 ((C i).rel.refl x))), (hmem ((wiring D).holePort O O' i x)).2 h⟩
    conv_rhs => rw [hQeq]
    rw [BarNatan.Cobordism.degree_sum, pieces, Multiset.filter_add, Multiset.map_add,
      Multiset.sum_add, Multiset.sum_eq_zero (s := Multiset.map _ (Multiset.filter _
        (D.joiningPieces (others O) (others O')))), add_zero, ArcCode.holePieces,
      Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
    · change (wiring D).mapWeight C _ = _
      rw [mapWeight]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [openPieces, Multiset.map_map, Multiset.filter_map, Multiset.map_map,
        ← Finset.filter_val, Finset.filter_image]
      refine Finset.sum_congr (congrArg (Finset.image (C i).cls) (Finset.filter_congr
        fun x _ => ?_)) fun _ _ => rfl
      rw [Function.comp_apply, Function.comp_apply, BarNatan.Cobordism.sup_genus_cls]
      exact (hmeets i x).symm
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hn
      exact (degree_joiningPiece D (Multiset.mem_of_mem_filter hq)).1
  · conv_rhs => rw [hQeq]
    rw [BarNatan.Cobordism.dots_sum]
    refine (Multiset.sum_eq_zero fun n hn => ?_).symm
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hn
    rcases Multiset.mem_add.1 (Multiset.mem_of_mem_filter hq) with h | h
    · obtain ⟨i, r, hr, rfl⟩ := (mem_holePieces D).1 h
      obtain ⟨x, rfl⟩ := (mem_openPieces (C i)).1 hr
      rfl
    · exact (degree_joiningPiece D h).2

/-- The components of the surface on the ports of one component in the other form. -/
theorem comap_gluedPiece (x : Port ((wiring D).smoothing O) ((wiring D).smoothing O')) :
    (gluedPiece D C ((wiring D).mapCls C ((wiring D).outPort O O' x))).comap Sum.inl =
      (piece _ _ (((wiring D).map C).cls x) (((wiring D).map C).genus x)).map
        (atomMap (S := D.fillSmoothing (others O)) (T := D.fillSmoothing (others O'))
          (circleEquiv D O) (circleEquiv D O') id) := by
  obtain ⟨t, ht⟩ := (isDrawable D).exists_isCheckerboard fun i =>
    Fintype.card_fin (k i) ▸ BarNatan.even_card_of_involutive _ (O i).pair_pair (O i).pair_ne
  refine ComponentData.ext (Finset.ext fun a => ?_) ?_ rfl
  · obtain ⟨y, rfl⟩ := (outAtom D O O').surjective a
    rw [ComponentData.mem_comap_boundary]
    refine (label_mem_image_iff D C (v := (wiring D).outPort O O' y)).trans ?_
    constructor
    · intro h
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
        (((wiring D).map C).mem_cls.2 h))
    · intro h
      obtain ⟨b, hb, h⟩ := Finset.mem_image.1 h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
      obtain rfl := (outAtom D O O').injective h
      exact ((wiring D).map C).mem_cls.1 hz
  · exact ((wiring D).weight_map t ht ((isDrawable D).smoothing_pair O)
      ((isDrawable D).smoothing_pair O') C x).symm

/-- The components with boundary are the same in both forms. -/
theorem map_comap_amalgamate_pieces :
    (amalgamate (pieces D C)).map (ComponentData.comap Sum.inl) =
      (openPieces ((wiring D).map C)).map
        (ComponentData.map (atomMap (S := D.fillSmoothing (others O))
          (T := D.fillSmoothing (others O')) (circleEquiv D O) (circleEquiv D O') id)) := by
  refine (BarNatan.eq_of_forall_mem (fun a => ?_) (fun a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨x, rfl⟩ := (outAtom D O O').surjective a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_)
      (countP_openPieces ((wiring D).map C) (portAtom _ _ x))
    refine ⟨fun h => ?_, fun h => Finset.mem_image_of_mem _ h⟩
    obtain ⟨b, hb, h⟩ := Finset.mem_image.1 h
    obtain ⟨y, rfl⟩ := (portAtom _ _).surjective b
    rwa [← (outAtom D O O').injective h]
  · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    simp only [ComponentData.mem_comap_boundary]
    exact BarNatan.countP_amalgamate (exists_piece_mem D C _)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (openPieces_nonempty _ q hq).image _
  · intro p hp
    rw [amalgamate_pieces] at hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨x, hx⟩ := (wiring D).exists_mapGlue_outPort C u
    exact ⟨outAtom D O O' x, (ComponentData.mem_comap_boundary _).2
      ((label_mem_image_iff D C (v := (wiring D).outPort O O' x)).2 hx)⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨x, rfl⟩ := (mem_openPieces _).1 hq
    rw [← comap_gluedPiece, amalgamate_pieces]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

/-- The components without boundary are the same in both forms. -/
theorem map_comap_closedHolePieces :
    (closedHolePieces D C).map (ComponentData.comap Sum.inl) =
      (closedPieces ((wiring D).map C)).map
        (ComponentData.map (atomMap (S := D.fillSmoothing (others O))
          (T := D.fillSmoothing (others O')) (circleEquiv D O) (circleEquiv D O') id)) := by
  have h1 (g : ℕ) : (piece ((wiring D).smoothing O) ((wiring D).smoothing O') ∅ g).map
      (atomMap (S := D.fillSmoothing (others O)) (T := D.fillSmoothing (others O'))
        (circleEquiv D O) (circleEquiv D O') id) = ⟨∅, 2 - 2 * (g : ℤ), 0⟩ :=
    ComponentData.ext (by simp [piece])
      (by simp [piece, BarNatan.partWeight, BarNatan.circleCount, BarNatan.pointCount]) rfl
  have h2 (i : Fin d) (g : ℕ) : ((piece (O i) (O' i) ∅ g).map
      (D.holeLabel (others O) (others O') i)).comap
        (Sum.inl : Atom (D.fillSmoothing (others O)) (D.fillSmoothing (others O')) → _) =
      ⟨∅, 2 - 2 * (g : ℤ), 0⟩ :=
    ComponentData.ext (by ext; simp [piece])
      (by simp [piece, BarNatan.partWeight, BarNatan.circleCount, BarNatan.pointCount]) rfl
  have h3 : ((wiring D).map C).closed = ∑ i, (C i).closed := rfl
  rw [closedPieces, Multiset.map_map, closedHolePieces, ArcCode.holePieces, Multiset.map_bind, h3]
  simp only [comp_def, closedPieces, Multiset.map_map, h1, h2]
  exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm

/-- **Cobordisms in the holes of a planar diagram**: the cobordism `Canon.ArcCode.fillCobordism`
has the components of `BarNatan.ArcDiagram.map`, the circles of the smoothings of the big disc being
renamed along the bijections `circleEquiv`. -/
theorem fillCobordism_components :
    (D.fillCobordism fun i => toOther (C i)).components =
      (toOther ((wiring D).map C)).components.map
        (ComponentData.map (atomMap (S := D.fillSmoothing (others O))
          (T := D.fillSmoothing (others O')) (circleEquiv D O) (circleEquiv D O') id)) := by
  refine (congrArg (fun P => (amalgamate P).map (ComponentData.comap Sum.inl))
    (gluingPieces_eq D C)).trans ?_
  rw [BarNatan.amalgamate_add_of_empty _ (closedHolePieces_empty D C), Multiset.map_add,
    map_comap_amalgamate_pieces, map_comap_closedHolePieces, toOther_components, Multiset.map_add,
    add_comm]

end Published.Links.HoleCobordisms
