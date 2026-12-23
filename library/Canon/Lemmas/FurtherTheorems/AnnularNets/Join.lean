import Canon.Lemmas.FurtherNotions.StringNetUnion

/-!
# Graphs joined at loose ends

Two coloured graphs that meet only in ends of edges, where an edge of the first arrives and one of
the second with the same colour starts, are one graph in which these edges are joined.

## Main definitions and results

* `FurtherTheorems.AnnularNets.IsJoint`: graphs that meet in loose ends.
* `FurtherTheorems.AnnularNets.IsJoint.graph`: the joined graph.
* `FurtherTheorems.AnnularNets.IsJoint.agreeOutside`: off one of the graphs it is the other one.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherNotions.StringNetUnion
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The vertex at which an edge starts, for `true`, or ends, for `false`. -/
def endVertex (G : GraphData C S) (x : Fin G.numEdges) (b : Bool) : Fin G.numVertices :=
  cond b (G.source x) (G.target x)

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- The graphs `G true` and `G false` meet in loose ends: for every `i` the edge `e true i` of the
first ends in a vertex of its own at a point where the edge `e false i` of the second, which has the
same colour, starts from a vertex of its own. -/
structure IsJoint (G : Bool → ColouredGraph C σ U) {I : Type} (e : ∀ b, I → Fin (G b).numEdges) :
    Prop where
  injective : ∀ b, Injective (e b)
  colour : ∀ i, (G true).colour (e true i) = (G false).colour (e false i)
  halfEdges : ∀ b i, (G b).halfEdges (endVertex (G b).toGraphData (e b i) !b) = [(e b i, !b)]
  vertex : ∀ i, (G true).vertex (endVertex (G true).toGraphData (e true i) false) =
    (G false).vertex (endVertex (G false).toGraphData (e false i) true)
  support : ∀ x ∈ (G true).support, x ∈ (G false).support →
    ∃ i, x = (G true).vertex (endVertex (G true).toGraphData (e true i) false)

variable {G : Bool → ColouredGraph C σ U} {I : Type} {e : ∀ b, I → Fin (G b).numEdges}

variable (G e) in
/-- The vertices that are no loose ends. -/
abbrev JoinVertex : Type :=
  Σ b, {v : Fin (G b).numVertices // ∀ i, endVertex (G b).toGraphData (e b i) (!b) ≠ v}

variable (G e) in
/-- The edges that are not joined, and the joined ones. -/
abbrev JoinEdge : Type :=
  (Σ b, {x : Fin (G b).numEdges // ∀ i, e b i ≠ x}) ⊕ I

open scoped Classical in
variable (e) in
/-- The place of an edge after joining. -/
noncomputable def place (b : Bool) (x : Fin (G b).numEdges) : JoinEdge G e :=
  if h : ∃ i, e b i = x then .inr h.choose else .inl ⟨b, x, fun i hi => h ⟨i, hi⟩⟩

theorem place_of_forall {b : Bool} {x : Fin (G b).numEdges} (h : ∀ i, e b i ≠ x) :
    place e b x = .inl ⟨b, x, h⟩ :=
  dif_neg fun ⟨i, hi⟩ => h i hi

theorem IsJoint.place_eq (H : IsJoint G e) (b : Bool) (i : I) : place e b (e b i) = .inr i := by
  have h : ∃ j, e b j = e b i := ⟨i, rfl⟩
  rw [place, dif_pos h, H.injective b h.choose_spec]

open scoped Classical in
variable (e) in
/-- The time at which the joined edge is where the old one is at a given time. -/
noncomputable def placeTime (b : Bool) (x : Fin (G b).numEdges) (t : ℝ) : ℝ :=
  if ∃ i, e b i = x then cond b (t / 2) ((1 + t) / 2) else t

theorem placeTime_of_forall {b : Bool} {x : Fin (G b).numEdges} (h : ∀ i, e b i ≠ x) (t : ℝ) :
    placeTime e b x t = t :=
  if_neg fun ⟨i, hi⟩ => h i hi

theorem placeTime_eq (b : Bool) (i : I) (t : ℝ) :
    placeTime e b (e b i) t = cond b (t / 2) ((1 + t) / 2) :=
  if_pos ⟨i, rfl⟩

/-- A path followed by another one. -/
noncomputable def joinPath (γ γ' : ℝ → S) (t : ℝ) : S :=
  if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)

/-- Only the joined edges end in loose ends. -/
theorem IsJoint.eq_of_endVertex (H : IsJoint G e) {b β : Bool} {x : Fin (G b).numEdges} {i : I}
    (h : endVertex (G b).toGraphData (e b i) (!b) = endVertex (G b).toGraphData x β) :
    x = e b i ∧ β = !b := by
  have hm : (x, β) ∈ (G b).halfEdges (endVertex (G b).toGraphData x β) :=
    ((G b).mem_halfEdges _ _).2 (by cases β <;> rfl)
  rw [← h, H.halfEdges] at hm
  simpa using hm

/-- The other edges end in other vertices. -/
theorem IsJoint.endVertex_ne (H : IsJoint G e) {b : Bool} {x : Fin (G b).numEdges}
    (h : ∀ i, e b i ≠ x) (β : Bool) (i : I) :
    endVertex (G b).toGraphData (e b i) (!b) ≠ endVertex (G b).toGraphData x β := fun he =>
  h i (H.eq_of_endVertex he).1.symm

/-- A joined edge has another vertex at its other end. -/
theorem IsJoint.endVertex_ne' (H : IsJoint G e) (b : Bool) (i j : I) :
    endVertex (G b).toGraphData (e b j) (!b) ≠ endVertex (G b).toGraphData (e b i) b := fun he => by
  simpa using (H.eq_of_endVertex he).2

theorem IsJoint.colour_place (H : IsJoint G e) (b : Bool) (x : Fin (G b).numEdges) :
    Sum.elim (fun x : Σ b, {x : Fin (G b).numEdges // ∀ i, e b i ≠ x} => (G x.1).colour x.2)
      (fun i => (G true).colour (e true i)) (place e b x) = (G b).colour x := by
  by_cases h : ∃ i, e b i = x
  · obtain ⟨i, rfl⟩ := h
    rw [H.place_eq]
    cases b
    exacts [H.colour i, rfl]
  · rw [place_of_forall fun i hi => h ⟨i, hi⟩]
    rfl

/-- Two graphs joined at loose ends, as a drawing. -/
noncomputable def IsJoint.drawing (H : IsJoint G e) :
    Drawing C S (JoinVertex G e) (JoinEdge G e) where
  vertex v := (G v.1).vertex v.2
  edge := Sum.elim (fun x => (G x.1).edge x.2)
    fun i => joinPath ((G true).edge (e true i)) ((G false).edge (e false i))
  source := Sum.elim (fun x => ⟨x.1, (G x.1).source x.2, H.endVertex_ne x.2.2 true⟩)
    fun i => ⟨true, (G true).source (e true i), H.endVertex_ne' true i⟩
  target := Sum.elim (fun x => ⟨x.1, (G x.1).target x.2, H.endVertex_ne x.2.2 false⟩)
    fun i => ⟨false, (G false).target (e false i), H.endVertex_ne' false i⟩
  colour := Sum.elim (fun x => (G x.1).colour x.2) fun i => (G true).colour (e true i)
  halfEdges v := ((G v.1).halfEdges v.2).map fun a => (place e v.1 a.1, a.2)
  vertexColour v := (G v.1).vertexColour v.2 ≫ eqToHom (congrArg lineObj (by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => Prod.ext (H.colour_place v.1 a.1).symm rfl))

/-- The joined edge runs like the old ones. -/
theorem IsJoint.edge_place (H : IsJoint G e) (b : Bool) (x : Fin (G b).numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    H.drawing.edge (place e b x) (placeTime e b x t) = (G b).edge x t := by
  by_cases h : ∃ i, e b i = x
  · obtain ⟨i, rfl⟩ := h
    rw [H.place_eq, placeTime_eq]
    cases b
    · change joinPath _ _ ((1 + t) / 2) = _
      rw [joinPath]
      split_ifs with h
      · obtain rfl : t = 0 := le_antisymm (by linarith) ht.1
        rw [(G false).edge_zero, ← show _ = (G false).vertex ((G false).source _) from H.vertex i]
        refine Eq.trans ?_ ((G true).edge_one (e true i))
        norm_num
      · congr 1
        ring
    · change joinPath _ _ (t / 2) = _
      rw [joinPath, if_pos (by linarith [ht.2])]
      congr 1
      ring
  · have h' := fun i hi => h ⟨i, hi⟩
    rw [place_of_forall h', placeTime_of_forall h']
    rfl

/-- Every point of a joined edge is a point of an old one. -/
theorem IsJoint.exists_place (H : IsJoint G e) (y : JoinEdge G e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ b x, place e b x = y ∧ ∃ s ∈ Icc (0 : ℝ) 1, placeTime e b x s = t := by
  obtain ⟨b, x, hx⟩ | i := y
  · exact ⟨b, x, place_of_forall hx, t, ht, placeTime_of_forall hx t⟩
  rcases le_total t (1 / 2) with h | h
  · exact ⟨true, _, H.place_eq true i, 2 * t, ⟨by linarith [ht.1], by linarith⟩, by
      rw [placeTime_eq, cond_true]
      ring⟩
  · exact ⟨false, _, H.place_eq false i, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, by
      rw [placeTime_eq, cond_false]
      ring⟩

/-- The ends of the joined edges. -/
theorem IsJoint.end_place (H : IsJoint G e) {b β : Bool} {x : Fin (G b).numEdges}
    (h : ∀ i, endVertex (G b).toGraphData (e b i) (!b) ≠ endVertex (G b).toGraphData x β) :
    cond β (H.drawing.source (place e b x)) (H.drawing.target (place e b x)) =
      ⟨b, endVertex (G b).toGraphData x β, h⟩ := by
  by_cases hx : ∃ i, e b i = x
  · obtain ⟨i, rfl⟩ := hx
    have : β = b := by
      by_contra hne
      exact h i (by rw [Bool.eq_not.2 hne])
    subst this
    rw [H.place_eq]
    cases β <;> rfl
  · rw [place_of_forall fun i hi => hx ⟨i, hi⟩]
    cases β <;> rfl

/-- Every end of a joined edge is one of an old edge. -/
theorem IsJoint.exists_end (H : IsJoint G e) (y : JoinEdge G e) (β : Bool) :
    ∃ (b : Bool) (x : Fin (G b).numEdges)
      (_ : ∀ i, endVertex (G b).toGraphData (e b i) (!b) ≠ endVertex (G b).toGraphData x β),
      place e b x = y := by
  obtain ⟨b, x, hx⟩ | i := y
  · exact ⟨b, x, H.endVertex_ne hx β, place_of_forall hx⟩
  · exact ⟨β, e β i, H.endVertex_ne' β i, H.place_eq β i⟩

/-- The loose ends of both graphs lie at the same points. -/
theorem IsJoint.vertex_eq (H : IsJoint G e) (b : Bool) (i : I) :
    (G b).vertex (endVertex (G b).toGraphData (e b i) (!b)) =
      (G true).vertex (endVertex (G true).toGraphData (e true i) false) := by
  cases b
  exacts [(H.vertex i).symm, rfl]

/-- A common point of the two graphs is a loose end of each. -/
theorem IsJoint.exists_end_of_mem (H : IsJoint G e) {b b' : Bool} (hb : b' ≠ b) {x : S}
    (h : x ∈ (G b).support) (h' : x ∈ (G b').support) (c : Bool) :
    ∃ i, x = (G c).vertex (endVertex (G c).toGraphData (e c i) (!c)) := by
  have key : ∃ i, x = (G true).vertex (endVertex (G true).toGraphData (e true i) false) := by
    cases b <;> cases b'
    exacts [absurd rfl hb, H.support x h' h, H.support x h h', absurd rfl hb]
  obtain ⟨i, rfl⟩ := key
  exact ⟨i, (H.vertex_eq c i).symm⟩

/-- Where a joined edge is inside but the old one at an end, this is the loose end. -/
theorem exists_of_placeTime {b : Bool} {x : Fin (G b).numEdges} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s ∉ Ioo (0 : ℝ) 1) (ht : placeTime e b x s ∈ Ioo (0 : ℝ) 1) :
    ∃ i, x = e b i ∧ placeTime e b x s = 1 / 2 ∧
      (G b).edge x s = (G b).vertex (endVertex (G b).toGraphData x (!b)) := by
  have h01 : s = 0 ∨ s = 1 := by
    by_contra hne
    rw [not_or] at hne
    exact hs' ⟨hs.1.lt_of_ne' hne.1, hs.2.lt_of_ne hne.2⟩
  by_cases hx : ∃ i, e b i = x
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨i, rfl, ?_⟩
    rw [placeTime_eq] at ht ⊢
    cases b <;> rcases h01 with rfl | rfl
    · exact ⟨by norm_num, (G false).edge_zero _⟩
    · norm_num at ht
    · norm_num at ht
    · exact ⟨by norm_num, (G true).edge_one _⟩
  · rw [placeTime_of_forall fun i hi => hx ⟨i, hi⟩] at ht
    exact absurd ht hs'

/-- The joined edges meet one another and themselves at their ends only. -/
theorem IsJoint.edge_inj (H : IsJoint G e) {y y' : JoinEdge G e} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : H.drawing.edge y t = H.drawing.edge y' t') : y = y' ∧ t = t' := by
  obtain ⟨b, x, rfl, s, hs, rfl⟩ := H.exists_place y (Ioo_subset_Icc_self ht)
  obtain ⟨b', x', rfl, s', hs', rfl⟩ := H.exists_place y' (Ioo_subset_Icc_self ht')
  rw [H.edge_place b x hs, H.edge_place b' x' hs'] at h
  have key : ∀ {b b' : Bool} {x : Fin (G b).numEdges} {x' : Fin (G b').numEdges} {s s' : ℝ},
      s ∈ Ioo (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 → (G b).edge x s = (G b').edge x' s' →
        place e b x = place e b' x' ∧ placeTime e b x s = placeTime e b' x' s' := by
    intro b b' x x' s s' hs hs' h
    by_cases hb : b' = b
    · subst hb
      obtain ⟨rfl, rfl⟩ := eq_of_edge_eq (G b') hs hs' h
      exact ⟨rfl, rfl⟩
    · obtain ⟨i, hi⟩ := H.exists_end_of_mem hb
        (edge_mem_support (G b).toGraphData x (Ioo_subset_Icc_self hs))
        (h ▸ edge_mem_support (G b').toGraphData x' hs') b
      exact absurd ⟨_, hi.symm⟩ ((G b).edge_mem x s hs).2
  by_cases h1 : s ∈ Ioo (0 : ℝ) 1
  · exact key h1 hs' h
  by_cases h2 : s' ∈ Ioo (0 : ℝ) 1
  · obtain ⟨e₁, e₂⟩ := key h2 hs h.symm
    exact ⟨e₁.symm, e₂.symm⟩
  obtain ⟨i, rfl, e₁, e₂⟩ := exists_of_placeTime hs h1 ht
  obtain ⟨j, rfl, e₁', e₂'⟩ := exists_of_placeTime hs' h2 ht'
  rw [e₂, e₂', H.vertex_eq, H.vertex_eq] at h
  obtain rfl := H.injective true (H.eq_of_endVertex (b := true) ((G true).vertex_injective h)).1
  exact ⟨by rw [H.place_eq, H.place_eq], e₁.trans e₁'.symm⟩

/-- A path followed by another one is piecewise linear. -/
theorem isPLPath_joinPath {γ γ' : ℝ → S} (h : IsPLPath γ) (h' : IsPLPath γ') (he : γ 1 = γ' 0) :
    IsPLPath (joinPath γ γ') := by
  have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [IsPLPath, e]
  refine isPLMap_union isClosed_Icc isClosed_Icc ?_ ?_
  · refine isPLMap_congr (isPLMap_comp_affine h (AffineMap.lineMap (0 : ℝ) 2) fun t ht => ?_)
      fun t ht => ?_
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      constructor <;> linarith [ht.1, ht.2]
    · rw [joinPath, if_pos ht.2]
      simp [AffineMap.lineMap_apply, mul_comm]
  · refine isPLMap_congr (isPLMap_comp_affine h' (AffineMap.lineMap (-1 : ℝ) 1) fun t ht => ?_)
      fun t ht => ?_
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      constructor <;> linarith [ht.1, ht.2]
    · rw [joinPath]
      split_ifs with h1
      · obtain rfl : t = 1 / 2 := le_antisymm h1 ht.1
        simp only [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul,
          vadd_eq_add]
        norm_num [he]
      · simp only [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul,
          vadd_eq_add]
        congr 1
        ring

/-- Different edges have different places. -/
theorem IsJoint.place_injective (H : IsJoint G e) (b : Bool) : Injective (place e b) := by
  intro x x' h
  by_cases hx : ∃ i, e b i = x <;> by_cases hx' : ∃ i, e b i = x'
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hx'
    rw [H.place_eq, H.place_eq] at h
    rw [Sum.inr_injective h]
  · obtain ⟨i, rfl⟩ := hx
    rw [H.place_eq, place_of_forall fun i hi => hx' ⟨i, hi⟩] at h
    exact absurd h Sum.inr_ne_inl
  · obtain ⟨i, rfl⟩ := hx'
    rw [H.place_eq, place_of_forall fun i hi => hx ⟨i, hi⟩] at h
    exact absurd h Sum.inl_ne_inr
  · rw [place_of_forall fun i hi => hx ⟨i, hi⟩, place_of_forall fun i hi => hx' ⟨i, hi⟩] at h
    simpa using h

/-- The laws of a coloured graph for graphs joined at loose ends. -/
theorem IsJoint.isGraph (H : IsJoint G e) : H.drawing.IsGraph U where
  vertex_injective := by
    rintro ⟨b, v, hv⟩ ⟨b', v', hv'⟩ h
    replace h : (G b).vertex v = (G b').vertex v' := h
    by_cases hb : b' = b
    · subst hb
      obtain rfl := (G b').vertex_injective h
      rfl
    · obtain ⟨i, hi⟩ := H.exists_end_of_mem hb (.inl ⟨v, rfl⟩) (h ▸ .inl ⟨v', rfl⟩) b
      exact absurd ((G b).vertex_injective hi).symm (hv i)
  vertex_mem v := (G v.1).vertex_mem v.2
  isPLPath := by
    rintro (⟨b, x, hx⟩ | i)
    · exact (G b).isPLPath x
    · exact isPLPath_joinPath ((G true).isPLPath _) ((G false).isPLPath _)
        (((G true).edge_one _).trans ((H.vertex i).trans ((G false).edge_zero _).symm))
  edge_zero := by
    rintro (⟨b, x, hx⟩ | i)
    · exact (G b).edge_zero x
    · change joinPath _ _ 0 = _
      rw [joinPath, if_pos (by norm_num), mul_zero]
      exact (G true).edge_zero _
  edge_one := by
    rintro (⟨b, x, hx⟩ | i)
    · exact (G b).edge_one x
    · change joinPath _ _ 1 = _
      rw [joinPath, if_neg (by norm_num), mul_one, show (2 : ℝ) - 1 = 1 by norm_num]
      exact (G false).edge_one _
  edge_injOn y t ht t' ht' h := (H.edge_inj ht ht' h).2
  edge_mem y t ht := by
    obtain ⟨b, x, rfl, s, hs, rfl⟩ := H.exists_place y (Ioo_subset_Icc_self ht)
    rw [H.edge_place b x hs]
    constructor
    · by_cases h : s ∈ Ioo (0 : ℝ) 1
      · exact ((G b).edge_mem x s h).1
      · obtain ⟨i, rfl, -, h⟩ := exists_of_placeTime hs h ht
        exact h ▸ (G b).vertex_mem _
    · rintro ⟨b', v, hv⟩ h
      replace h : (G b').vertex v = (G b).edge x s := h
      by_cases hb : b' = b
      · subst hb
        by_cases h' : s ∈ Ioo (0 : ℝ) 1
        · exact ((G b').edge_mem x s h').2 ⟨v, h⟩
        · obtain ⟨i, rfl, -, h'⟩ := exists_of_placeTime hs h' ht
          exact hv i ((G b').vertex_injective (h.trans h')).symm
      · obtain ⟨i, hi⟩ := H.exists_end_of_mem hb (edge_mem_support (G b).toGraphData x hs)
          (h ▸ .inl ⟨v, rfl⟩) b'
        exact hv i ((G b').vertex_injective (h.trans hi)).symm
  edge_disjoint y y' hne t ht t' ht' h := hne (H.edge_inj ht ht' h).1
  nodup_halfEdges v := ((G v.1).nodup_halfEdges v.2).map fun a a' h =>
    Prod.ext (H.place_injective v.1 (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  mem_halfEdges := by
    rintro ⟨b, v, hv⟩ ⟨y, β⟩
    have hβ : (cond β (H.drawing.source y = ⟨b, v, hv⟩) (H.drawing.target y = ⟨b, v, hv⟩) : Prop) ↔
        cond β (H.drawing.source y) (H.drawing.target y) = ⟨b, v, hv⟩ := by
      cases β <;> rfl
    have hx : ∀ x : Fin (G b).numEdges, (x, β) ∈ (G b).halfEdges v ↔
        endVertex (G b).toGraphData x β = v := fun x => ((G b).mem_halfEdges v _).trans (by
      cases β <;> rfl)
    rw [hβ]
    constructor
    · intro h
      obtain ⟨⟨x, β'⟩, hm, he⟩ : ∃ a ∈ (G b).halfEdges v, (place e b a.1, a.2) = (y, β) :=
        List.mem_map.1 h
      obtain rfl : β' = β := congrArg Prod.snd he
      obtain rfl : place e b x = y := congrArg Prod.fst he
      obtain rfl : endVertex (G b).toGraphData x β' = v := (hx x).1 hm
      exact H.end_place hv
    · obtain ⟨b', x, h, rfl⟩ := H.exists_end y β
      rw [H.end_place h]
      intro he
      obtain ⟨rfl, he⟩ := Sigma.mk.inj he
      obtain rfl := congrArg Subtype.val (eq_of_heq he)
      exact List.mem_map.2 ⟨(x, β), (hx x).2 rfl, rfl⟩

section Star

variable [Fintype I]

/-- The half-edges at the vertices that are no loose ends run like the old ones, perhaps slower. -/
theorem IsJoint.exists_germ (H : IsJoint G e) {b β : Bool} {x : Fin (G b).numEdges}
    (h : ∀ i, endVertex (G b).toGraphData (e b i) (!b) ≠ endVertex (G b).toGraphData x β) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      H.drawing.toData.germ (Fintype.equivFin (JoinEdge G e) (place e b x), β) (c * t) =
        (G b).germ (x, β) t := by
  have hg : ∀ t, H.drawing.toData.germ (Fintype.equivFin (JoinEdge G e) (place e b x), β) t =
      H.drawing.edge (place e b x) (cond β t (1 - t)) := fun t => by
    simp [GraphData.germ]
  have hβ : ∀ t ∈ Icc (0 : ℝ) 1, cond β t (1 - t) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases β
    · exact ⟨by simpa using ht.2, by simpa using ht.1⟩
    · exact ht
  by_cases hx : ∃ i, e b i = x
  · obtain ⟨i, rfl⟩ := hx
    obtain rfl : β = b := by
      by_contra hne
      exact h i (by rw [Bool.eq_not.2 hne])
    refine ⟨1 / 2, by norm_num, fun t ht => ?_⟩
    rw [hg, GraphData.germ, ← H.edge_place β _ (hβ t ht), placeTime_eq]
    congr 1
    cases β <;> simp <;> ring
  · have hx' : ∀ i, e b i ≠ x := fun i hi => hx ⟨i, hi⟩
    refine ⟨1, by norm_num, fun t ht => ?_⟩
    rw [hg, GraphData.germ, ← H.edge_place b x (hβ t ht), placeTime_of_forall hx', one_mul]

variable [T2Space S]

/-- The discs round the vertices. -/
theorem IsJoint.exists_star (H : IsJoint G e) (w : JoinVertex G e) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ U h ∧
      H.drawing.toData.IsStar h unitSquare (Fintype.equivFin _ w) ⟨1 / 2, 1 / 2⟩
        ((List.range (H.drawing.halfEdges w).length).map fun i =>
          ⟨(i + 1 : ℝ) / ((H.drawing.halfEdges w).length + 1), 0⟩) := by
  obtain ⟨b, v, hv⟩ := w
  obtain ⟨h, hd, hs⟩ := (G b).star v
  have hvK : (G b).vertex v ∉ (G !b).support := fun hm => by
    obtain ⟨i, hi⟩ := H.exists_end_of_mem (Bool.not_ne_self b) (.inl ⟨v, rfl⟩) hm b
    exact hv i ((G b).vertex_injective hi).symm
  obtain ⟨r, hr, hd', hO⟩ := exists_isEmbeddedDisc_homothety hd (O := (G !b).supportᶜ)
    ((isClosed_support (G !b)).isOpen_compl.mem_nhds (hs.2.2.2.1 ▸ hvK))
  have hs' := IsStar.shrink hd.injOn hs
    (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr
  refine ⟨_, hd', ?_⟩
  set g : ℂ → S := fun w => h (squareCentre + r • (w - squareCentre)) with hg
  obtain ⟨hm, hq, hlen, hvm, hlegs, huniq, hedge⟩ := hs'
  have hO' : ∀ {b'}, b' ≠ b → ∀ p ∈ (G b').support, p ∉ g '' unitSquare := by
    rintro b' hb p hp ⟨z, hz, rfl⟩
    obtain rfl := Bool.eq_not.2 hb
    exact (hO z hz).2 hp
  rw [show (H.drawing.halfEdges ⟨b, v, hv⟩).length = ((G b).halfEdges v).length from
    List.length_map _]
  refine ⟨hm, hq, ?_, ?_, fun i a' z ha' hz => ?_, fun w' hw' => ?_, fun j t ht hj => ?_⟩
  · rw [hlen]
    change _ = ((H.drawing.halfEdges _).map _).length
    rw [List.length_map, Equiv.symm_apply_apply]
    exact (List.length_map _).symm
  · rw [← hvm]
    change H.drawing.vertex _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change ((H.drawing.halfEdges _).map _)[i]? = some a' at ha'
    rw [Equiv.symm_apply_apply, List.getElem?_map, Option.map_eq_some_iff] at ha'
    obtain ⟨a₁, h₁, rfl⟩ := ha'
    change (((G b).halfEdges v).map _)[i]? = some a₁ at h₁
    rw [List.getElem?_map, Option.map_eq_some_iff] at h₁
    obtain ⟨⟨x, β⟩, ha, rfl⟩ := h₁
    have hx : endVertex (G b).toGraphData x β = v := by
      have := ((G b).mem_halfEdges v _).1 (List.mem_of_getElem? ha)
      cases β <;> exact this
    subst hx
    obtain ⟨c, hc, hcg⟩ := H.exists_germ hv
    obtain ⟨ψ, h0, hψ, hψc, hψI, hψg⟩ := hlegs i _ z ha hz
    exact ⟨fun t => c * ψ t, by simp [h0],
      fun p hp q hq hpq => mul_lt_mul_of_pos_left (hψ hp hq hpq) hc.1, continuousOn_const.mul hψc,
      fun t ht => ⟨mul_nonneg hc.1.le (hψI ht).1, mul_le_one₀ hc.2 (hψI ht).1 (hψI ht).2⟩,
      fun t ht => (hcg _ (hψI ht)).trans (hψg t ht)⟩
  · obtain ⟨⟨b', v', hv'⟩, rfl⟩ := H.drawing.exists_vertex w'
    change H.drawing.vertex _ ∈ _ at hw'
    rw [Equiv.symm_apply_apply] at hw'
    by_cases hb : b' = b
    · subst hb
      obtain rfl := huniq v' hw'
      rfl
    · exact absurd hw' (hO' hb _ (.inl ⟨v', rfl⟩))
  · obtain ⟨y, rfl⟩ := H.drawing.exists_edge j
    change H.drawing.edge _ t ∈ _ at hj
    change ∃ z ∈ _, H.drawing.edge _ t ∈ _
    rw [Equiv.symm_apply_apply] at hj ⊢
    obtain ⟨b', x, rfl, s, hsI, rfl⟩ := H.exists_place y ht
    rw [H.edge_place b' x hsI] at hj ⊢
    by_cases hb : b' = b
    · subst hb
      exact hedge x s hsI hj
    · exact absurd hj (hO' hb _ (edge_mem_support (G b').toGraphData x hsI))

/-- Two graphs joined at loose ends. -/
noncomputable def IsJoint.graph (H : IsJoint G e) : ColouredGraph C σ U :=
  H.drawing.toGraph H.isGraph H.exists_star

omit [T2Space S] in
/-- The vertices of the joined graph have the half-edges and the colours of the old ones. -/
theorem IsJoint.vertex_data (H : IsJoint G e) (i : Fin H.drawing.toData.numVertices)
    (w : JoinVertex G e) (hw : (Fintype.equivFin (JoinVertex G e)).symm i = w) :
    ∃ he : (G w.1).ends w.2 = H.drawing.toData.ends i,
      (G w.1).vertexColour w.2 ≫ eqToHom (congrArg lineObj he) = H.drawing.toData.vertexColour i ∧
      ∀ (n : ℕ) a, ((G w.1).halfEdges w.2)[n]? = some a →
        (H.drawing.toData.halfEdges i)[n]? =
          some (Fintype.equivFin (JoinEdge G e) (place e w.1 a.1), a.2) := by
  have he : (G w.1).ends w.2 = H.drawing.toData.ends i := by
    subst hw
    change _ = (((_ : List _).map _).map _).map _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => Prod.ext ?_ rfl
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact (H.colour_place _ a.1).symm
  subst hw
  refine ⟨he, ?_, fun n a ha => ?_⟩
  · exact ((Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
      (eqToHom_trans _ _))).symm
  · change (((_ : List _).map _).map _)[n]? = _
    rw [List.getElem?_map, List.getElem?_map, ha]
    rfl

omit [T2Space S] [Fintype I] in
/-- The time on the joined edge is affine in that on the old one. -/
theorem exists_placeTime_eq (e : ∀ b, I → Fin (G b).numEdges) (b : Bool) (x : Fin (G b).numEdges) :
    ∃ c α : ℝ, 0 < c ∧ 0 ≤ α ∧ α + c ≤ 1 ∧ ∀ t, placeTime e b x t = α + c * t := by
  by_cases h : ∃ i, e b i = x
  · obtain ⟨i, rfl⟩ := h
    cases b
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, fun t => by
        rw [placeTime_eq, cond_false]
        ring⟩
    · exact ⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, fun t => by
        rw [placeTime_eq, cond_true]
        ring⟩
  · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, fun t => by
      rw [placeTime_of_forall fun i hi => h ⟨i, hi⟩]
      ring⟩

/-- **The joined graph agrees with each of the two** off the other. -/
theorem IsJoint.agreeOutside (H : IsJoint G e) {b b' : Bool} (hb : b' ≠ b) :
    H.graph.AgreeOutside (G b).toGraphData (G b').support := by
  have hne : ∀ {c}, c ≠ b → c = b' := fun hc => by
    rw [Bool.eq_not.2 hc, Bool.eq_not.2 hb]
  have hfree : ∀ v, (G b).vertex v ∉ (G b').support →
      ∀ i, endVertex (G b).toGraphData (e b i) (!b) ≠ v := by
    rintro _ hv i rfl
    refine hv (.inl ⟨endVertex (G b').toGraphData (e b' i) (!b'), ?_⟩)
    rw [H.vertex_eq, H.vertex_eq]
  refine ⟨⟨fun j p hp q hq hpq hK => ?_, fun i hi => ?_⟩,
    ⟨fun x p hp q hq hpq hK => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := H.drawing.exists_edge j
    have hK' : ∀ t ∈ Icc p q, H.drawing.edge y t ∉ (G b').support := fun t ht => by
      have := hK t ht
      change H.drawing.edge _ t ∉ _ at this
      rwa [Equiv.symm_apply_apply] at this
    have hpl : ∀ t ∈ Icc p q, ∃ x, place e b x = y ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        placeTime e b x s = t := by
      intro t ht
      obtain ⟨c, x, rfl, s, hs, rfl⟩ := H.exists_place y
        (⟨hp.1.trans ht.1, ht.2.trans hq.2⟩ : t ∈ Icc (0 : ℝ) 1)
      obtain rfl : c = b := by
        by_contra hc
        obtain rfl := hne hc
        exact hK' _ ht (H.edge_place c x hs ▸ edge_mem_support (G c).toGraphData x hs)
      exact ⟨x, rfl, s, hs, rfl⟩
    obtain ⟨x, rfl, -⟩ := hpl p (left_mem_Icc.2 hpq.le)
    obtain ⟨c, α, hc, -, -, hτ⟩ := exists_placeTime_eq e b x
    have hs : ∀ t ∈ Icc p q, (t - α) / c ∈ Icc (0 : ℝ) 1 ∧ placeTime e b x ((t - α) / c) = t := by
      intro t ht
      obtain ⟨x', hx', s, hs, rfl⟩ := hpl t ht
      obtain rfl := H.place_injective b hx'
      rw [hτ, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']
      exact ⟨hs, hτ s⟩
    refine ⟨x, fun t => (t - α) / c, ?_, fun t _ t' _ h => div_lt_div_of_pos_right (by linarith) hc,
      by fun_prop, fun t ht => (hs t ht).1, fun t ht => ?_⟩
    · change _ = H.drawing.colour _
      rw [Equiv.symm_apply_apply]
      exact (H.colour_place b x).symm
    · change _ = H.drawing.edge _ t
      rw [Equiv.symm_apply_apply, ← H.edge_place b x (hs t ht).1, (hs t ht).2]
  · obtain ⟨⟨c, v, hv⟩, hw⟩ : ∃ w, (Fintype.equivFin (JoinVertex G e)).symm i = w := ⟨_, rfl⟩
    have hiv : H.graph.vertex i = (G c).vertex v := by
      change H.drawing.vertex _ = _
      rw [hw]
      rfl
    obtain rfl : c = b := by
      by_contra hc
      obtain rfl := hne hc
      exact hi (hiv ▸ .inl ⟨v, rfl⟩)
    obtain ⟨he, hcol, hh⟩ := H.vertex_data i ⟨c, v, hv⟩ hw
    refine ⟨v, hiv.symm, he.symm, ?_, fun n a ha => ?_⟩
    · have hc := congrArg (fun f => f ≫ eqToHom (congrArg lineObj he.symm)) hcol
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hc
      exact hc.symm
    · obtain ⟨⟨x, β⟩, ha'⟩ : ∃ a', ((G c).halfEdges v)[n]? = some a' := by
        have hl := congrArg (fun l => l[n]?) he
        have ha₁ : (H.drawing.toData.halfEdges i)[n]? = some a := ha
        simp only [GraphData.ends, List.getElem?_map, ha₁] at hl
        obtain ⟨a', ha', -⟩ := Option.map_eq_some_iff.1 hl
        exact ⟨a', ha'⟩
      obtain rfl := Option.some.inj (ha.symm.trans (hh n _ ha'))
      have hx : endVertex (G c).toGraphData x β = v := by
        have := ((G c).mem_halfEdges v _).1 (List.mem_of_getElem? ha')
        cases β <;> exact this
      subst hx
      obtain ⟨r, hr, hg⟩ := H.exists_germ hv
      refine ⟨_, ha', r, hr, fun t => t / r, zero_div r,
        fun t _ t' _ h => div_lt_div_of_pos_right h hr.1, by fun_prop, fun t ht =>
          ⟨div_nonneg ht.1 hr.1.le, (div_le_one hr.1).2 ht.2⟩, fun t ht => ?_⟩
      rw [← hg _ ⟨div_nonneg ht.1 hr.1.le, (div_le_one hr.1).2 ht.2⟩, mul_div_cancel₀ _ hr.1.ne']
      rfl
  · obtain ⟨c, α, hc, hα, hα', hτ⟩ := exists_placeTime_eq e b x
    refine ⟨Fintype.equivFin (JoinEdge G e) (place e b x), placeTime e b x, ?_,
      fun t _ t' _ h => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · change H.drawing.colour _ = _
      rw [Equiv.symm_apply_apply]
      exact H.colour_place b x
    · rw [hτ, hτ]
      nlinarith
    · rw [funext hτ]
      fun_prop
    · rw [hτ]
      have h0 := hp.1.trans ht.1
      have h1 := ht.2.trans hq.2
      constructor <;> nlinarith
    · change H.drawing.edge _ _ = _
      rw [Equiv.symm_apply_apply, H.edge_place b x ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩]
  · obtain ⟨i, hi⟩ : ∃ i : Fin H.graph.numVertices,
        (Fintype.equivFin (JoinVertex G e)).symm i = ⟨b, v, hfree v hv⟩ :=
      (Fintype.equivFin (JoinVertex G e)).symm.surjective _
    obtain ⟨he, hcol, hh⟩ := H.vertex_data i _ hi
    refine ⟨i, ?_, he, hcol, fun n a ha => ?_⟩
    · change H.drawing.vertex _ = _
      rw [hi]
      rfl
    · obtain ⟨x, β⟩ := a
      have hx : endVertex (G b).toGraphData x β = v := by
        have := ((G b).mem_halfEdges v _).1 (List.mem_of_getElem? ha)
        cases β <;> exact this
      obtain ⟨r, hr, hg⟩ := H.exists_germ (x := x) (β := β) (hx ▸ hfree v hv)
      exact ⟨_, hh n _ ha, 1, by norm_num, fun t => r * t, mul_zero r,
        fun t _ t' _ h => mul_lt_mul_of_pos_left h hr.1, by fun_prop, fun t ht =>
          ⟨mul_nonneg hr.1.le ht.1, mul_le_one₀ hr.2 ht.1 ht.2⟩, fun t ht => hg t ht⟩

/-- The loose ends are no vertices of the joined graph. -/
theorem IsJoint.vertex_ne (H : IsJoint G e) (j : Fin H.graph.numVertices) (i : I) :
    H.graph.vertex j ≠ (G true).vertex (endVertex (G true).toGraphData (e true i) false) := by
  obtain ⟨⟨b, v, hv⟩, rfl⟩ := H.drawing.exists_vertex j
  change H.drawing.vertex _ ≠ _
  rw [Equiv.symm_apply_apply, ← H.vertex_eq b i]
  exact fun h => hv i ((G b).vertex_injective h).symm

end Star

end FurtherTheorems.AnnularNets
