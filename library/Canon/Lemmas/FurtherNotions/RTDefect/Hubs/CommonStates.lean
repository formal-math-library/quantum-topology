/-
The states of spheres with a common graph.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CommonGraph
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Renamed
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Spread

/-!
# The states of spheres with a common graph

The hubs of the vertices of two spheres with a common graph differ only at ends of edges in regions.
They are joined along the common edges, so the spheres have the same states.

## Main results

* `FurtherNotions.RTDefect.isStateSpace_iff_of_haveCommonGraph`: two spheres with a common graph have
  the same states.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- A decorated sphere has vertices. -/
theorem nonempty_vertexFinset {D : DefectTQFT.DefectData.{v} 3} {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) : S.vertexFinset.Nonempty := by
  by_contra h
  have key (n : ℕ) : facesOf S n = ∅ := Finset.eq_empty_of_forall_notMem fun s hs => by
    obtain ⟨hs, -⟩ := mem_facesOf.1 hs
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    exact h ⟨v, subset_vertexFinset hs hv⟩
  simpa [key] using card_facesOf hS

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  [LeftRigidCategory (regionProduct E I).carrier]

open Classical in
/-- The names of the ends of edges in `G`; others have none. -/
def edgeName (G : Set (Finset ℕ)) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if {x.1, x.2} ∈ G then some x else none

theorem eq_of_edgeName {G : Set (Finset ℕ)} (y x : ℕ × ℕ) (h : edgeName G y = some x) :
    id x = y := by
  unfold edgeName at h
  split_ifs at h
  exact (Option.some.inj h).symm

open Classical in
/-- The spheres `S` and `S'` agree at the vertex `v`, as far as the edges `G` are concerned, which
contain the walls. -/
structure AgreeAt {L : Fin 4 → Type*} (S S' : StratifiedComplex L 1) (G : Set (Finset ℕ)) (v : ℕ) :
    Prop where
  label_vertex : S'.label {v} = S.label {v} ∧ S'.orient {v} = S.orient {v}
  label_edge : ∀ u, v ≠ u → {v, u} ∈ G → S'.label {v, u} = S.label {v, u} ∧
    S'.orient {v, u} = S.orient {v, u}
  mem_of_isWallEdge : ∀ u, IsWallEdge S v u ∨ IsWallEdge S' v u → {v, u} ∈ G
  exists_isStar : ∃ l l', IsStar S v l ∧ IsStar S' v l' ∧
    l.filter (fun u => {v, u} ∈ G) = l'.filter fun u => {v, u} ∈ G

section Vertex

variable {S S' : StratifiedComplex (HigherLabel P E) 1} {G : Set (Finset ℕ)} {v : ℕ}
  (h : AgreeAt S S' G v) (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
include h hS

open Classical in
omit [LeftRigidCategory (regionProduct E I).carrier] in
/-- The order around a vertex can begin anywhere in both spheres. -/
theorem AgreeAt.exists_star {star : List ℕ} (hs : IsStar S v star) : ∃ star', IsStar S' v star' ∧
    star.filter (fun u => {v, u} ∈ G) = star'.filter fun u => {v, u} ∈ G := by
  obtain ⟨l, l', hl, hl', h⟩ := h.exists_isStar
  obtain ⟨n, rfl⟩ := hl.isRotated hS hs
  rw [List.rotate_eq_drop_append_take_mod]
  generalize n % l.length = n at *
  rw [← List.take_append_drop n l, List.filter_append, eq_comm, List.filter_eq_append_iff] at h
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h
  exact ⟨l₂ ++ l₁, hl'.of_isRotated List.isRotated_append, by simp [h₁, h₂]⟩

/-- A vertex has the same hub in both spheres, as far as the common edges are concerned. -/
theorem AgreeAt.exists_isVertexHub {F : WallHub P E I} (hF : IsVertexHub S I v F) :
    ∃ F', IsVertexHub S' I v F' ∧ (F.rename (edgeName G) id).IsTurned (regionProduct E I).twist
      (F'.rename (edgeName G) id) := by
  classical
  have hw (u : ℕ) : IsWallEdge S' v u ↔ IsWallEdge S v u :=
    ⟨fun hu => ⟨hu.1, (h.label_edge u hu.1 (h.mem_of_isWallEdge u (.inr hu))).1 ▸ hu.2⟩,
      fun hu => ⟨hu.1, (h.label_edge u hu.1 (h.mem_of_isWallEdge u (.inl hu))).1.symm ▸ hu.2⟩⟩
  have hon {star star' : List ℕ} (he : star.filter (fun u => {v, u} ∈ G) =
      star'.filter fun u => {v, u} ∈ G) : onWalls S' v star' = onWalls S v star := by
    have key (l : List ℕ) : (l.filter fun u => {v, u} ∈ G).filter (fun u => IsWallEdge S v u) =
        l.filter fun u => IsWallEdge S v u := by
      rw [List.filter_filter]
      refine List.filter_congr fun u _ => ?_
      have := h.mem_of_isWallEdge u
      by_cases hu : IsWallEdge S v u <;> simp_all
    simp only [onWalls, hw]
    rw [← key star, he, key]
  have hstrand {X : StrandLabel P E I} {ε : ℤˣ} {star star' : List ℕ} (hX : IsStrandAt S v X ε star)
      (he : star.filter (fun u => {v, u} ∈ G) = star'.filter fun u => {v, u} ∈ G) :
      IsStrandAt S' v X ε star' := by
    refine ⟨?_, ?_⟩
    · have := hX.label_point
      match X with
      | .inl x => exact ⟨h.label_vertex.1.trans this.1, h.label_vertex.2.trans this.2⟩
      | .inr w => exact h.label_vertex.1.trans this
    · rw [hon he]
      obtain ⟨h₁, h₂⟩ := List.forall₂_iff_zip.1 hX.label_ends
      refine List.forall₂_iff_zip.2 ⟨h₁, fun {u w} huw => ?_⟩
      have hu := (mem_onWalls.1 (List.of_mem_zip huw).1).2
      obtain ⟨h₃, h₄⟩ := h.label_edge u hu.1 (h.mem_of_isWallEdge u (.inl hu))
      rw [IsWallOn, IsInward, h₃, h₄]
      exact h₂ huw
  have hends (l : List ℕ) : (l.map fun u => (v, u)).filterMap (edgeName G) =
      (l.filter fun u => {v, u} ∈ G).map fun u => (v, u) := by
    rw [List.filterMap_map, ← List.filterMap_eq_map, List.filterMap_filter]
    exact List.filterMap_congr fun u _ => by simp [edgeName]
  have key {M : (regionProduct E I).carrier} {l l' : List (ℕ × ℕ)}
      {a a' : ℕ × ℕ → ∀ i : WallAmong P I, (i.mon E).X ⊗ M ⟶ M}
      (hl : l.filterMap (edgeName G) = l'.filterMap (edgeName G))
      (ha : ∀ x ∈ l.filterMap (edgeName G), ∀ i, a' x i = a x i) :
      (Hub.rename (edgeName G) id (⟨M, l, a⟩ : WallHub P E I)).IsTurned (regionProduct E I).twist
        (Hub.rename (edgeName G) id ⟨M, l', a'⟩) :=
    ⟨_, _, .of_iso hl (Iso.refl _) fun x hx i => (ha x hx i).trans (conjAct_refl _).symm⟩
  cases hF with
  | region h' hs hF =>
    obtain ⟨star', hs', he⟩ := h.exists_star hS hs
    exact ⟨plainHub I v star', .region (h.label_vertex.1.trans h') hs' (.refl _),
      .trans (.rename eq_of_edgeName hF) (key (by rw [hends, hends, he]) fun _ _ _ => rfl)⟩
  | positive h' hs hF =>
    obtain ⟨star', hs', he⟩ := h.exists_star hS hs
    refine ⟨_, .positive (hstrand h' he) hs' (.refl _), .trans (.rename eq_of_edgeName hF) ?_⟩
    rw [hon he]
    exact key (by rw [hends, hends, he]) fun _ _ _ => rfl
  | @negative star X h' hs hF =>
    obtain ⟨star', hs', he⟩ := h.exists_star hS hs
    have he : star.filter (fun u => {v, u} ∈ G) =
        star'.reverse.filter fun u => {v, u} ∈ G := by
      rw [List.filter_reverse, ← he, List.filter_reverse, List.reverse_reverse]
    refine ⟨_, .negative (hstrand h' he) (by rwa [List.reverse_reverse]) (.refl _),
      .trans (.rename eq_of_edgeName hF) ?_⟩
    rw [hon he]
    have hr (l : List ℕ) : (l.map fun u => (v, u)).reverse.filterMap (edgeName G) =
        ((l.filter fun u => {v, u} ∈ G).map fun u => (v, u)).reverse := by
      rw [List.filterMap_reverse, hends]
    refine key ((hr _).trans (he ▸ (hr _).symm)) fun x hx i => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (hr star ▸ hx))
    obtain ⟨hu, hG⟩ := List.mem_filter.1 hu
    have hu := ((hs.2.1 u).1 (List.mem_reverse.2 hu)).1
    have : endSign S' (v, u) = endSign S (v, u) := by
      rw [endSign, endSign, (h.label_edge u hu.symm (by simpa using hG)).2]
    rw [this]
    rfl

end Vertex

section Sphere

variable {K R : StratifiedComplex (HigherLabel P E) 1} {G : Set (Finset ℕ)}
  (h : HaveCommonGraph K R G) (hK : IsDefectSphere (higherData P E).adjacency (i := 0) K)
include h hK

/-- The vertices of `K` are joined along the common edges in both spheres. -/
theorem HaveCommonGraph.exists_joinSteps (hθ : IsTwist (regionProduct E I).twist)
    {F F' : ℕ → WallHub P E I} (hF : ∀ v ∈ K.vertices, IsVertexHub K I v (F v))
    (hF' : ∀ v ∈ K.vertices, IsVertexHub R I v (F' v))
    (hFF' : ∀ v ∈ K.vertices, ((F v).rename (edgeName G) id).IsTurned (regionProduct E I).twist
      ((F' v).rename (edgeName G) id)) :
    ∃ H H', Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
        (K.vertexFinset.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H} ∧
      Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
        (K.vertexFinset.val.map fun v => Quotient.mk _ (F' v)) {Quotient.mk _ H'} ∧
      (H.rename (edgeName G) id).IsTurned (regionProduct E I).twist
        (H'.rename (edgeName G) id) := by
  have key (n : ℕ) (hn : n < K.vertexFinset.card) : ∃ O ⊆ K.vertexFinset, O.card = n + 1 ∧
      ∃ H H', Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
        (O.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H} ∧
      Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
        (O.val.map fun v => Quotient.mk _ (F' v)) {Quotient.mk _ H'} ∧
      (H.rename (edgeName G) id).IsTurned (regionProduct E I).twist
        (H'.rename (edgeName G) id) := by
    induction n with
    | zero =>
      obtain ⟨u, hu⟩ := Finset.card_pos.1 hn
      exact ⟨{u}, Finset.singleton_subset_iff.2 hu, rfl, F u, F' u, .refl, .refl,
        hFF' u (mem_vertexFinset.1 hu)⟩
    | succ n ih =>
      obtain ⟨O, hO, hn', H, H', hH, hH', hHH'⟩ := ih (by omega)
      have hOK (v : ℕ) (hv : v ∈ O) : v ∈ K.vertices := mem_vertexFinset.1 (hO hv)
      obtain ⟨a, ha, v, hv, hG⟩ : ∃ a ∈ O, ∃ v ∉ O, {v, a} ∈ G := by
        by_contra! h'
        obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < O.card by omega)
        have := Finset.card_le_card fun u hu => h.connected O (fun v u hvu hv => by
          by_contra hu
          exact h' v hv u hu (Finset.pair_comm v u ▸ hvu)) a (hOK a ha) ha (mem_vertexFinset.1 hu)
        omega
      have hva : v ≠ a := fun e => hv (e ▸ ha)
      have hG' : {a, v} ∈ G := Finset.pair_comm v a ▸ hG
      have hvK := (h.label_edge v a hva hG).1
      have hvK' := mem_vertices_of_mem hvK (v := v) (by simp)
      have hFO (u : ℕ) (hu : u ∈ O) := hF u (hOK u hu)
      have hFO' (u : ℕ) (hu : u ∈ O) := hF' u (hOK u hu)
      obtain ⟨hn₁, hm₁⟩ := mem_ends_of_joinSteps hFO hH
      obtain ⟨hn₂, hm₂⟩ := (hF v hvK').mem_ends
      obtain ⟨hn₃, hm₃⟩ := mem_ends_of_joinSteps hFO' hH'
      obtain ⟨hn₄, hm₄⟩ := (hF' v hvK').mem_ends
      obtain ⟨J, J', hJ, hJ', hJJ'⟩ := Hub.exists_joinStep_rename eq_of_edgeName (y := (v, a))
        (x := (v, a)) (if_pos hG) (if_pos hG') hθ (hFF' v hvK') hHH' ((hm₂ _).2 ⟨rfl, hva, hvK⟩)
        ((hm₁ _).2 ⟨ha, hva.symm, Finset.pair_comm v a ▸ hvK⟩)
        (List.nodup_append'.2 ⟨hn₂, hn₁, fun x hx hx' => hv (((hm₂ x).1 hx).1 ▸ ((hm₁ x).1 hx').1)⟩)
        (List.nodup_append'.2 ⟨hn₄, hn₃, fun x hx hx' => hv (((hm₄ x).1 hx).1 ▸ ((hm₃ x).1 hx').1)⟩)
      refine ⟨insert v O, Finset.insert_subset (mem_vertexFinset.2 hvK') hO, by simp [hv, hn'], J,
        J', ?_, ?_, hJJ'⟩ <;> rw [Finset.insert_val_of_notMem hv, Multiset.map_cons]
      · exact .tail (hH.lift _ fun _ _ h => h.cons _) hJ
      · exact .tail (hH'.lift _ fun _ _ h => h.cons _) hJ'
  have hpos : 0 < K.vertexFinset.card :=
    Finset.card_pos.2 (nonempty_vertexFinset (D := higherData P E) hK)
  obtain ⟨O, hO, hn, h⟩ := key (K.vertexFinset.card - 1) (by omega)
  rwa [Finset.eq_of_subset_of_card_le hO (by omega)] at h

/-- Spheres with a common graph have the same states. -/
theorem isStateSpace_iff_of_haveCommonGraph (hθ : IsRibbon (regionProduct E I).twist)
    (hR : IsDefectSphere (higherData P E).adjacency (i := 0) R)
    (hI : ∀ s (w : WallLabel P), K.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I)
    {X : Type v} [AddCommGroup X] [Module k X] : IsStateSpace K I X ↔ IsStateSpace R I X := by
  have hG {u w : ℕ} (h' : IsWallEdge K u w ∨ IsWallEdge R u w) : {u, w} ∈ K.faces ∧
      R.label {u, w} = K.label {u, w} ∧ R.orient {u, w} = K.orient {u, w} :=
    h.label_edge u w (h'.elim And.left And.left) (h.mem_of_isWallEdge u w h')
  have hw : IsWallEdge R = IsWallEdge K := by
    ext u w
    exact ⟨fun h' => ⟨h'.1, (hG (.inr h')).2.1 ▸ h'.2⟩,
      fun h' => ⟨h'.1, (hG (.inl h')).2.1.symm ▸ h'.2⟩⟩
  have hIR (s) (w : WallLabel P) (hs : R.label s = some ⟨2, w⟩) : w.source ∈ I ∧ w.target ∈ I := by
    have hs₀ := nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl))
    have hs' := R.card_le hs
    obtain ⟨v, u, hvu, hl⟩ : ∃ v u, v ≠ u ∧ R.label {v, u} = some ⟨2, w⟩ := by
      obtain h₁ | h₂ : s.card = 1 ∨ s.card = 2 := by
        have := hs₀.card_pos
        have : s.card + 1 ≤ 2 + 1 := hs'
        omega
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h₁
        obtain ⟨a, _, -, ha, h⟩ := exists_wallEdges hR.1 hs
        exact ⟨v, a, ((ha a).2 (.inl rfl)).1, (h a ((ha a).2 (.inl rfl))).1⟩
      · obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.1 h₂
        exact ⟨v, u, hvu, hs⟩
    exact hI {v, u} w ((hG (.inr ⟨hvu, w, hl⟩)).2.1.symm.trans hl)
  have hv (v) (hv : v ∈ K.vertices) : AgreeAt K R G v :=
    ⟨h.label_vertex v hv, fun u hu hG => (h.label_edge v u hu hG).2, h.mem_of_isWallEdge v,
      h.exists_isStar v hv⟩
  have hv' (v) (hv' : v ∈ K.vertices) : AgreeAt R K G v := by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, l, l', hl, hl', h₅⟩ := hv v hv'
    exact ⟨⟨h₁.symm, h₂.symm⟩, fun u hu hG => ⟨(h₃ u hu hG).1.symm, (h₃ u hu hG).2.symm⟩,
      fun u hu => h₄ u hu.symm, l', l, hl', hl, h₅.symm⟩
  suffices key : ∀ {F F' : ℕ → WallHub P E I}, (∀ v ∈ K.vertices, IsVertexHub K I v (F v)) →
      (∀ v ∈ K.vertices, IsVertexHub R I v (F' v)) →
      (∀ v ∈ K.vertices, ((F v).rename (edgeName G) id).IsTurned (regionProduct E I).twist
        ((F' v).rename (edgeName G) id)) →
      ∃ (Y : Type v) (_ : AddCommGroup Y) (_ : Module k Y), IsStateSpace K I Y ∧
        IsStateSpace R I Y by
    constructor
    · intro hX
      obtain ⟨F, -, hF, -⟩ := id hX
      have : Nonempty (WallHub P E I) := ⟨F 0⟩
      choose! F' hF' hFF' using fun v hv' => (hv v hv').exists_isVertexHub hK (hF v hv')
      obtain ⟨Y, _, _, hY, hY'⟩ := key hF hF' hFF'
      obtain ⟨e⟩ := hX.nonempty_linearEquiv hθ hK hY
      obtain ⟨F, H, h₁, h₂, ⟨f⟩⟩ := hY'
      exact ⟨F, H, h₁, h₂, ⟨e.trans f⟩⟩
    · intro hX
      obtain ⟨F', -, hF', -⟩ := id hX
      have : Nonempty (WallHub P E I) := ⟨F' 0⟩
      choose! F hF hFF' using fun v hv => (hv' v hv).exists_isVertexHub hR (hF' v (h.subset hv))
      obtain ⟨Y, _, _, hY, hY'⟩ :=
        key hF (fun v hv => hF' v (h.subset hv)) fun v hv => (hFF' v hv).symm
      obtain ⟨e⟩ := hX.nonempty_linearEquiv hθ hR hY'
      obtain ⟨F, H, h₁, h₂, ⟨f⟩⟩ := hY
      exact ⟨F, H, h₁, h₂, ⟨e.trans f⟩⟩
  -- the hubs of the vertices, joined along the common edges
  intro F F' hF hF' hFF'
  obtain ⟨H, H', hH, hH', hHH'⟩ := h.exists_joinSteps hK hθ.1 hF hF' hFF'
  -- the ends of walls are the same
  have hV : (K.vertexFinset : Set ℕ) = K.vertices := K.finite_vertices.coe_toFinset
  have hp {w : WallAmong P I} {x y : ℕ × ℕ} (h' : wallEnds K I K.vertices w x y) : y = x.swap ∧
      IsWallEdge K x.1 x.2 := by
    obtain ⟨rfl, h''⟩ := h'.2.eq_swap subset_rfl
    exact ⟨rfl, h'', w.1, h'.1⟩
  have hends : wallEnds R I K.vertexFinset = wallEnds K I K.vertices := by
    ext w x y
    rw [wallEnds, wallEnds, AreEnds, AreEnds, hV]
    simp only [IsPiece, hw]
    refine and_congr_left fun ⟨l, hl, ⟨t, ht⟩, _⟩ => ?_
    rw [← ht] at hl
    rw [(hG (.inl (List.isChain_cons_cons.1 hl.1).1)).2.1]
  have hn {w : WallAmong P I} {x y : ℕ × ℕ} : wallEnds K I K.vertices w x y ↔ ∃ x' y',
      edgeName G x = some x' ∧ edgeName G y = some y' ∧ wallEnds K I K.vertices w x' y' := by
    constructor
    · intro h'
      obtain ⟨rfl, h''⟩ := hp h'
      exact ⟨x, _, if_pos (h.mem_of_isWallEdge _ _ (.inl h'')),
        if_pos (h.mem_of_isWallEdge _ _ (.inl h''.symm)), h'⟩
    · rintro ⟨x', y', hx, hy, h'⟩
      rwa [← eq_of_edgeName _ _ hx, ← eq_of_edgeName _ _ hy]
  obtain ⟨e₁⟩ := Hub.nonempty_linearEquiv_rename (θ := (regionProduct E I).twist) k eq_of_edgeName
    (F := H) (σ := endSign K) (σ' := endSign K) (m := wallEnds K I K.vertices)
    (m' := wallEnds K I K.vertices)
    (fun _ x _ _ y _ h => by rw [← eq_of_edgeName y x h]; rfl) fun _ _ _ _ _ => hn
  obtain ⟨e₂⟩ := Hub.nonempty_linearEquiv_of_isTurned (k := k) (σ := endSign K)
    (m := wallEnds K I K.vertices) hθ.1 (fun w x y h => by
      obtain ⟨rfl, h'⟩ := hp h
      exact ⟨⟨by simpa [Finset.pair_comm x.2] using h.1, h.2.symm⟩, endSign_swap h'.1⟩) hHH'
  obtain ⟨e₃⟩ := Hub.nonempty_linearEquiv_rename (θ := (regionProduct E I).twist) k eq_of_edgeName
    (F := H') (σ := endSign K) (σ' := endSign R) (m := wallEnds K I K.vertices)
    (m' := wallEnds K I K.vertices) (fun _ x _ hx y _ h => by
      obtain rfl : x = y := eq_of_edgeName y x h
      rw [endSign, endSign, (hG (.inl (hp hx).2)).2.2]) fun _ _ _ _ _ => hn
  obtain ⟨F'', H'', h₁, h₂, ⟨e⟩⟩ := isStateSpace_of_joinSteps hθ hR hIR (U := K.vertexFinset)
    (fun v hv => mem_vertexFinset.2 (h.subset (mem_vertexFinset.1 hv)))
    (nonempty_vertexFinset (D := higherData P E) hK)
    (fun v x hx => mem_vertexFinset.2 (h.mem_of_label v x hx)) (fun u w huw => by
      have hf := (hG (.inr huw)).1
      have h₁ := mem_vertices_of_mem hf (v := u) (by simp)
      have h₂ := mem_vertices_of_mem hf (v := w) (by simp)
      exact ⟨[u, w], isPiece_pair huw (hV ▸ h₁) (hV ▸ h₂),
        List.infix_refl _⟩)
    (fun v hv => hF' v (mem_vertexFinset.1 hv)) hH'
  rw [hends] at e
  exact ⟨_, _, _, ⟨F, H, hF, hH, ⟨.refl _ _⟩⟩, F'', H'', h₁, h₂,
    ⟨((e₁.trans e₂).trans e₃.symm).trans e⟩⟩

end Sphere

end FurtherNotions.RTDefect

end
