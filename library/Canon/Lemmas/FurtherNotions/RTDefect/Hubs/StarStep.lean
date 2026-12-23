/-
The states of a sphere at which an edge is cut.
-/
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Spread
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Starred

/-!
# The states of a starred sphere

An edge of a decorated sphere is cut at a new vertex.  Without the edge the sphere is still
connected, so the old vertices can be joined without it, before and after it is cut, with the same
states.

## Main results

* `FurtherNotions.RTDefect.exists_joinSteps_of_adjacent`: connected vertices can be joined.
* `FurtherNotions.RTDefect.isStateSpace_starEdge_iff`: the states before and after an edge is cut.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

section Pieces

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {M : Set ℕ} {u v t : ℕ}

theorem areEnds_swap {x : ℕ × ℕ} (h : IsWallEdge S x.1 x.2) (h₁ : x.1 ∈ M) (h₂ : x.2 ∈ M) :
    AreEnds S M x x.swap :=
  ⟨[x.1, x.2], isPiece_pair h h₁ h₂, List.prefix_rfl, List.prefix_rfl⟩

/-- Two edges in a wall are a piece if the vertex between them has no mark. -/
theorem isPiece_triple (h : IsWallEdge S u v) (h' : IsWallEdge S v t) (hut : u ≠ t) (hu : u ∈ M)
    (hv : v ∉ M) (ht : t ∈ M) : IsPiece S M [u, v, t] :=
  (isArc_iff.1 ⟨by simp [h.1, h'.1, hut], by simp [h, h'], by
    simp [hu, hv, ht, h.1, h'.1.symm]⟩).2

end Pieces

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι}
  [LeftRigidCategory (regionProduct E I).carrier]

/-- Vertices that are connected by edges can be joined. -/
theorem exists_joinSteps_of_adjacent {U : Finset ℕ} (hU : U.Nonempty) {F : ℕ → WallHub P E I}
    (hF : ∀ v ∈ U, IsVertexHub S I v (F v))
    (hc : ∀ O ⊂ U, O.Nonempty → ∃ a ∈ O, ∃ v ∈ U, v ∉ O ∧ {a, v} ∈ S.faces) :
    ∃ H, Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
      (U.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H} := by
  have key (n : ℕ) (hn : n < U.card) : ∃ O ⊆ U, O.card = n + 1 ∧ ∃ H,
      Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
        (O.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H} := by
    induction n with
    | zero =>
      obtain ⟨u, hu⟩ := hU
      exact ⟨{u}, Finset.singleton_subset_iff.2 hu, rfl, F u, .refl⟩
    | succ n ih =>
      obtain ⟨O, hO, hn', H, hH⟩ := ih (by omega)
      obtain ⟨a, ha, v, hvU, hv, hav⟩ := hc O (hO.ssubset_of_ne fun e => by subst e; omega)
        (Finset.card_pos.1 (by omega))
      have hFO (u : ℕ) (hu : u ∈ O) := hF u (hO hu)
      obtain ⟨hn₁, hm₁⟩ := mem_ends_of_joinSteps hFO hH
      obtain ⟨hn₂, hm₂⟩ := (hF v hvU).mem_ends
      have hne : v ≠ a := fun e => hv (e ▸ ha)
      have hd : ((F v).ends ++ H.ends).Nodup :=
        List.nodup_append'.2 ⟨hn₂, hn₁, fun x hx hx' => hv (((hm₂ x).1 hx).1 ▸ ((hm₁ x).1 hx').1)⟩
      obtain ⟨d, hd'⟩ := Hub.exists_joined (θ := (regionProduct E I).twist) (x := (v, a))
        (a := Quotient.mk _ (F v)) (b := Quotient.mk _ H)
        ((hm₂ (v, a)).2 ⟨rfl, hne, Finset.pair_comm a v ▸ hav⟩)
        ((hm₁ (a, v)).2 ⟨ha, hne.symm, hav⟩) hd
      obtain ⟨H', rfl⟩ := Quotient.exists_rep d
      refine ⟨insert v O, Finset.insert_subset hvU hO, by simp [hv, hn'], H', ?_⟩
      rw [Finset.insert_val_of_notMem hv, Multiset.map_cons]
      exact .tail (hH.lift _ fun _ _ h => h.cons _)
        (hd'.joinStep (regionProduct E I).isTwist hd 0)
  obtain ⟨O, hO, hn, h⟩ := key (U.card - 1) (by have := hU.card_pos; omega)
  rwa [Finset.eq_of_subset_of_card_le hO (by have := hU.card_pos; omega)] at h

theorem starName_of_ne {a b w : ℕ} {y : ℕ × ℕ} (h₁ : y.1 ≠ w) (h₂ : y.2 ≠ w) (h₃ : y ≠ (a, b))
    (h₄ : y ≠ (b, a)) : starName a b w y = some y := by
  unfold starName
  rw [if_neg fun h => h₂ (congrArg Prod.snd h), if_neg fun h => h₂ (congrArg Prod.snd h),
    if_neg (by tauto)]

section Star

variable {a b w : ℕ} (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)

include hw in
omit [LeftRigidCategory (regionProduct E I).carrier] in
/-- The edges between old vertices remain, except for the one that is cut. -/
theorem label_starEdge_of_mem {u v : ℕ} (hu : u ∈ S.vertices) (hv : v ∈ S.vertices) :
    (S.starEdge a b w).label {u, v} =
      if {a, b} ⊆ ({u, v} : Finset ℕ) then none else S.label {u, v} := by
  rw [label_starEdge, starLabel, starParent_of_notMem]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => hw (h ▸ hu), fun h => hw (h ▸ hv)⟩

include hab hw in
omit [LeftRigidCategory (regionProduct E I).carrier] in
/-- Without an edge a decorated sphere is still connected. -/
theorem exists_adjacent_starEdge (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {O : Finset ℕ} (hO : O ⊂ S.vertexFinset) (hO' : O.Nonempty) :
    ∃ u ∈ O, ∃ v ∈ S.vertexFinset, v ∉ O ∧ {u, v} ∈ (S.starEdge a b w).faces := by
  by_contra! h
  have key {u v : ℕ} (huv : {u, v} ∈ S.faces) (hne : ¬ {a, b} ⊆ ({u, v} : Finset ℕ)) (hu : u ∈ O) :
      v ∈ O := by
    have hv := mem_vertices_of_mem huv (v := v) (by simp)
    by_contra hvO
    refine h u hu v (mem_vertexFinset.2 hv) hvO ?_
    rwa [mem_faces, label_starEdge_of_mem hw (mem_vertices_of_mem huv (by simp)) hv, if_neg hne]
  obtain ⟨u, hu⟩ := hO'
  refine hO.2 fun v hv => mem_of_adjacent (preconnectedSpace hS) (O := O)
    (mem_vertexFinset.1 (hO.1 hu)) hu (fun x y hxy hx => ?_) (mem_vertexFinset.1 hv)
  by_cases hne : {a, b} ⊆ ({x, y} : Finset ℕ)
  · have heq : ({a, b} : Finset ℕ) = {x, y} :=
      Finset.eq_of_subset_of_card_le hne (Finset.card_le_two.trans_eq (Finset.card_pair hab).symm)
    have hxy' : x ≠ y := fun e => by simpa [e, hab] using congrArg Finset.card heq
    obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hxy (v := x) (by simp))
    obtain ⟨i, rfl⟩ := exists_vertex_eq C (u := y)
      (mem_faces_link.2 ⟨by simpa using hxy', by simp, hxy⟩)
    have ht := (C.triangle (i + 1)).1
    have h₁ := ne_vertex C (i + 1 + 1)
    have h₂ := C.vertex_ne_succ (i + 1)
    refine key (S.isSome_of_subset ht (by simp [Finset.insert_subset_iff]) (by simp))
      (fun h => ?_) (key (v := C.vertex (i + 1 + 1)) (S.isSome_of_subset ht
        (by simp [Finset.insert_subset_iff]) (by simp)) (fun h => ?_) hx)
    · have := h (heq ▸ Finset.mem_insert_self x _)
      simp [h₁, hxy'] at this
    · have := h (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (C.vertex (i + 1))))
      simp [h₂, hxy'.symm] at this
  · exact key hxy hne hx

include hab he hw in
omit [LeftRigidCategory (regionProduct E I).carrier] in
/-- Between the old vertices there are the same pieces of walls as before. -/
theorem areEnds_starEdge_iff {y y' : ℕ × ℕ} (hy : y.1 ∈ S.vertices) :
    AreEnds (S.starEdge a b w) S.vertices y y' ↔ ∃ x x', starName a b w y = some x ∧
      starName a b w y' = some x' ∧ AreEnds S S.vertices x x' := by
  have ha : a ∈ S.vertices := mem_vertices_of_mem he (by simp)
  have hb : b ∈ S.vertices := mem_vertices_of_mem he (by simp)
  have haw : a ≠ w := fun h => hw (h ▸ ha)
  have hbw : b ≠ w := fun h => hw (h ▸ hb)
  have hold {u v : ℕ} (hu : u ∈ S.vertices) (hv : v ∈ S.vertices) :
      IsWallEdge (S.starEdge a b w) u v ↔
        IsWallEdge S u v ∧ (u, v) ≠ (a, b) ∧ (u, v) ≠ (b, a) := by
    rw [IsWallEdge, label_starEdge_of_mem hw hu hv, IsWallEdge, and_assoc]
    refine and_congr_right fun huv => ?_
    by_cases hne : {a, b} ⊆ ({u, v} : Finset ℕ)
    · simp only [if_pos hne]
      simp only [Finset.insert_subset_iff, Finset.mem_insert, Finset.mem_singleton,
        Finset.singleton_subset_iff] at hne
      grind
    · rw [if_neg hne, and_iff_left]
      constructor <;> rintro ⟨⟩
      exacts [hne subset_rfl, hne (Finset.pair_comm a b).subset]
  have hnew (h : IsWallEdge S a b) : IsWallEdge (S.starEdge a b w) a w ∧
      IsWallEdge (S.starEdge a b w) w b :=
    ⟨((isWallEdge_starEdge_iff hab he hw).2 ⟨.inl rfl, h.2⟩).symm,
      (isWallEdge_starEdge_iff hab he hw).2 ⟨.inr rfl, h.2⟩⟩
  constructor
  · rintro ⟨l, hl, ⟨t, rfl⟩, hy'⟩
    have h := (List.isChain_cons_cons.1 hl.1).1
    by_cases hyw : y.2 = w
    · rw [hyw] at h hl hy'
      obtain ⟨h₁, h₂⟩ := (isWallEdge_starEdge_iff hab he hw).1 h.symm
      obtain _ | ⟨z, t⟩ := t
      · exact absurd ((hl.2.2 1 (by simp)).2 (.inr rfl)) hw
      obtain ⟨h₃, -⟩ := (isWallEdge_starEdge_iff hab he hw).1
        (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hl.1).2).1
      obtain rfl := eq_nil_of_isPiece (s := [y.1, w]) hl (by simp)
        (by rcases h₃ with rfl | rfl <;> assumption)
      obtain ⟨s, hs⟩ := hy'
      obtain ⟨h₄, h₅, -⟩ : y'.1 = z ∧ y'.2 = w ∧ s = [y.1] := by simpa using hs
      have hz : y.1 ≠ z := fun e => hl.2.1 z w (by simp [e])
      obtain ⟨u, v⟩ := y
      obtain ⟨u', v'⟩ := y'
      dsimp only at h₁ h₄ h₅ hyw hz
      subst h₄ h₅ hyw
      have hS : IsWallEdge S a b := ⟨hab, h₂⟩
      rcases h₁ with rfl | rfl <;> rcases h₃ with rfl | rfl
      · exact absurd rfl hz
      · exact ⟨_, _, if_pos rfl, (if_neg (by simpa using hab.symm)).trans (if_pos rfl),
          areEnds_swap (x := (u, u')) hS ha hb⟩
      · exact ⟨_, _, (if_neg (by simpa using hab.symm)).trans (if_pos rfl), if_pos rfl,
          areEnds_swap (x := (u, u')) hS.symm hb ha⟩
      · exact absurd rfl hz
    · have h₁ : y.2 ∈ S.vertices := by
        have := mem_vertices_of_mem h.mem_faces (v := y.2) (by simp)
        rw [← mem_vertexFinset, vertexFinset_starEdge hab hw he, Finset.mem_insert] at this
        exact mem_vertexFinset.1 (this.resolve_left hyw)
      obtain rfl := eq_nil_of_isPiece (s := [y.1]) hl (by simp) h₁
      obtain ⟨s, hs⟩ := hy'
      obtain ⟨h₂, h₃, -⟩ : y'.1 = y.2 ∧ y'.2 = y.1 ∧ s = [] := by simpa using hs
      obtain rfl : y' = y.swap := Prod.ext h₂ h₃
      obtain ⟨h₄, h₅, h₆⟩ := (hold hy h₁).1 h
      have hyw' : y.1 ≠ w := fun e => hw (e ▸ hy)
      refine ⟨y, y.swap, starName_of_ne hyw' hyw h₅ h₆, starName_of_ne hyw hyw' ?_ ?_,
        areEnds_swap h₄ hy h₁⟩
      · exact fun e => h₆ (by rw [← Prod.swap_swap y, e]; rfl)
      · exact fun e => h₅ (by rw [← Prod.swap_swap y, e]; rfl)
  · rintro ⟨x, x', hx, hx', h⟩
    obtain ⟨rfl, hne⟩ := h.eq_swap subset_rfl
    obtain ⟨l, hl, ⟨t, rfl⟩, -⟩ := h
    have h := (List.isChain_cons_cons.1 hl.1).1
    rw [← starEnd_of_starName _ _ hx, ← starEnd_of_starName _ _ hx']
    have hx₁ := mem_vertices_of_mem h.mem_faces (v := x.1) (by simp)
    have hx₂ := mem_vertices_of_mem h.mem_faces (v := x.2) (by simp)
    have hba : (b, a) ≠ (a, b) := fun e => hab (congrArg Prod.snd e)
    by_cases h₁ : x = (a, b)
    · subst h₁
      obtain ⟨h₃, h₄⟩ := hnew h
      rw [starEnd, if_pos rfl, Prod.swap_prod_mk, starEnd, if_neg hba, if_pos rfl]
      exact ⟨[a, w, b], isPiece_triple h₃ h₄ hab ha hw hb, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    by_cases h₂ : x = (b, a)
    · subst h₂
      obtain ⟨h₃, h₄⟩ := hnew h.symm
      rw [Prod.swap_prod_mk, starEnd, if_neg hba, if_pos rfl, starEnd, if_pos rfl]
      exact ⟨[b, w, a], isPiece_triple h₄.symm h₃.symm hab.symm hb hw ha, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    have h₁' : x.swap ≠ (b, a) := fun e => h₁ (by rw [← Prod.swap_swap x, e]; rfl)
    have h₂' : x.swap ≠ (a, b) := fun e => h₂ (by rw [← Prod.swap_swap x, e]; rfl)
    rw [starEnd, if_neg h₁, if_neg h₂, starEnd, if_neg h₂', if_neg h₁']
    exact areEnds_swap ((hold hx₁ hx₂).2 ⟨h, h₁, h₂⟩) hx₁ hx₂

include hab he hw in
omit [LeftRigidCategory (regionProduct E I).carrier] in
/-- The walls still consist of pieces between the old vertices. -/
theorem exists_piece_starEdge {u t : ℕ} (h : IsWallEdge (S.starEdge a b w) u t) :
    ∃ l, IsPiece (S.starEdge a b w) S.vertices l ∧ [u, t] <:+: l := by
  have hv {v : ℕ} (hv : v ∈ (S.starEdge a b w).vertices) (hvw : v ≠ w) : v ∈ S.vertices := by
    rw [← mem_vertexFinset, vertexFinset_starEdge hab hw he, Finset.mem_insert] at hv
    exact mem_vertexFinset.1 (hv.resolve_left hvw)
  have key {u : ℕ} (h : IsWallEdge (S.starEdge a b w) u w) :
      ∃ t, IsPiece (S.starEdge a b w) S.vertices [u, w, t] := by
    obtain ⟨hu, hc⟩ := (isWallEdge_starEdge_iff hab he hw).1 h.symm
    have ha : a ∈ S.vertices := mem_vertices_of_mem he (by simp)
    have hb : b ∈ S.vertices := mem_vertices_of_mem he (by simp)
    rcases hu with rfl | rfl
    · exact ⟨b, isPiece_triple h ((isWallEdge_starEdge_iff hab he hw).2 ⟨.inr rfl, hc⟩) hab ha hw
        hb⟩
    · exact ⟨a, isPiece_triple h ((isWallEdge_starEdge_iff hab he hw).2 ⟨.inl rfl, hc⟩) hab.symm hb
        hw ha⟩
  by_cases ht : t = w
  · subst ht
    obtain ⟨s, hs⟩ := key h
    exact ⟨_, hs, ⟨[], [s], rfl⟩⟩
  by_cases hu : u = w
  · subst hu
    obtain ⟨s, hs⟩ := key h.symm
    exact ⟨_, isPiece_reverse hs, ⟨[s], [], rfl⟩⟩
  · exact ⟨_, isPiece_pair h (hv (mem_vertices_of_mem h.mem_faces (by simp)) hu)
      (hv (mem_vertices_of_mem h.mem_faces (by simp)) ht), List.infix_rfl⟩

variable (hθ : IsRibbon (regionProduct E I).twist)
  (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
  (hI : ∀ s (w : WallLabel P), S.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I)

include hab he hw hθ hS hI

/-- The old vertices have the same states before and after the edge is cut. -/
theorem exists_isStateSpace_starEdge {F : ℕ → WallHub P E I}
    (hF : ∀ v ∈ S.vertices, IsVertexHub (S.starEdge a b w) I v (F v)) :
    ∃ (M : (regionProduct E I).carrier) (X : Submodule k (𝟙_ _ ⟶ M)),
      IsStateSpace S I X ∧ IsStateSpace (S.starEdge a b w) I X := by
  have hS' : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have hU : (S.vertexFinset : Set ℕ) = S.vertices := S.finite_vertices.coe_toFinset
  have hF' (v : ℕ) (hv : v ∈ S.vertexFinset) := hF v (mem_vertexFinset.1 hv)
  have ha : a ∈ S.vertexFinset := subset_vertexFinset he (by simp)
  obtain ⟨H, hH⟩ :=
    exists_joinSteps_of_adjacent ⟨a, ha⟩ hF' fun O => exists_adjacent_starEdge hab hw hS
  obtain ⟨hn, hm⟩ := mem_ends_of_joinSteps hF' hH
  refine ⟨H.obj, _, ?_, isStateSpace_of_joinSteps (S := S.starEdge a b w) hθ hS' ?_ ?_ ⟨a, ha⟩ ?_ ?_
    hF' hH⟩
  · have hface {y : ℕ × ℕ} (hy : y ∈ H.ends) := ((hm y).1 hy).2.2
    refine ⟨fun v => (F v).rename (starName a b w) (starEnd a b w),
      H.rename (starName a b w) (starEnd a b w),
      fun v hv => (areRenamed_starName hab he hw hS' hv).isVertexHub starEnd_of_starName (hF v hv),
      Hub.joinSteps_rename starEnd_of_starName ?_ hH,
      Hub.nonempty_linearEquiv_rename k starEnd_of_starName ?_ ?_⟩
    · intro u hu v hv y hy hy'
      obtain ⟨rfl, hne, hy⟩ := ((hF' u hu).mem_ends.2 y).1 hy
      obtain ⟨rfl, -⟩ := ((hF' v hv).mem_ends.2 y.swap).1 hy'
      have hu : y.1 ∈ S.vertices := mem_vertexFinset.1 hu
      have hv : y.2 ∈ S.vertices := mem_vertexFinset.1 hv
      have h₁ : ¬ {a, b} ⊆ ({y.1, y.2} : Finset ℕ) := fun h => by
        rw [mem_faces, label_starEdge_of_mem hw hu hv, if_pos h] at hy
        exact absurd hy (by simp)
      have h₂ : y.1 ≠ w := fun e => hw (e ▸ hu)
      have h₃ : y.2 ≠ w := fun e => hw (e ▸ hv)
      have key {y : ℕ × ℕ} (h : ¬ {a, b} ⊆ ({y.1, y.2} : Finset ℕ)) : y ≠ (a, b) ∧ y ≠ (b, a) :=
        ⟨fun e => h (by simp [e]), fun e => h (by simp [e, Finset.pair_comm])⟩
      exact ⟨y, starName_of_ne h₂ h₃ (key h₁).1 (key h₁).2, starName_of_ne h₃ h₂
        (key (Finset.pair_comm y.1 y.2 ▸ h₁)).1 (key (Finset.pair_comm y.1 y.2 ▸ h₁)).2⟩
    · intro i x x' hx y hy h
      exact (label_of_starName hab he hw h (hface hy)).2 _ hx.1
    · intro i y hy y' hy'
      change _ ∧ AreEnds _ (S.vertexFinset : Set ℕ) y y' ↔ _
      rw [hU, areEnds_starEdge_iff hab he hw (mem_vertexFinset.1 ((hm y).1 hy).1)]
      constructor
      · rintro ⟨h, x, x', hx, hx', h'⟩
        exact ⟨x, x', hx, hx', (label_of_starName hab he hw hx (hface hy)).1 ▸ h, h'⟩
      · rintro ⟨x, x', hx, hx', h, h'⟩
        exact ⟨(label_of_starName hab he hw hx (hface hy)).1.trans h, x, x', hx, hx', h'⟩
  · intro s c h
    have h : starLabel S a b w s = some ⟨2, c⟩ := h
    unfold starLabel at h
    split_ifs at h
    exact hI _ _ h
  · exact (Finset.subset_insert w _).trans_eq (vertexFinset_starEdge hab hw he).symm
  · intro v x h
    have h : starLabel S a b w {v} = some ⟨1, x⟩ := h
    unfold starLabel starParent at h
    split_ifs at h with h₁ h₂
    · have h₃ := S.card_le h
      have h₄ := Finset.card_le_card (Finset.subset_union_right (s₁ := ({v} : Finset ℕ).erase w)
        (s₂ := {a, b}))
      rw [Finset.card_pair hab] at h₄
      exact absurd (h₃.trans' (Nat.add_le_add_right h₄ 1)) (by norm_num)
    · exact subset_vertexFinset (mem_faces.2 (by rw [h]; rfl)) (Finset.mem_singleton_self v)
  · rw [hU]
    exact fun _ _ => exists_piece_starEdge hab he hw

/-- The states of a sphere remain if an edge is cut. -/
theorem isStateSpace_starEdge_iff {X : Type v} [AddCommGroup X] [Module k X] :
    IsStateSpace (S.starEdge a b w) I X ↔ IsStateSpace S I X := by
  have hS' : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have hv {v : ℕ} (hv : v ∈ S.vertices) : v ∈ (S.starEdge a b w).vertices := by
    rw [← mem_vertexFinset, vertexFinset_starEdge hab hw he]
    exact Finset.mem_insert_of_mem (mem_vertexFinset.2 hv)
  constructor
  · intro hX
    obtain ⟨F, -, hF, -⟩ := id hX
    obtain ⟨_, X', h₁, h₂⟩ := exists_isStateSpace_starEdge hab he hw hθ hS hI fun v h => hF v (hv h)
    obtain ⟨e⟩ := hX.nonempty_linearEquiv hθ hS' h₂
    exact h₁.congr e
  · intro hX
    obtain ⟨F, -, hF, -⟩ := id hX
    have : Nonempty (WallHub P E I) := ⟨F 0⟩
    have hF' v (h : v ∈ S.vertices) : ∃ G, IsVertexHub (S.starEdge a b w) I v G :=
      let ⟨_, hl⟩ := exists_isStar hS' (hv h)
      (areRenamed_starName hab he hw hS' h).exists_isVertexHub hS hl (hF v h)
    choose! F' hF' using hF'
    obtain ⟨_, X', h₁, h₂⟩ := exists_isStateSpace_starEdge hab he hw hθ hS hI hF'
    obtain ⟨e⟩ := hX.nonempty_linearEquiv hθ hS h₁
    exact h₂.congr e

end Star

end FurtherNotions.RTDefect

end
