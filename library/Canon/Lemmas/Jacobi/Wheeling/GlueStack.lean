import Canon.Jacobi.StackDiagram
import Canon.Lemmas.Jacobi.GlueLinked
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.Wheeling.GlueSub

/-!
# Gluing an open diagram into one of two stacked diagrams

When all the legs of an open diagram `C` are glued to legs of the first of two stacked diagrams
`D` and `E`, the result is the diagram obtained by gluing `C` into `D`, followed by `E`; and the
same for the second diagram.
-/

namespace Jacobi

namespace Diagram

variable {V W U L M N : Type*}

section linked

/-- A chain of edges of a disjoint union that starts in the first summand stays there. -/
theorem Linked.of_sum_inl {G : Diagram V L} {K : Diagram U N} {a : V ⊕ L}
    {b : (V ⊕ U) ⊕ (L ⊕ N)} (h : (G.sum K).Linked (Sum.map Sum.inl Sum.inl a) b) :
    ∃ b', b = Sum.map Sum.inl Sum.inl b' ∧ G.Linked a b' := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl G a⟩
  | tail _ hbc ih =>
    obtain ⟨b', rfl, hb'⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hbc
    obtain ⟨x, rfl⟩ := (sumEquiv V U L N).surjective x
    rcases x with x | y
    · rw [vertexOf_sumEquiv_inl] at hx
      have hxb : vertexOf x = b' :=
        (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩) hx
      refine ⟨vertexOf (G.pair x), ?_, hb'.trans (hxb ▸ G.linked_pair x)⟩
      rw [sum_pair_inl, vertexOf_sumEquiv_inl]
    · rw [vertexOf_sumEquiv_inr] at hx
      rcases b' with v | l <;> rcases hv : vertexOf y with u | n <;> rw [hv] at hx <;>
        simp at hx

/-- A chain of edges of a disjoint union that starts in the second summand stays there. -/
theorem Linked.of_sum_inr {G : Diagram V L} {K : Diagram U N} {a : U ⊕ N}
    {b : (V ⊕ U) ⊕ (L ⊕ N)} (h : (G.sum K).Linked (Sum.map Sum.inr Sum.inr a) b) :
    ∃ b', b = Sum.map Sum.inr Sum.inr b' ∧ K.Linked a b' := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl K a⟩
  | tail _ hbc ih =>
    obtain ⟨b', rfl, hb'⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hbc
    obtain ⟨x, rfl⟩ := (sumEquiv V U L N).surjective x
    rcases x with x | y
    · rw [vertexOf_sumEquiv_inl] at hx
      rcases b' with v | l <;> rcases hv : vertexOf x with u | n <;> rw [hv] at hx <;>
        simp at hx
    · rw [vertexOf_sumEquiv_inr] at hx
      have hyb : vertexOf y = b' :=
        (Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩) hx
      refine ⟨vertexOf (K.pair y), ?_, hb'.trans (hyb ▸ K.linked_pair y)⟩
      rw [sum_pair_inr, vertexOf_sumEquiv_inr]

/-- Every trivalent vertex of a disjoint union is joined to a leg exactly when this holds in
both summands. -/
theorem forall_exists_linked_sum_iff (G : Diagram V L) (K : Diagram U N) :
    (∀ v : V ⊕ U, ∃ l : L ⊕ N, (G.sum K).Linked (Sum.inl v) (Sum.inr l)) ↔
      (∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l)) ∧
        ∀ u : U, ∃ n : N, K.Linked (Sum.inl u) (Sum.inr n) := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun u => ?_⟩
    · obtain ⟨l, hl⟩ := h (Sum.inl v)
      obtain ⟨b', hb', hlink⟩ := Linked.of_sum_inl (a := Sum.inl v) hl
      rcases b' with v' | l'
      · exact absurd hb' (by simp)
      · exact ⟨l', hlink⟩
    · obtain ⟨l, hl⟩ := h (Sum.inr u)
      obtain ⟨b', hb', hlink⟩ := Linked.of_sum_inr (a := Sum.inl u) hl
      rcases b' with u' | n'
      · exact absurd hb' (by simp)
      · exact ⟨n', hlink⟩
  · rintro ⟨h1, h2⟩ (v | u)
    · obtain ⟨l, hl⟩ := h1 v
      exact ⟨Sum.inl l, Linked.sum_inl K hl⟩
    · obtain ⟨n, hn⟩ := h2 u
      exact ⟨Sum.inr n, Linked.sum_inr G hn⟩

end linked

/-- A half-edge of the first of two graphs, seen in their disjoint union. -/
theorem sumEquiv_inl_eq_map (y : HalfEdge W M) :
    sumEquiv W U M N (Sum.inl y) = Sum.map (Prod.map Sum.inl id) Sum.inl y := by
  rcases y with ⟨w, i⟩ | m <;> rfl

/-- A half-edge of the second of two graphs, seen in their disjoint union. -/
theorem sumEquiv_inr_eq_map (y : HalfEdge U N) :
    sumEquiv W U M N (Sum.inr y) = Sum.map (Prod.map Sum.inr id) Sum.inr y := by
  rcases y with ⟨u, i⟩ | n <;> rfl

section left

variable [Fintype L] [DecidableEq M] [DecidableEq N] (φ : L ↪ M)

/-- The legs that are left after the legs of a graph are glued to legs of `H`, together with
the legs of a further graph `K`, are the legs that are left after the same gluing into the
disjoint union of `H` and `K`. -/
noncomputable def leftLegEquiv (N : Type*) [DecidableEq N] :
    {x : L ⊕ M // matching φ x = x} ⊕ N ≃
      {x : L ⊕ (M ⊕ N) // matching (φ.trans Function.Embedding.inl) x = x} :=
  Equiv.ofBijective
    (Sum.elim
      (fun x => ⟨Sum.map id Sum.inl x.1,
        (matching_trans_map Function.Embedding.inl φ x.1).trans (congrArg _ x.2)⟩)
      (fun n => ⟨Sum.inr (Sum.inr n),
        matching_trans_inr_of_not_range Function.Embedding.inl φ fun _ hm =>
          Sum.inl_ne_inr hm⟩))
    (by
      constructor
      · rintro (x | n) (x' | n') h
        · have h1 : Sum.map id (Sum.inl : M → M ⊕ N) x.1 = Sum.map id Sum.inl x'.1 :=
            congrArg Subtype.val h
          exact congrArg Sum.inl (Subtype.ext
            ((Function.injective_id.sumMap Sum.inl_injective) h1))
        · have h1 : Sum.map id (Sum.inl : M → M ⊕ N) x.1 = Sum.inr (Sum.inr n') :=
            congrArg Subtype.val h
          rw [← inr_freeLeg φ x] at h1
          exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
        · have h1 : Sum.inr (Sum.inr n) = Sum.map id (Sum.inl : M → M ⊕ N) x'.1 :=
            congrArg Subtype.val h
          rw [← inr_freeLeg φ x'] at h1
          exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
        · have h1 : (Sum.inr (Sum.inr n) : L ⊕ (M ⊕ N)) = Sum.inr (Sum.inr n') :=
            congrArg Subtype.val h
          exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h1))
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl, hz⟩ := (matching_eq_self_iff _ y).mp hy
        rcases z with m | n
        · have hm : matching φ (Sum.inr m) = Sum.inr m :=
            matching_inr_of_not_exists φ fun ⟨l, hl⟩ => hz ⟨l, congrArg Sum.inl hl⟩
          exact ⟨Sum.inl ⟨Sum.inr m, hm⟩, rfl⟩
        · exact ⟨Sum.inr n, rfl⟩)

/-- The legs left free by gluing into the first of two stacked lists of legs are the legs left
free in the first list, followed by the second list. -/
theorem filterMap_leftLeg [DecidableEq L] (lM : List M) (lN : List N) :
    (lM.map Sum.inl ++ lN.map Sum.inr).filterMap (fun l =>
        if hl : matching (φ.trans Function.Embedding.inl) (Sum.inr l) = Sum.inr l then
          some (⟨Sum.inr l, hl⟩ :
            {x : L ⊕ (M ⊕ N) // matching (φ.trans Function.Embedding.inl) x = x})
        else none)
      = ((lM.filterMap (fun l =>
          if hl : matching φ (Sum.inr l) = Sum.inr l then
            some (⟨Sum.inr l, hl⟩ : {x : L ⊕ M // matching φ x = x})
          else none)).map Sum.inl ++ lN.map Sum.inr).map (leftLegEquiv φ N) := by
  rw [List.filterMap_append, List.map_append, List.filterMap_map, List.filterMap_map,
    List.map_map, List.map_map, List.map_filterMap]
  congr 1
  · refine List.filterMap_congr fun d _ => ?_
    by_cases hd : matching φ (Sum.inr d) = Sum.inr d
    · have hd' : matching (φ.trans Function.Embedding.inl) (Sum.inr (Sum.inl d))
          = (Sum.inr (Sum.inl d) : L ⊕ (M ⊕ N)) :=
        (matching_trans_map Function.Embedding.inl φ (Sum.inr d)).trans (congrArg _ hd)
      simp only [Function.comp_apply, dif_pos hd, dif_pos hd', Option.map_some]
      rfl
    · have hd' : ¬ matching (φ.trans Function.Embedding.inl) (Sum.inr (Sum.inl d))
          = (Sum.inr (Sum.inl d) : L ⊕ (M ⊕ N)) := by
        intro hd'
        apply hd
        have h1 := (matching_trans_map Function.Embedding.inl φ (Sum.inr d)).symm.trans hd'
        exact (Function.injective_id.sumMap Sum.inl_injective) h1
      simp only [Function.comp_apply, dif_neg hd, dif_neg hd', Option.map_none]
  · rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun e _ => ?_
    have he : matching (φ.trans Function.Embedding.inl) (Sum.inr (Sum.inr e))
        = (Sum.inr (Sum.inr e) : L ⊕ (M ⊕ N)) :=
      matching_trans_inr_of_not_range Function.Embedding.inl φ fun _ hm => Sum.inl_ne_inr hm
    simp only [Function.comp_apply, dif_pos he]
    rfl

variable [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq L] [Fintype M] [Fintype N]
  [Finite V] [Finite W] [Finite U] (G : Diagram V L) (H : Diagram W M) (K : Diagram U N)

/-- Gluing the legs of `G` to legs of `H` inside the disjoint union of `H` and `K` gives the
disjoint union of `K` with the graph obtained by gluing `G` into `H`: the pairings agree. -/
theorem glue_sum_left_pair (hv : (G.sum H).GlueValid (matching φ))
    (hv' : (G.sum (H.sum K)).GlueValid (matching (φ.trans Function.Embedding.inl)))
    (x : HalfEdge ((V ⊕ W) ⊕ U) ({x : L ⊕ M // matching φ x = x} ⊕ N)) :
    ((G.sum (H.sum K)).glue (matching (φ.trans Function.Embedding.inl)) hv').pair
        (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V W U) (leftLegEquiv φ N) x)
      = TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V W U) (leftLegEquiv φ N)
        ((((G.sum H).glue (matching φ) hv).sum K).pair x) := by
  apply glueIncl_injective (matching (φ.trans Function.Embedding.inl))
  rw [glueIncl_glue_pair]
  have hpair : ∀ y, (H.sum K).pair (Sum.map (Prod.map Sum.inl id) Sum.inl y)
      = Sum.map (Prod.map Sum.inl id) Sum.inl (H.pair y) := fun y => by
    rw [← sumEquiv_inl_eq_map, sum_pair_inl, sumEquiv_inl_eq_map]
  obtain ⟨x, rfl⟩ := (sumEquiv (V ⊕ W) U {x : L ⊕ M // matching φ x = x} N).surjective x
  rcases x with x | z
  · have e : ∀ y : HalfEdge (V ⊕ W) {x : L ⊕ M // matching φ x = x},
        glueIncl (matching (φ.trans Function.Embedding.inl))
          (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V W U) (leftLegEquiv φ N)
            (sumEquiv (V ⊕ W) U {x : L ⊕ M // matching φ x = x} N (Sum.inl y)))
        = subIncl Sum.inl Sum.inl (glueIncl (matching φ) y) := by
      rintro (⟨v | w, i⟩ | l) <;> rfl
    rw [sum_pair_inl, e, e]
    exact (glueEnd_subIncl G H (H.sum K) Function.Embedding.inl Sum.inl_injective hpair φ
      (legMap_glueIncl _ _)).trans (congrArg _ (glueIncl_glue_pair _ hv _).symm)
  · have e : ∀ y : HalfEdge U N,
        glueIncl (matching (φ.trans Function.Embedding.inl))
          (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V W U) (leftLegEquiv φ N)
            (sumEquiv (V ⊕ W) U {x : L ⊕ M // matching φ x = x} N (Sum.inr y)))
        = sumEquiv V (W ⊕ U) L (M ⊕ N) (Sum.inr (sumEquiv W U M N (Sum.inr y))) := by
      rintro (⟨u, i⟩ | n) <;> rfl
    rw [sum_pair_inr, e, e]
    refine (glueEnd_sumEquiv_inr_of_fixed G (H.sum K) _ _ ?_).trans (by rw [sum_pair_inr])
    rw [sum_pair_inr]
    rcases K.pair z with ⟨u, i⟩ | n
    · rfl
    · exact congrArg Sum.inr (matching_trans_inr_of_not_range Function.Embedding.inl φ
        fun _ hm => Sum.inl_ne_inr hm)

/-- Gluing the legs of `G` to legs of `H` inside the disjoint union of `H` and `K` gives the
disjoint union of `K` with the graph obtained by gluing `G` into `H`. -/
theorem glue_sum_left (hv : (G.sum H).GlueValid (matching φ))
    (hv' : (G.sum (H.sum K)).GlueValid (matching (φ.trans Function.Embedding.inl))) :
    (G.sum (H.sum K)).glue (matching (φ.trans Function.Embedding.inl)) hv'
      = (((G.sum H).glue (matching φ) hv).sum K).map
        (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V W U) (leftLegEquiv φ N)) := by
  ext y
  obtain ⟨x, rfl⟩ :=
    (TangleDiagram.halfEdgeEquiv (Equiv.sumAssoc V W U) (leftLegEquiv φ N)).surjective y
  rw [glue_sum_left_pair φ G H K hv hv', map_pair_apply]

/-- After the legs of `G` are glued to legs of `H` inside the disjoint union of `H` and `K`,
every trivalent vertex is joined to a leg exactly when this holds after `G` is glued into `H`,
if every trivalent vertex of `K` is joined to a leg of `K`. -/
theorem forall_exists_linked_glue_sum_left_iff
    (hK : ∀ u : U, ∃ n : N, K.Linked (Sum.inl u) (Sum.inr n))
    (hv : (G.sum H).GlueValid (matching φ))
    (hv' : (G.sum (H.sum K)).GlueValid (matching (φ.trans Function.Embedding.inl))) :
    (∀ v : V ⊕ (W ⊕ U), ∃ l,
        ((G.sum (H.sum K)).glue (matching (φ.trans Function.Embedding.inl)) hv').Linked
          (Sum.inl v) (Sum.inr l)) ↔
      ∀ v : V ⊕ W, ∃ l, ((G.sum H).glue (matching φ) hv).Linked (Sum.inl v) (Sum.inr l) := by
  rw [glue_sum_left φ G H K hv hv', forall_exists_linked_map_iff,
    forall_exists_linked_sum_iff]
  exact and_iff_left hK

end left

section right

variable [Fintype L] [DecidableEq M] [DecidableEq N] (φ : L ↪ M)

/-- The legs of a graph `K`, together with the legs that are left after the legs of a graph are
glued to legs of `H`, are the legs that are left after the same gluing into the disjoint union
of `K` and `H`. -/
noncomputable def rightLegEquiv (N : Type*) [DecidableEq N] :
    N ⊕ {x : L ⊕ M // matching φ x = x} ≃
      {x : L ⊕ (N ⊕ M) // matching (φ.trans Function.Embedding.inr) x = x} :=
  Equiv.ofBijective
    (Sum.elim
      (fun n => ⟨Sum.inr (Sum.inl n),
        matching_trans_inr_of_not_range Function.Embedding.inr φ fun _ hm =>
          Sum.inr_ne_inl hm⟩)
      (fun x => ⟨Sum.map id Sum.inr x.1,
        (matching_trans_map Function.Embedding.inr φ x.1).trans (congrArg _ x.2)⟩))
    (by
      constructor
      · rintro (n | x) (n' | x') h
        · have h1 : (Sum.inr (Sum.inl n) : L ⊕ (N ⊕ M)) = Sum.inr (Sum.inl n') :=
            congrArg Subtype.val h
          exact congrArg Sum.inl (Sum.inl_injective (Sum.inr_injective h1))
        · have h1 : Sum.inr (Sum.inl n) = Sum.map id (Sum.inr : M → N ⊕ M) x'.1 :=
            congrArg Subtype.val h
          rw [← inr_freeLeg φ x'] at h1
          exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
        · have h1 : Sum.map id (Sum.inr : M → N ⊕ M) x.1 = Sum.inr (Sum.inl n') :=
            congrArg Subtype.val h
          rw [← inr_freeLeg φ x] at h1
          exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
        · have h1 : Sum.map id (Sum.inr : M → N ⊕ M) x.1 = Sum.map id Sum.inr x'.1 :=
            congrArg Subtype.val h
          exact congrArg Sum.inr (Subtype.ext
            ((Function.injective_id.sumMap Sum.inr_injective) h1))
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl, hz⟩ := (matching_eq_self_iff _ y).mp hy
        rcases z with n | m
        · exact ⟨Sum.inl n, rfl⟩
        · have hm : matching φ (Sum.inr m) = Sum.inr m :=
            matching_inr_of_not_exists φ fun ⟨l, hl⟩ => hz ⟨l, congrArg Sum.inr hl⟩
          exact ⟨Sum.inr ⟨Sum.inr m, hm⟩, rfl⟩)

/-- The legs left free by gluing into the second of two stacked lists of legs are the first
list, followed by the legs left free in the second list. -/
theorem filterMap_rightLeg [DecidableEq L] (lN : List N) (lM : List M) :
    (lN.map Sum.inl ++ lM.map Sum.inr).filterMap (fun l =>
        if hl : matching (φ.trans Function.Embedding.inr) (Sum.inr l) = Sum.inr l then
          some (⟨Sum.inr l, hl⟩ :
            {x : L ⊕ (N ⊕ M) // matching (φ.trans Function.Embedding.inr) x = x})
        else none)
      = (lN.map Sum.inl ++ (lM.filterMap (fun l =>
          if hl : matching φ (Sum.inr l) = Sum.inr l then
            some (⟨Sum.inr l, hl⟩ : {x : L ⊕ M // matching φ x = x})
          else none)).map Sum.inr).map (rightLegEquiv φ N) := by
  rw [List.filterMap_append, List.map_append, List.filterMap_map, List.filterMap_map,
    List.map_map, List.map_map, List.map_filterMap]
  congr 1
  · rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun e _ => ?_
    have he : matching (φ.trans Function.Embedding.inr) (Sum.inr (Sum.inl e))
        = (Sum.inr (Sum.inl e) : L ⊕ (N ⊕ M)) :=
      matching_trans_inr_of_not_range Function.Embedding.inr φ fun _ hm => Sum.inr_ne_inl hm
    simp only [Function.comp_apply, dif_pos he]
    rfl
  · refine List.filterMap_congr fun d _ => ?_
    by_cases hd : matching φ (Sum.inr d) = Sum.inr d
    · have hd' : matching (φ.trans Function.Embedding.inr) (Sum.inr (Sum.inr d))
          = (Sum.inr (Sum.inr d) : L ⊕ (N ⊕ M)) :=
        (matching_trans_map Function.Embedding.inr φ (Sum.inr d)).trans (congrArg _ hd)
      simp only [Function.comp_apply, dif_pos hd, dif_pos hd', Option.map_some]
      rfl
    · have hd' : ¬ matching (φ.trans Function.Embedding.inr) (Sum.inr (Sum.inr d))
          = (Sum.inr (Sum.inr d) : L ⊕ (N ⊕ M)) := by
        intro hd'
        apply hd
        have h1 := (matching_trans_map Function.Embedding.inr φ (Sum.inr d)).symm.trans hd'
        exact (Function.injective_id.sumMap Sum.inr_injective) h1
      simp only [Function.comp_apply, dif_neg hd, dif_neg hd', Option.map_none]

variable [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq L] [Fintype M] [Fintype N]
  [Finite V] [Finite W] [Finite U] (G : Diagram V L) (H : Diagram W M) (K : Diagram U N)

/-- The vertices of a graph `K` and of the disjoint union of two graphs, as the vertices of the
disjoint union of the first graph with the disjoint union of `K` and the second. -/
def rightVertexEquiv (V W U : Type*) : U ⊕ (V ⊕ W) ≃ V ⊕ (U ⊕ W) :=
  (Equiv.sumAssoc U V W).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm U V) (Equiv.refl W)).trans (Equiv.sumAssoc V U W))

/-- Gluing the legs of `G` to legs of `H` inside the disjoint union of `K` and `H` gives the
disjoint union of `K` with the graph obtained by gluing `G` into `H`: the pairings agree. -/
theorem glue_sum_right_pair (hv : (G.sum H).GlueValid (matching φ))
    (hv' : (G.sum (K.sum H)).GlueValid (matching (φ.trans Function.Embedding.inr)))
    (x : HalfEdge (U ⊕ (V ⊕ W)) (N ⊕ {x : L ⊕ M // matching φ x = x})) :
    ((G.sum (K.sum H)).glue (matching (φ.trans Function.Embedding.inr)) hv').pair
        (TangleDiagram.halfEdgeEquiv (rightVertexEquiv V W U) (rightLegEquiv φ N) x)
      = TangleDiagram.halfEdgeEquiv (rightVertexEquiv V W U) (rightLegEquiv φ N)
        ((K.sum ((G.sum H).glue (matching φ) hv)).pair x) := by
  apply glueIncl_injective (matching (φ.trans Function.Embedding.inr))
  rw [glueIncl_glue_pair]
  have hpair : ∀ y, (K.sum H).pair (Sum.map (Prod.map Sum.inr id) Sum.inr y)
      = Sum.map (Prod.map Sum.inr id) Sum.inr (H.pair y) := fun y => by
    rw [← sumEquiv_inr_eq_map, sum_pair_inr, sumEquiv_inr_eq_map]
  obtain ⟨x, rfl⟩ := (sumEquiv U (V ⊕ W) N {x : L ⊕ M // matching φ x = x}).surjective x
  rcases x with z | x
  · have e : ∀ y : HalfEdge U N,
        glueIncl (matching (φ.trans Function.Embedding.inr))
          (TangleDiagram.halfEdgeEquiv (rightVertexEquiv V W U) (rightLegEquiv φ N)
            (sumEquiv U (V ⊕ W) N {x : L ⊕ M // matching φ x = x} (Sum.inl y)))
        = sumEquiv V (U ⊕ W) L (N ⊕ M) (Sum.inr (sumEquiv U W N M (Sum.inl y))) := by
      rintro (⟨u, i⟩ | n) <;> rfl
    rw [sum_pair_inl, e, e]
    refine (glueEnd_sumEquiv_inr_of_fixed G (K.sum H) _ _ ?_).trans (by rw [sum_pair_inl])
    rw [sum_pair_inl]
    rcases K.pair z with ⟨u, i⟩ | n
    · rfl
    · exact congrArg Sum.inr (matching_trans_inr_of_not_range Function.Embedding.inr φ
        fun _ hm => Sum.inr_ne_inl hm)
  · have e : ∀ y : HalfEdge (V ⊕ W) {x : L ⊕ M // matching φ x = x},
        glueIncl (matching (φ.trans Function.Embedding.inr))
          (TangleDiagram.halfEdgeEquiv (rightVertexEquiv V W U) (rightLegEquiv φ N)
            (sumEquiv U (V ⊕ W) N {x : L ⊕ M // matching φ x = x} (Sum.inr y)))
        = subIncl Sum.inr Sum.inr (glueIncl (matching φ) y) := by
      rintro (⟨v | w, i⟩ | l) <;> rfl
    rw [sum_pair_inr, e, e]
    exact (glueEnd_subIncl G H (K.sum H) Function.Embedding.inr Sum.inr_injective hpair φ
      (legMap_glueIncl _ _)).trans (congrArg _ (glueIncl_glue_pair _ hv _).symm)

/-- Gluing the legs of `G` to legs of `H` inside the disjoint union of `K` and `H` gives the
disjoint union of `K` with the graph obtained by gluing `G` into `H`. -/
theorem glue_sum_right (hv : (G.sum H).GlueValid (matching φ))
    (hv' : (G.sum (K.sum H)).GlueValid (matching (φ.trans Function.Embedding.inr))) :
    (G.sum (K.sum H)).glue (matching (φ.trans Function.Embedding.inr)) hv'
      = (K.sum ((G.sum H).glue (matching φ) hv)).map
        (TangleDiagram.halfEdgeEquiv (rightVertexEquiv V W U) (rightLegEquiv φ N)) := by
  ext y
  obtain ⟨x, rfl⟩ :=
    (TangleDiagram.halfEdgeEquiv (rightVertexEquiv V W U) (rightLegEquiv φ N)).surjective y
  rw [glue_sum_right_pair φ G H K hv hv', map_pair_apply]

/-- After the legs of `G` are glued to legs of `H` inside the disjoint union of `K` and `H`,
every trivalent vertex is joined to a leg exactly when this holds after `G` is glued into `H`,
if every trivalent vertex of `K` is joined to a leg of `K`. -/
theorem forall_exists_linked_glue_sum_right_iff
    (hK : ∀ u : U, ∃ n : N, K.Linked (Sum.inl u) (Sum.inr n))
    (hv : (G.sum H).GlueValid (matching φ))
    (hv' : (G.sum (K.sum H)).GlueValid (matching (φ.trans Function.Embedding.inr))) :
    (∀ v : V ⊕ (U ⊕ W), ∃ l,
        ((G.sum (K.sum H)).glue (matching (φ.trans Function.Embedding.inr)) hv').Linked
          (Sum.inl v) (Sum.inr l)) ↔
      ∀ v : V ⊕ W, ∃ l, ((G.sum H).glue (matching φ) hv).Linked (Sum.inl v) (Sum.inr l) := by
  rw [glue_sum_right φ G H K hv hv', forall_exists_linked_map_iff,
    forall_exists_linked_sum_iff]
  exact and_iff_right hK

end right

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type} (C : TangleDiagram Unit) (D E : TangleDiagram S)

section left

variable (φ : C.L ↪ D.L)

/-- An open diagram can be glued to legs of the first of two stacked diagrams exactly when it
can be glued into the first diagram alone. -/
theorem glueAdmissible_stack_left_iff :
    C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inl) ↔ C.GlueAdmissible D φ := by
  have hpair : ∀ y, (D.graph.sum E.graph).pair (Sum.map (Prod.map Sum.inl id) Sum.inl y)
      = Sum.map (Prod.map Sum.inl id) Sum.inl (D.graph.pair y) := fun y => by
    rw [← sumEquiv_inl_eq_map, sum_pair_inl, sumEquiv_inl_eq_map]
  have hv : (C.graph.sum D.graph).GlueValid (matching φ) := glueValid_matching C D φ
  have hv' : (C.graph.sum (D.graph.sum E.graph)).GlueValid
      (matching (φ.trans Function.Embedding.inl)) :=
    glueValid_of_involutive _ (matching_matching _)
  have hp := glueProper_sub_iff C.graph D.graph (D.graph.sum E.graph) Function.Embedding.inl
    Sum.inl_injective hpair φ
  have hl := forall_exists_linked_glue_sum_left_iff φ C.graph D.graph E.graph E.linked_leg hv hv'
  constructor
  · rintro ⟨_, hpr, hlink⟩
    exact ⟨hv, hp.mp hpr, hl.mp hlink⟩
  · rintro ⟨_, hpr, hlink⟩
    exact ⟨hv', hp.mpr hpr, hl.mpr hlink⟩

/-- Gluing an open diagram to legs of the first of two stacked diagrams gives the diagram
obtained by gluing it into the first diagram, followed by the second. -/
theorem iso_glueInto_stack_left (κ : S → SiteKind) (h' : C.GlueAdmissible D φ)
    (h : C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inl)) :
    Iso κ ((C.glueInto D φ h').stack E)
      (C.glueInto (D.stack E) (φ.trans Function.Embedding.inl) h) := by
  refine ⟨Equiv.sumAssoc C.V D.V E.V, leftLegEquiv φ E.L,
    glue_sum_left φ C.graph D.graph E.graph h'.fst h.fst, fun s => ?_⟩
  exact SiteKind.SameLegs.of_eq _ (filterMap_leftLeg φ (D.legs s) (E.legs s))

end left

section right

variable (φ : C.L ↪ E.L)

/-- An open diagram can be glued to legs of the second of two stacked diagrams exactly when it
can be glued into the second diagram alone. -/
theorem glueAdmissible_stack_right_iff :
    C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inr) ↔ C.GlueAdmissible E φ := by
  have hpair : ∀ y, (D.graph.sum E.graph).pair (Sum.map (Prod.map Sum.inr id) Sum.inr y)
      = Sum.map (Prod.map Sum.inr id) Sum.inr (E.graph.pair y) := fun y => by
    rw [← sumEquiv_inr_eq_map, sum_pair_inr, sumEquiv_inr_eq_map]
  have hv : (C.graph.sum E.graph).GlueValid (matching φ) := glueValid_matching C E φ
  have hv' : (C.graph.sum (D.graph.sum E.graph)).GlueValid
      (matching (φ.trans Function.Embedding.inr)) :=
    glueValid_of_involutive _ (matching_matching _)
  have hp := glueProper_sub_iff C.graph E.graph (D.graph.sum E.graph) Function.Embedding.inr
    Sum.inr_injective hpair φ
  have hl := forall_exists_linked_glue_sum_right_iff φ C.graph E.graph D.graph D.linked_leg hv hv'
  constructor
  · rintro ⟨_, hpr, hlink⟩
    exact ⟨hv, hp.mp hpr, hl.mp hlink⟩
  · rintro ⟨_, hpr, hlink⟩
    exact ⟨hv', hp.mpr hpr, hl.mpr hlink⟩

/-- Gluing an open diagram to legs of the second of two stacked diagrams gives the first
diagram, followed by the diagram obtained by gluing it into the second. -/
theorem iso_glueInto_stack_right (κ : S → SiteKind) (h' : C.GlueAdmissible E φ)
    (h : C.GlueAdmissible (D.stack E) (φ.trans Function.Embedding.inr)) :
    Iso κ (D.stack (C.glueInto E φ h'))
      (C.glueInto (D.stack E) (φ.trans Function.Embedding.inr) h) := by
  refine ⟨rightVertexEquiv C.V E.V D.V, rightLegEquiv φ D.L,
    glue_sum_right φ C.graph E.graph D.graph h'.fst h.fst, fun s => ?_⟩
  exact SiteKind.SameLegs.of_eq _ (filterMap_rightLeg φ (D.legs s) (E.legs s))

end right

end TangleDiagram

end Jacobi
