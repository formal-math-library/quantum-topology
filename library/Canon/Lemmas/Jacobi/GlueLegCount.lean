import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Jacobi.Contract

/-!
# Counting the legs of glued graphs

When every leg of a first graph is glued to a leg of a second one, along an injection `φ`, the
legs that remain are the legs of the second graph outside the image of `φ`. A graph in which
every leg sits on a trivalent vertex, that is, a graph without struts, has at most three legs
for each trivalent vertex; this property is kept by renamings and by disjoint unions, and no
circle arises when such a graph is glued into another graph.
-/

namespace Jacobi

namespace Diagram

variable {V W L M V' L' : Type*}

/-- The legs that remain after gluing along `φ`, together with the legs of the first graph, are
as many as the legs of the second graph. -/
theorem card_matching_fixed [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]
    (φ : L ↪ M) :
    Fintype.card {x : L ⊕ M // matching φ x = x} + Fintype.card L = Fintype.card M := by
  classical
  have e : {x : L ⊕ M // matching φ x = x} ≃ {y : M // ¬ ∃ l, φ l = y} :=
    { toFun := fun x => ⟨(Sum.elim (fun l => φ l) id x.1), by
        obtain ⟨y, hy, hy'⟩ := (matching_eq_self_iff φ x.1).mp x.2
        rw [hy]
        exact hy'⟩
      invFun := fun y => ⟨Sum.inr y.1, matching_inr_of_not_exists φ y.2⟩
      left_inv := fun x => by
        obtain ⟨y, hy, hy'⟩ := (matching_eq_self_iff φ x.1).mp x.2
        apply Subtype.ext
        change Sum.inr (Sum.elim (fun l => φ l) id x.1) = x.1
        rw [hy]
        rfl
      right_inv := fun y => rfl }
  have e' : L ≃ {y : M // ∃ l, φ l = y} :=
    Equiv.ofBijective (fun l => ⟨φ l, l, rfl⟩)
      ⟨fun a b hab => φ.injective (congrArg Subtype.val hab), fun y => by
        obtain ⟨l, hl⟩ := y.2
        exact ⟨l, Subtype.ext hl⟩⟩
  rw [Fintype.card_congr e, Fintype.card_congr e', Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun y : M => ∃ l, φ l = y)
  omega

/-- The number of vertices of a glued graph: when a graph with `2 * m` vertices is glued along
`φ` into a graph with `2 * j` vertices, the result has `2 * n` vertices, where `n` and the
number of legs of the first graph add up to `m + j`. -/
theorem card_glue_sum [Fintype V] [Fintype W] [Fintype L] [Fintype M] [DecidableEq L]
    [DecidableEq M] {m j n : ℕ} (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hj : Fintype.card W + Fintype.card M = 2 * j) (hn : n + Fintype.card L = m + j)
    (φ : L ↪ M) :
    Fintype.card (V ⊕ W) + Fintype.card {x : L ⊕ M // matching φ x = x} = 2 * n := by
  have h := card_matching_fixed φ
  rw [Fintype.card_sum]
  omega

/-- A graph in which every leg sits on a trivalent vertex has at most three legs for each
trivalent vertex. -/
theorem LegsOnVertices.card_le [Fintype V] [Fintype L] {D : Diagram V L}
    (hD : D.LegsOnVertices) : Fintype.card L ≤ 3 * Fintype.card V := by
  classical
  choose f hf using hD
  have hinj : Function.Injective f := by
    intro a b hab
    have h : D.pair (Sum.inr a) = D.pair (Sum.inr b) := by rw [hf a, hf b, hab]
    exact Sum.inr_injective (D.pair.injective h)
  have h := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_prod, Fintype.card_fin, mul_comm] at h

/-- Renaming the trivalent vertices and the legs keeps every leg on a trivalent vertex. -/
theorem LegsOnVertices.rename {D : Diagram V L} (hD : D.LegsOnVertices) (f : V ≃ V')
    (g : L ≃ L') : ((D.relabel f).relabelLegs g).LegsOnVertices := by
  intro l
  obtain ⟨p, hp⟩ := hD (g.symm l)
  refine ⟨(f p.1, p.2), ?_⟩
  rw [relabelLegs_relabel_eq_map]
  have h := map_pair_apply (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) D
    (Sum.inr (g.symm l))
  rw [hp] at h
  have he : Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g (Sum.inr (g.symm l)) =
      (Sum.inr l : HalfEdge V' L') := by
    simp
  rw [he] at h
  exact h

/-- In a disjoint union of two graphs in which every leg sits on a trivalent vertex, every leg
sits on a trivalent vertex. -/
theorem LegsOnVertices.sum {D : Diagram V L} {E : Diagram W M} (hD : D.LegsOnVertices)
    (hE : E.LegsOnVertices) : (D.sum E).LegsOnVertices := by
  rintro (l | l)
  · obtain ⟨p, hp⟩ := hD l
    refine ⟨(Sum.inl p.1, p.2), ?_⟩
    have h := sum_pair_inl D E (Sum.inr l)
    rw [hp] at h
    exact h
  · obtain ⟨p, hp⟩ := hE l
    refine ⟨(Sum.inr p.1, p.2), ?_⟩
    have h := sum_pair_inr D E (Sum.inr l)
    rw [hp] at h
    exact h

section empty

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] [Fintype L] [Fintype M]
  [IsEmpty L]

omit [DecidableEq L] [Fintype M] in
/-- Nothing is glued when the first graph has no legs: no leg of the second is moved. -/
theorem matching_inr_of_isEmpty (φ : L ↪ M) (l : M) : matching φ (Sum.inr l) = Sum.inr l :=
  matching_inr_of_not_exists φ fun ⟨c, _⟩ => isEmptyElim c

omit [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype M] in
/-- Nothing is glued when the first graph has no legs: no half-edge is moved. -/
theorem legMap_matching_of_isEmpty (φ : L ↪ M) (x : HalfEdge (V ⊕ W) (L ⊕ M)) :
    legMap (matching φ) x = x := by
  rcases x with a | c | l
  · rfl
  · exact isEmptyElim c
  · exact congrArg Sum.inr (matching_inr_of_isEmpty φ l)

/-- The legs of the second graph as the legs that remain when a graph without legs is glued
in. -/
def fixedEquivOfIsEmpty (φ : L ↪ M) : M ≃ {x : L ⊕ M // matching φ x = x} where
  toFun l := ⟨Sum.inr l, matching_inr_of_isEmpty φ l⟩
  invFun x := Sum.elim (fun c => isEmptyElim c) id x.1
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨c | l, hx⟩ := x
    · exact (IsEmpty.false c).elim
    · rfl

/-- Gluing the graph without vertices and legs into a graph gives the graph back, with its
vertices and legs renamed. -/
theorem glue_sum_of_isEmpty [IsEmpty V] (C : Diagram V L) (D : Diagram W M) (φ : L ↪ M)
    (h : (C.sum D).GlueValid (matching φ)) :
    (C.sum D).glue (matching φ) h =
      D.map (Equiv.sumCongr (Equiv.prodCongr (Equiv.emptySum V W).symm (Equiv.refl (Fin 3)))
        (fixedEquivOfIsEmpty φ)) := by
  have e : ∀ y : HalfEdge W M,
      glueIncl (matching φ)
        (Equiv.sumCongr (Equiv.prodCongr (Equiv.emptySum V W).symm (Equiv.refl (Fin 3)))
          (fixedEquivOfIsEmpty φ) y)
      = sumEquiv V W L M (Sum.inr y) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  ext x
  obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr (Equiv.emptySum V W).symm
    (Equiv.refl (Fin 3))) (fixedEquivOfIsEmpty φ)).surjective x
  rw [map_pair_apply]
  apply glueIncl_injective (matching φ)
  rw [glueIncl_glue_pair, glueEnd, chase_of_fixed _ _ _ (legMap_matching_of_isEmpty φ _), e, e,
    sum_pair_inr]

end empty

section proper

variable {V W L M : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]
  [Fintype L] [Fintype M]

omit [Fintype M] in
/-- A chain that arrives at a leg of a graph in which every leg sits on a trivalent vertex ends
at that vertex. -/
theorem chase_sum_pair_inl {C : Diagram V L} (hC : C.LegsOnVertices) (D : Diagram W M)
    (φ : L ↪ M) (c : L) (n : ℕ) :
    legMap (matching φ) ((C.sum D).chase (matching φ) n ((C.sum D).pair (Sum.inr (Sum.inl c)))) =
      (C.sum D).chase (matching φ) n ((C.sum D).pair (Sum.inr (Sum.inl c))) := by
  obtain ⟨p, hp⟩ := hC c
  have h : (C.sum D).pair (Sum.inr (Sum.inl c)) = Sum.inl (Sum.inl p.1, p.2) := by
    have h' := sum_pair_inl C D (Sum.inr c)
    rw [hp] at h'
    exact h'
  rw [h, chase_of_fixed _ _ _ (legMap_inl _ _), legMap_inl]

omit [Fintype M] in
/-- The chain from a leg of the second graph ends after at most one glued edge. -/
theorem chase_sum_inr {C : Diagram V L} (hC : C.LegsOnVertices) (D : Diagram W M)
    (φ : L ↪ M) (y : M) (n : ℕ) :
    legMap (matching φ) ((C.sum D).chase (matching φ) (n + 1) (Sum.inr (Sum.inr y))) =
      (C.sum D).chase (matching φ) (n + 1) (Sum.inr (Sum.inr y)) := by
  by_cases hy : ∃ c, φ c = y
  · obtain ⟨c, rfl⟩ := hy
    have hne : legMap (matching φ) (Sum.inr (Sum.inr (φ c)) : HalfEdge (V ⊕ W) (L ⊕ M)) ≠
        Sum.inr (Sum.inr (φ c)) := by
      rw [legMap_inr, matching_inr_apply]
      simp
    rw [chase_succ_of_ne _ _ _ hne, legMap_inr, matching_inr_apply]
    exact chase_sum_pair_inl hC D φ c n
  · have hfix : legMap (matching φ) (Sum.inr (Sum.inr y) : HalfEdge (V ⊕ W) (L ⊕ M)) =
        Sum.inr (Sum.inr y) := by
      rw [legMap_inr, matching_inr_of_not_exists φ hy]
    rw [chase_of_fixed _ _ _ hfix, hfix]

/-- No circle arises when a graph in which every leg sits on a trivalent vertex, that is, a
graph without struts, is glued into a graph. -/
theorem glueProper_sum_matching {C : Diagram V L} (hC : C.LegsOnVertices) (D : Diagram W M)
    (φ : L ↪ M) : (C.sum D).GlueProper (matching φ) := by
  rintro (c | y)
  · have hcard : 2 ≤ Fintype.card (L ⊕ M) := by
      rw [Fintype.card_sum]
      have h1 : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨c⟩
      have h2 : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨φ c⟩
      omega
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card (L ⊕ M) = n + 2 := ⟨_, (Nat.sub_add_cancel hcard).symm⟩
    have hne : legMap (matching φ) (Sum.inr (Sum.inl c) : HalfEdge (V ⊕ W) (L ⊕ M)) ≠
        Sum.inr (Sum.inl c) := by
      rw [legMap_inr, matching_inl]
      simp
    rw [hn, chase_succ_of_ne _ _ _ hne, legMap_inr, matching_inl]
    have h := sum_pair_inr C D (Sum.inr (φ c))
    rw [sumEquiv_inr_inr] at h
    rw [h]
    rcases D.pair (Sum.inr (φ c)) with ⟨w, i⟩ | y'
    · rw [sumEquiv_inr_inl, chase_of_fixed _ _ _ (legMap_inl _ _), legMap_inl]
    · exact chase_sum_inr hC D φ y' n
  · have hcard : 1 ≤ Fintype.card (L ⊕ M) := by
      rw [Fintype.card_sum]
      have h2 : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨y⟩
      omega
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card (L ⊕ M) = n + 1 := ⟨_, (Nat.sub_add_cancel hcard).symm⟩
    rw [hn]
    exact chase_sum_inr hC D φ y n

/-- When no circle arises in a gluing, the number of circles is zero. -/
theorem glueLoops_eq_zero_of_glueProper {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    {D : Diagram V L} {m : L → L} (h : D.GlueProper m) : D.glueLoops m = 0 := by
  unfold glueLoops
  rw [Finset.filter_false_of_mem fun l _ hl => hl (h l), Finset.image_empty, Finset.card_empty]

end proper

/-- There is only one graph without vertices and legs. -/
theorem eq_of_isEmpty [IsEmpty V] [IsEmpty L] (D E : Diagram V L) : D = E :=
  Diagram.ext fun x => by
    rcases x with ⟨v, _⟩ | l <;> [exact isEmptyElim v; exact isEmptyElim l]

end Diagram

end Jacobi
