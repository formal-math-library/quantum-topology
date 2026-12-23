/-
A diagram inserted as a block of neighbouring legs into another.
-/
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A diagram inserted as a block of neighbouring legs

A diagram put on the circle so that its legs follow one another, into a gap of a second one, has
as class the product of the two classes.  The diagrams with a given component whose legs follow
one another from a given one are exactly these, once for each pair of diagrams.

## Main definitions

* `Jacobi.Invariance.insertBlock`: the inserted diagram.
* `Jacobi.Invariance.IsComponent`: the vertex sets of components.
* `Jacobi.Invariance.blockSet`: vertices and a block of legs.

## Main results

* `Jacobi.Invariance.closedClass_insertBlock`: the class is the product.
* `Jacobi.Invariance.sum_blocks`: the count of the diagrams with a component on a block of legs.
* `Jacobi.Invariance.sum_rotateLegs`: averaging over the gaps.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Invariance

open Diagram TangleDiagram

variable {t s t₁ t₂ k s₂ : ℕ}

instance : Finite (Diagram (Fin t) (Fin s)) :=
  Finite.of_injective Diagram.pair fun _ _ h => Diagram.ext (Equiv.congr_fun h)

/-- The named diagrams without small loop. -/
def loopFree (t s : ℕ) : Finset (Diagram (Fin t) (Fin s)) :=
  (Set.toFinite {D : Diagram (Fin t) (Fin s) | D.IsLoopFree}).toFinset

@[simp]
theorem mem_loopFree {D : Diagram (Fin t) (Fin s)} : D ∈ loopFree t s ↔ D.IsLoopFree :=
  Set.Finite.mem_toFinset _

open Classical in
/-- The connected named diagrams without small loop. -/
def connectedLoopFree (t s : ℕ) : Finset (Diagram (Fin t) (Fin s)) :=
  (loopFree t s).filter Diagram.Connected

/-- A sum over the diagrams without small loop. -/
theorem finsum_mem_isLoopFree {M : Type*} [AddCommMonoid M] (F : Diagram (Fin t) (Fin s) → M) :
    ∑ᶠ D ∈ {D : Diagram (Fin t) (Fin s) | D.IsLoopFree}, F D = ∑ D ∈ loopFree t s, F D :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- The number of the vertices of a diagram is even. -/
theorem even_card_vertices (D : Diagram (Fin t) (Fin s)) : Even (t + s) := by
  have hT := isEdgeDirection_edgeTails D
  have hcompl : D.edgeTailsᶜ = D.edgeTails.map D.pair.toEmbedding := by
    ext h
    simp only [Finset.mem_compl, Finset.mem_map_equiv, Diagram.pair_symm]
    rw [hT (D.pair h), D.pair_pair]
  have h := Finset.card_add_card_compl D.edgeTails
  rw [hcompl, Finset.card_map, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at h
  rw [Nat.even_iff]
  omega

section Sum

variable {V W L M : Type*} {D : Diagram V L} {E : Diagram W M}

/-- The vertices linked to one of the first summand are in it, and linked there. -/
theorem exists_of_linked_sum_inl {a : V ⊕ L} {p : (V ⊕ W) ⊕ (L ⊕ M)}
    (h : (D.sum E).Linked (Sum.map Sum.inl Sum.inl a) p) :
    ∃ b, p = Sum.map Sum.inl Sum.inl b ∧ D.Linked a b := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl D a⟩
  | tail _ hadj ih =>
    obtain ⟨b, rfl, hab⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hadj
    obtain ⟨y | y, rfl⟩ := (sumEquiv V W L M).surjective x
    · rw [vertexOf_sumEquiv_inl] at hx
      refine ⟨vertexOf (D.pair y), by rw [sum_pair_inl, vertexOf_sumEquiv_inl],
        hab.trans ?_⟩
      rw [← (Function.Injective.sumMap Sum.inl_injective Sum.inl_injective) hx]
      exact D.linked_pair y
    · rw [vertexOf_sumEquiv_inr] at hx
      rcases b with b | b <;> rcases y with ⟨w, i⟩ | m <;> simp [vertexOf] at hx

/-- The vertices linked to one of the second summand are in it, and linked there. -/
theorem exists_of_linked_sum_inr {a : W ⊕ M} {p : (V ⊕ W) ⊕ (L ⊕ M)}
    (h : (D.sum E).Linked (Sum.map Sum.inr Sum.inr a) p) :
    ∃ b, p = Sum.map Sum.inr Sum.inr b ∧ E.Linked a b := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl E a⟩
  | tail _ hadj ih =>
    obtain ⟨b, rfl, hab⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hadj
    obtain ⟨y | y, rfl⟩ := (sumEquiv V W L M).surjective x
    · rw [vertexOf_sumEquiv_inl] at hx
      rcases b with b | b <;> rcases y with ⟨w, i⟩ | m <;> simp [vertexOf] at hx
    · rw [vertexOf_sumEquiv_inr] at hx
      refine ⟨vertexOf (E.pair y), by rw [sum_pair_inr, vertexOf_sumEquiv_inr],
        hab.trans ?_⟩
      rw [← (Function.Injective.sumMap Sum.inr_injective Sum.inr_injective) hx]
      exact E.linked_pair y

/-- A disjoint union has a leg in every component exactly when both parts do. -/
theorem isLegLinked_sum_iff : (D.sum E).IsLegLinked ↔ D.IsLegLinked ∧ E.IsLegLinked := by
  refine ⟨fun h => ⟨fun v => ?_, fun v => ?_⟩, fun h v => ?_⟩
  · obtain ⟨l, hl⟩ := h (Sum.inl v)
    obtain ⟨b, hb, hvb⟩ := exists_of_linked_sum_inl (a := Sum.inl v) hl
    rcases b with b | b <;> simp at hb
    exact ⟨b, hvb⟩
  · obtain ⟨l, hl⟩ := h (Sum.inr v)
    obtain ⟨b, hb, hvb⟩ := exists_of_linked_sum_inr (a := Sum.inl v) hl
    rcases b with b | b <;> simp at hb
    exact ⟨b, hvb⟩
  · rcases v with v | v
    · obtain ⟨l, hl⟩ := h.1 v
      exact ⟨Sum.inl l, hl.sum_inl E⟩
    · obtain ⟨l, hl⟩ := h.2 v
      exact ⟨Sum.inr l, hl.sum_inr D⟩

/-- A disjoint union has no small loop exactly when neither part has one. -/
theorem isLoopFree_sum_iff : (D.sum E).IsLoopFree ↔ D.IsLoopFree ∧ E.IsLoopFree := by
  unfold IsLoopFree
  rw [← (sumEquiv V W L M).forall_congr_right, Sum.forall]
  refine and_congr (forall_congr' fun y => ?_) (forall_congr' fun y => ?_)
  · rw [sum_pair_inl, vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl]
    exact not_congr (Function.Injective.sumMap Sum.inl_injective Sum.inl_injective).eq_iff
  · rw [sum_pair_inr, vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr]
    exact not_congr (Function.Injective.sumMap Sum.inr_injective Sum.inr_injective).eq_iff

end Sum

/-- A diagram next to another, in the names given by two bijections. -/
def insertBlock (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)
    (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂)) : Diagram (Fin t) (Fin s) :=
  (D₁.sum D₂).map (halfEdgeEquiv e b)

theorem isLoopFree_insertBlock (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)
    {D₁ : Diagram (Fin t₁) (Fin k)} {D₂ : Diagram (Fin t₂) (Fin s₂)} :
    (insertBlock e b D₁ D₂).IsLoopFree ↔ D₁.IsLoopFree ∧ D₂.IsLoopFree :=
  (isLoopFree_rename_iff e b _).trans isLoopFree_sum_iff

/-- The legs `j, j + 1, …` from a given one on, the first `k` and the rest. -/
def blockEquiv (j : Fin s) (h : k + s₂ = s) : Fin k ⊕ Fin s₂ ≃ Fin s :=
  finSumFinEquiv.trans ((finCongr h).trans (finCycle j))

/-- The vertices `A` and the `k` legs from `j` on. -/
def blockSet (A : Finset (Fin t)) (j : Fin s) (k : ℕ) : Finset (Fin t ⊕ Fin s) :=
  A.disjSum (Finset.univ.filter fun l => ((l - j : Fin s) : ℕ) < k)

/-- A set of vertices of one component that contains all of it. -/
def IsComponent {V L : Type*} (D : Diagram V L) (S : Finset (V ⊕ L)) : Prop :=
  (∀ h, vertexOf h ∈ S → vertexOf (D.pair h) ∈ S) ∧ S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, D.Linked a b

/-- The first legs of a block are those within the block. -/
theorem blockEquiv_sub_lt_iff (j : Fin s) (h : k + s₂ = s) (x : Fin k ⊕ Fin s₂) :
    ((blockEquiv j h x - j : Fin s) : ℕ) < k ↔ x.isLeft := by
  have := NeZero.of_pos j.pos
  rcases x with i | i <;> simp [blockEquiv]

/-- Which vertices of an inserted diagram are in the block. -/
theorem mem_blockSet_iff (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s) (h : k + s₂ = s)
    (x : (Fin t₁ ⊕ Fin t₂) ⊕ (Fin k ⊕ Fin s₂)) :
    Sum.map e (blockEquiv j h) x ∈
        blockSet (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j k ↔
      ∃ a, x = Sum.map Sum.inl Sum.inl a := by
  rcases x with (v | v) | (l | l)
  · simp [blockSet]
  · simp [blockSet]
  · simp [blockSet, blockEquiv_sub_lt_iff]
  · simp [blockSet, blockEquiv_sub_lt_iff]

/-- The legs from `j` on are in the cyclic order. -/
theorem isRotated_map_finCycle (j : Fin s) :
    ((List.finRange s).map (finCycle j)).IsRotated (List.finRange s) := by
  refine List.IsRotated.symm ⟨j, List.ext_getElem (by simp) fun i hi _ => ?_⟩
  rw [List.getElem_rotate, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
  ext
  simp [Fin.val_add]

/-- The legs of a block followed by the others are in the cyclic order. -/
theorem isRotated_blockEquiv (j : Fin s) (h : k + s₂ = s) :
    (((List.finRange k).map Sum.inl ++ (List.finRange s₂).map Sum.inr).map
      (blockEquiv j h)).IsRotated (List.finRange s) := by
  have e : ((List.finRange k).map Sum.inl ++ (List.finRange s₂).map Sum.inr).map
      (finSumFinEquiv.trans (finCongr h)) = List.finRange s := by
    refine List.ext_getElem (by simp [h]) fun i hi _ => ?_
    rw [List.getElem_map, List.getElem_finRange]
    rcases lt_or_ge i k with hik | hik
    · rw [List.getElem_append_left (by simpa using hik)]
      ext
      simp
    · rw [List.getElem_append_right (by simpa using hik)]
      ext
      simp
      omega
  have : blockEquiv j h = (finSumFinEquiv.trans (finCongr h)).trans (finCycle j) := rfl
  rw [this, Equiv.coe_trans, ← List.map_map, e]
  exact isRotated_map_finCycle j

/-- The class of an inserted diagram is the product of the classes. -/
theorem closedClass_insertBlock (K : Type*) [Field K] [CharZero K]
    (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)
    (hb : (((List.finRange k).map Sum.inl ++ (List.finRange s₂).map Sum.inr).map b).IsRotated
      (List.finRange s)) (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂)) :
    (insertBlock e b D₁ D₂).closedClass K = D₁.closedClass K * D₂.closedClass K := by
  by_cases h : D₁.IsLegLinked ∧ D₂.IsLegLinked
  · rw [closedClass, closedClass, closedClass, dif_pos h.1, dif_pos h.2,
      dif_pos (show (insertBlock e b D₁ D₂).IsLegLinked from
        isLegLinked_rename e b (isLegLinked_sum_iff.2 h)), ClosedSpace.of_mul_of]
    refine TangleSpace.of_iso ⟨e, b, rfl, fun _ => ?_⟩
    simp only [unionAt, toTangleDiagram, if_true]
    exact hb.symm
  · have h' : ¬(insertBlock e b D₁ D₂).IsLegLinked := fun h' => h (isLegLinked_sum_iff.1 (by
      have h'' := isLegLinked_rename e.symm b.symm h'
      rwa [insertBlock, map_map, show (halfEdgeEquiv e b).trans (halfEdgeEquiv e.symm b.symm) =
        Equiv.refl _ from by ext x; rcases x with ⟨v, i⟩ | l <;> simp, map_refl] at h''))
    rw [closedClass, closedClass, closedClass, dif_neg h']
    rcases not_and_or.1 h with h | h <;> simp [h]

/-- Inserting is injective in the two diagrams. -/
theorem insertBlock_injective (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)
    {D₁ E₁ : Diagram (Fin t₁) (Fin k)} {D₂ E₂ : Diagram (Fin t₂) (Fin s₂)}
    (h : insertBlock e b D₁ D₂ = insertBlock e b E₁ E₂) : D₁ = E₁ ∧ D₂ = E₂ := by
  refine ⟨Diagram.ext fun y => ?_, Diagram.ext fun y => ?_⟩
  · have := congrArg (fun D => D.pair (halfEdgeEquiv e b (sumEquiv _ _ _ _ (Sum.inl y)))) h
    simpa only [insertBlock, map_pair_apply, sum_pair_inl, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq] using this
  · have := congrArg (fun D => D.pair (halfEdgeEquiv e b (sumEquiv _ _ _ _ (Sum.inr y)))) h
    simpa only [insertBlock, map_pair_apply, sum_pair_inr, EmbeddingLike.apply_eq_iff_eq,
      Sum.inr.injEq] using this

/-- The half-edges of an inserted diagram at the vertices of the block are those of the first. -/
theorem vertexOf_mem_blockSet_iff (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s) (h : k + s₂ = s)
    (x : HalfEdge (Fin t₁) (Fin k) ⊕ HalfEdge (Fin t₂) (Fin s₂)) :
    vertexOf (halfEdgeEquiv e (blockEquiv j h) (sumEquiv _ _ _ _ x)) ∈
        blockSet (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j k ↔
      x.isLeft := by
  rw [vertexOf_halfEdgeEquiv, mem_blockSet_iff e j h]
  rcases x with y | y
  · simp [vertexOf_sumEquiv_inl]
  · rw [vertexOf_sumEquiv_inr]
    rcases y with ⟨v, i⟩ | l <;> simp [vertexOf]

/-- The block is a component exactly when the inserted diagram is connected. -/
theorem isComponent_insertBlock_iff (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s)
    (h : k + s₂ = s) (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂)) :
    IsComponent (insertBlock e (blockEquiv j h) D₁ D₂)
        (blockSet (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j k) ↔
      D₁.Connected := by
  have hmem : ∀ a : Fin t₁ ⊕ Fin k, Sum.map e (blockEquiv j h) (Sum.map Sum.inl Sum.inl a) ∈
      blockSet (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j k :=
    fun a => (mem_blockSet_iff e j h _).2 ⟨a, rfl⟩
  constructor
  · rintro ⟨-, ⟨p, hp⟩, hlink⟩
    have hinv : ∀ q : Fin t ⊕ Fin s, q = Sum.map e (blockEquiv j h)
        (Sum.map e.symm (blockEquiv j h).symm q) := by
      rintro (v | l) <;> simp
    rw [hinv p, mem_blockSet_iff e j h] at hp
    obtain ⟨a₀, -⟩ := hp
    refine ⟨⟨a₀⟩, fun a a' => ?_⟩
    have hl := (hlink _ (hmem a) _ (hmem a')).map_equiv e.symm (blockEquiv j h).symm
    rw [insertBlock, map_map, show (halfEdgeEquiv e (blockEquiv j h)).trans
      (halfEdgeEquiv e.symm (blockEquiv j h).symm) = Equiv.refl _
      from by ext x; rcases x with ⟨v, i⟩ | l <;> simp, map_refl] at hl
    have hback : ∀ x : (Fin t₁ ⊕ Fin t₂) ⊕ (Fin k ⊕ Fin s₂),
        Sum.map e.symm (blockEquiv j h).symm (Sum.map e (blockEquiv j h) x) = x := by
      rintro (x | x) <;> simp
    rw [hback, hback] at hl
    obtain ⟨c, hc, hac⟩ := exists_of_linked_sum_inl hl
    rwa [(Function.Injective.sumMap Sum.inl_injective Sum.inl_injective) hc]
  · intro hD
    refine ⟨fun x hx => ?_, hD.1.elim fun a => ⟨_, hmem a⟩, fun p hp q hq => ?_⟩
    · obtain ⟨x, rfl⟩ := (halfEdgeEquiv e (blockEquiv j h)).surjective x
      obtain ⟨x, rfl⟩ := (sumEquiv _ _ _ _).surjective x
      rw [vertexOf_mem_blockSet_iff] at hx
      rcases x with y | y
      · rw [insertBlock, map_pair_apply, sum_pair_inl, vertexOf_mem_blockSet_iff]
        rfl
      · simp at hx
    · have hinv : ∀ q : Fin t ⊕ Fin s, q = Sum.map e (blockEquiv j h)
          (Sum.map e.symm (blockEquiv j h).symm q) := by
        rintro (v | l) <;> simp
      rw [hinv p, mem_blockSet_iff e j h] at hp
      rw [hinv q, mem_blockSet_iff e j h] at hq
      obtain ⟨a, ha⟩ := hp
      obtain ⟨a', ha'⟩ := hq
      rw [hinv p, hinv q, ha, ha']
      exact ((hD.2 a a').sum_inl D₂).map_equiv e (blockEquiv j h)

/-- A diagram whose edges do not leave the vertices named by the left halves of two bijections is
inserted. -/
theorem exists_insertBlock_of_forall (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)
    {D : Diagram (Fin t) (Fin s)}
    (hD : ∀ x, vertexOf x ∈ (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)).disjSum
        (Finset.univ.map (Function.Embedding.inl.trans b.toEmbedding)) →
      vertexOf (D.pair x) ∈ (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)).disjSum
        (Finset.univ.map (Function.Embedding.inl.trans b.toEmbedding))) :
    ∃ D₁ D₂, insertBlock e b D₁ D₂ = D := by
  set E := (sumEquiv (Fin t₁) (Fin t₂) (Fin k) (Fin s₂)).trans (halfEdgeEquiv e b)
  have hmem : ∀ x, vertexOf (E x) ∈
      (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)).disjSum
        (Finset.univ.map (Function.Embedding.inl.trans b.toEmbedding)) ↔ x.isLeft := by
    rintro ((⟨v, i⟩ | l) | (⟨v, i⟩ | l)) <;> simp [E, vertexOf, sumEquiv]
  have hmaps : Set.MapsTo ((E.trans D.pair).trans E.symm) (Set.range Sum.inl)
      (Set.range Sum.inl) := by
    rintro _ ⟨y, rfl⟩
    have h' := hD (E (Sum.inl y)) ((hmem (Sum.inl y)).2 rfl)
    rw [← E.apply_symm_apply (D.pair (E (Sum.inl y)))] at h'
    obtain ⟨z, hz⟩ := Sum.isLeft_iff.1 ((hmem _).1 h')
    exact ⟨z, hz.symm⟩
  obtain ⟨⟨p, q⟩, hpq⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  have hp : ∀ y, D.pair (E (Sum.inl y)) = E (Sum.inl (p y)) := fun y => by
    have := Equiv.congr_fun hpq (Sum.inl y)
    simp only [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      Equiv.trans_apply] at this
    exact E.symm_apply_eq.1 this.symm
  have hq : ∀ y, D.pair (E (Sum.inr y)) = E (Sum.inr (q y)) := fun y => by
    have := Equiv.congr_fun hpq (Sum.inr y)
    simp only [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      Equiv.trans_apply] at this
    exact E.symm_apply_eq.1 this.symm
  refine ⟨⟨p, fun y => ?_, fun y hy => ?_⟩, ⟨q, fun y => ?_, fun y hy => ?_⟩,
    Diagram.ext fun x => ?_⟩
  · exact Sum.inl_injective (E.injective (by rw [← hp, ← hp, D.pair_pair]))
  · exact D.pair_ne (E (Sum.inl y)) (by rw [hp, hy])
  · exact Sum.inr_injective (E.injective (by rw [← hq, ← hq, D.pair_pair]))
  · exact D.pair_ne (E (Sum.inr y)) (by rw [hq, hy])
  · obtain ⟨x, rfl⟩ := E.surjective x
    rcases x with y | y
    · rw [hp]
      exact (map_pair_apply _ _ _).trans (congrArg _ (sum_pair_inl _ _ y))
    · rw [hq]
      exact (map_pair_apply _ _ _).trans (congrArg _ (sum_pair_inr _ _ y))

/-- A diagram with a component on a block is inserted. -/
theorem exists_insertBlock (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s) (h : k + s₂ = s)
    {D : Diagram (Fin t) (Fin s)} (hD : IsComponent D
      (blockSet (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j k)) :
    ∃ D₁ D₂, insertBlock e (blockEquiv j h) D₁ D₂ = D := by
  have heq : Finset.univ.map (Function.Embedding.inl.trans (blockEquiv j h).toEmbedding) =
      Finset.univ.filter fun l => ((l - j : Fin s) : ℕ) < k := by
    ext l
    obtain ⟨x, rfl⟩ := (blockEquiv j h).surjective l
    rcases x with x | x <;> simp [blockEquiv_sub_lt_iff]
  refine exists_insertBlock_of_forall e (blockEquiv j h) ?_
  rw [heq]
  exact hD.1

variable {M : Type*} [AddCommMonoid M]

open Classical in
/-- The diagrams with a component on a given block. -/
theorem sum_isComponent (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s) (h : k + s₂ = s)
    (F : Diagram (Fin t) (Fin s) → M) :
    (∑ D ∈ loopFree t s, if IsComponent D
        (blockSet (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j k) then F D
      else 0) =
      ∑ D₁ ∈ connectedLoopFree t₁ k, ∑ D₂ ∈ loopFree t₂ s₂,
        F (insertBlock e (blockEquiv j h) D₁ D₂) := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => insertBlock e (blockEquiv j h) x.1 x.2) ?_ ?_ ?_
    fun _ _ => rfl
  · intro x hx
    simp only [connectedLoopFree, Finset.mem_product, Finset.mem_filter, mem_loopFree] at hx ⊢
    exact ⟨(isLoopFree_insertBlock _ _).2 ⟨hx.1.1, hx.2⟩,
      (isComponent_insertBlock_iff e j h _ _).2 hx.1.2⟩
  · intro x _ y _ hxy
    exact Prod.ext_iff.2 (insertBlock_injective _ _ hxy)
  · intro D hD
    simp only [Finset.mem_filter, mem_loopFree] at hD
    obtain ⟨D₁, D₂, rfl⟩ := exists_insertBlock e j h hD.2
    have hLF := (isLoopFree_insertBlock _ _).1 hD.1
    exact ⟨(D₁, D₂), by simp [connectedLoopFree, hLF.1, hLF.2,
      (isComponent_insertBlock_iff e j h D₁ D₂).1 hD.2], rfl⟩

/-- A set of `t₁` vertices is the first part of some bijection. -/
theorem exists_map_inl_eq {A : Finset (Fin t)} (hA : A.card = t₁) (ht : t₁ + t₂ = t) :
    ∃ e : Fin t₁ ⊕ Fin t₂ ≃ Fin t,
      Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding) = A := by
  have hc : Fintype.card {v : Fin t // v ∉ A} = t₂ := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    omega
  let e₁ : Fin t₁ ≃ {v : Fin t // v ∈ A} := (A.equivFinOfCardEq hA).symm
  let e₂ : Fin t₂ ≃ {v : Fin t // v ∉ A} := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨(Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl _), Finset.ext fun v => ?_⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.trans_apply]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun hv => ⟨e₁.symm ⟨v, hv⟩, by simp⟩⟩
  rw [← hi]
  exact (e₁ i).2

open Classical in
/-- The diagrams with a component on some block, counted. -/
theorem sum_blocks (ht : t₁ + t₂ = t) (hs : k + s₂ = s)
    (F : Diagram (Fin t) (Fin s) → Finset (Fin t) → Fin s → M)
    (Φ : Diagram (Fin t₁) (Fin k) → Diagram (Fin t₂) (Fin s₂) → M)
    (hF : ∀ (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s) (D₁ : Diagram (Fin t₁) (Fin k))
      (D₂ : Diagram (Fin t₂) (Fin s₂)), D₁.Connected → D₁.IsLoopFree → D₂.IsLoopFree →
      F (insertBlock e (blockEquiv j hs) D₁ D₂)
        (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j = Φ D₁ D₂) :
    (∑ D ∈ loopFree t s, ∑ A ∈ Finset.univ.powersetCard t₁, ∑ j : Fin s,
      if IsComponent D (blockSet A j k) then F D A j else 0) =
      (t.choose t₁ * s) • ∑ D₁ ∈ connectedLoopFree t₁ k, ∑ D₂ ∈ loopFree t₂ s₂, Φ D₁ D₂ := by
  rw [Finset.sum_comm]
  have hfix : ∀ A ∈ (Finset.univ : Finset (Fin t)).powersetCard t₁,
      (∑ D ∈ loopFree t s, ∑ j : Fin s, if IsComponent D (blockSet A j k) then F D A j else 0) =
        s • ∑ D₁ ∈ connectedLoopFree t₁ k, ∑ D₂ ∈ loopFree t₂ s₂, Φ D₁ D₂ := by
    intro A hA
    obtain ⟨e, rfl⟩ := exists_map_inl_eq (Finset.mem_powersetCard_univ.1 hA) ht
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => sum_isComponent e j hs _]
    trans ∑ _j : Fin s, ∑ D₁ ∈ connectedLoopFree t₁ k, ∑ D₂ ∈ loopFree t₂ s₂, Φ D₁ D₂
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun D₁ h₁ =>
        Finset.sum_congr rfl fun D₂ h₂ => ?_
      simp only [connectedLoopFree, Finset.mem_filter, mem_loopFree] at h₁ h₂
      exact hF e j D₁ D₂ h₁.2 h₁.1 h₂
    · rw [Finset.sum_const, Finset.card_fin]
  rw [Finset.sum_congr rfl hfix, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    mul_smul]

/-- A diagram with its legs renamed by a turn of the circle. -/
def rotateLegs (g : Fin s) (D : Diagram (Fin t) (Fin s)) : Diagram (Fin t) (Fin s) :=
  D.map (halfEdgeEquiv (Equiv.refl _) (finCycle g))

/-- A sum over the diagrams of a function whose average over the turns is known. -/
theorem sum_rotateLegs (J : Diagram (Fin t) (Fin s) → ℝ) (I : Diagram (Fin t) (Fin s) → ℝ)
    (hJ : ∀ D, D.IsLoopFree → ∑ g : Fin s, J (rotateLegs g D) = I D) :
    s • ∑ D ∈ loopFree t s, J D • D.closedClass ℝ =
      ∑ D ∈ loopFree t s, I D • D.closedClass ℝ := by
  have hturn : ∀ g : Fin s, ∑ D ∈ loopFree t s, J D • D.closedClass ℝ =
      ∑ D ∈ loopFree t s, J (rotateLegs g D) • D.closedClass ℝ := by
    intro g
    refine (Finset.sum_bij (fun D _ => rotateLegs g D) (fun D hD => ?_) (fun D _ E _ hDE => ?_)
      (fun D hD => ?_) fun D _ => ?_).symm
    · simpa [rotateLegs, isLoopFree_rename_iff] using hD
    · have := congrArg (Diagram.map (halfEdgeEquiv (Equiv.refl _) (finCycle g)).symm) hDE
      rwa [rotateLegs, rotateLegs, map_map, map_map, Equiv.self_trans_symm, map_refl, map_refl]
        at this
    · refine ⟨D.map (halfEdgeEquiv (Equiv.refl _) (finCycle g).symm), ?_, ?_⟩
      · simpa [isLoopFree_rename_iff] using hD
      · rw [rotateLegs, map_map]
        have : (halfEdgeEquiv (Equiv.refl (Fin t)) (finCycle g).symm).trans
            (halfEdgeEquiv (Equiv.refl _) (finCycle g)) = Equiv.refl _ := by
          ext x; rcases x with ⟨v, i⟩ | l <;> simp
        rw [this, map_refl]
    · rw [rotateLegs, closedClass_rename ℝ (isRotated_map_finCycle g)]
  trans ∑ _g : Fin s, ∑ D ∈ loopFree t s, J D • D.closedClass ℝ
  · rw [Finset.sum_const, Finset.card_fin]
  · rw [Finset.sum_congr rfl fun g _ => hturn g, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [← Finset.sum_smul, hJ D (mem_loopFree.1 hD)]

end Jacobi.Invariance
