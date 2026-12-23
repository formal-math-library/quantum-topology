import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.Fuse

/-!
# The signed tripod form on diagrams with three labels

On the Jacobi diagrams based on a skeleton and the three labels `0, 1, 2`, a diagram with
exactly one trivalent vertex, whose three edges end at univalent vertices with the three
labels, carries a sign: the sign of the cyclic order in which the labels sit at the vertex.
The sign is the same for identified diagrams, changes under AS, and vanishes on all diagrams of
an IHX relation and on the diagram `S` of an STU relation, whose other two diagrams have the
same sign. It is a linear form on `Jacobi.BasedSpace k closed (Fin 3)`, which shows that the
tripod with three different labels is not zero and differs from its mirror image.
-/

noncomputable section

namespace Jacobi

/-- The sign of the cyclic order of three labels: `1` on the rotations of `(0, 1, 2)`, `-1` on
the rotations of `(0, 2, 1)` and `0` on every other triple. -/
def cyclicSign : Option (Fin 3) → Option (Fin 3) → Option (Fin 3) → ℤ
  | some 0, some 1, some 2 => 1
  | some 1, some 2, some 0 => 1
  | some 2, some 0, some 1 => 1
  | some 0, some 2, some 1 => -1
  | some 2, some 1, some 0 => -1
  | some 1, some 0, some 2 => -1
  | _, _, _ => 0

theorem cyclicSign_swap01 : ∀ a b c, cyclicSign b a c = -cyclicSign a b c := by decide

theorem cyclicSign_swap02 : ∀ a b c, cyclicSign c b a = -cyclicSign a b c := by decide

theorem cyclicSign_swap12 : ∀ a b c, cyclicSign a c b = -cyclicSign a b c := by decide

theorem cyclicSign_none : ∀ b c, cyclicSign none b c = 0 := by decide

theorem sum_eq_of_card_eq_one {V : Type*} [Fintype V] (h : Fintype.card V = 1) (v : V)
    (F : V → ℤ) : ∑ u, F u = F v := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  exact Finset.sum_eq_single v (fun b _ hb => absurd ((hx b).trans (hx v).symm) hb)
    fun hv => absurd (Finset.mem_univ v) hv

namespace ListedDiagram

variable {X : Type}

/-- The label of the univalent vertex at a half-edge; `none` at the half-edges of the trivalent
vertices and at the univalent vertices on the skeleton. -/
def labelAt (D : ListedDiagram (X ⊕ Fin 3)) : HalfEdge D.V D.L → Option (Fin 3)
  | Sum.inl _ => none
  | Sum.inr l => (List.finRange 3).find? fun i => decide (l ∈ D.legs (Sum.inr i))

theorem labelAt_congr {D E : ListedDiagram (X ⊕ Fin 3)} {l : D.L} {l' : E.L}
    (h : ∀ i, l' ∈ E.legs (Sum.inr i) ↔ l ∈ D.legs (Sum.inr i)) :
    E.labelAt (Sum.inr l') = D.labelAt (Sum.inr l) := by
  simp only [labelAt]
  congr 1
  funext i
  exact decide_eq_decide.2 (h i)

theorem labelAt_of_mem_inr (D : ListedDiagram (X ⊕ Fin 3)) {l : D.L} {i : Fin 3}
    (hl : l ∈ D.legs (Sum.inr i)) : D.labelAt (Sum.inr l) = some i := by
  have key : ∀ j : Fin 3, l ∈ D.legs (Sum.inr j) ↔ j = i := fun j =>
    ⟨fun hj => by
      by_contra hji
      exact D.legs_disjoint (Sum.inr j) (Sum.inr i) (fun e => hji (Sum.inr.inj e)) hj hl,
    fun e => e ▸ hl⟩
  simp only [labelAt, key]
  fin_cases i <;> rfl

theorem labelAt_of_mem_inl (D : ListedDiagram (X ⊕ Fin 3)) {l : D.L} {x : X}
    (hl : l ∈ D.legs (Sum.inl x)) : D.labelAt (Sum.inr l) = none := by
  simp only [labelAt, List.find?_eq_none, decide_eq_true_eq]
  intro i _ hi
  exact D.legs_disjoint (Sum.inl x) (Sum.inr i) (by simp) hl hi

theorem labelAt_swap_inl (D : ListedDiagram (X ⊕ Fin 3)) (a b : D.V × Fin 3)
    (z : HalfEdge D.V D.L) :
    D.labelAt (Equiv.swap (Sum.inl a) (Sum.inl b) z) = D.labelAt z := by
  rcases z with z | l
  · rw [Equiv.swap_apply_def]
    split_ifs <;> rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]

/-- The sign of the cyclic order of the labels of the univalent vertices at which the three edges
of the trivalent vertex `v` end. -/
def vertexSign (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V) : ℤ :=
  cyclicSign (D.labelAt (D.graph.pair (Sum.inl (v, 0)))) (D.labelAt (D.graph.pair (Sum.inl (v, 1))))
    (D.labelAt (D.graph.pair (Sum.inl (v, 2))))

/-- The signed tripod indicator: the sign at the trivalent vertex of a diagram with exactly one
trivalent vertex, and `0` on the other diagrams. -/
def tripodSign (D : ListedDiagram (X ⊕ Fin 3)) : ℤ :=
  if Fintype.card D.V = 1 then ∑ v, D.vertexSign v else 0

theorem tripodSign_eq_vertexSign (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V)
    (h : Fintype.card D.V = 1) : D.tripodSign = D.vertexSign v := by
  rw [tripodSign, if_pos h, sum_eq_of_card_eq_one h v]

theorem tripodSign_eq_zero (D : ListedDiagram (X ⊕ Fin 3)) (h : Fintype.card D.V ≠ 1) :
    D.tripodSign = 0 := by
  rw [tripodSign, if_neg h]

theorem tripodSign_eq_of_basedIso {closed : X → Bool} {D E : ListedDiagram (X ⊕ Fin 3)}
    (h : BasedIso closed D E) : E.tripodSign = D.tripodSign := by
  obtain ⟨f, g, hg, -, hy⟩ := h
  have hlab : ∀ a, E.labelAt (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g a)
      = D.labelAt a := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact labelAt_congr fun i => by
        rw [(hy i).mem_iff, List.mem_map_of_injective g.injective]
  have hpair : ∀ v i, E.graph.pair (Sum.inl (f v, i))
      = Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g
        (D.graph.pair (Sum.inl (v, i))) := fun v i => by
    rw [hg]
    exact Diagram.map_pair_apply _ D.graph (Sum.inl (v, i))
  have hv : ∀ v, D.vertexSign v = E.vertexSign (f v) := fun v => by
    rw [vertexSign, vertexSign, hpair, hpair, hpair, hlab, hlab, hlab]
  rw [tripodSign, tripodSign, ← Fintype.card_congr f]
  split_ifs
  · exact (Fintype.sum_equiv f _ _ hv).symm
  · rfl

theorem vertexSign_swapSlots (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : (D.swapSlots v i j).vertexSign v = -D.vertexSign v := by
  have key : ∀ s : Fin 3, (D.swapSlots v i j).labelAt
      ((D.swapSlots v i j).graph.pair (Sum.inl (v, s))) =
      D.labelAt (D.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (Sum.inl (v, s)))) :=
    fun s => by
      have h1 : ∀ z, (D.swapSlots v i j).labelAt z = D.labelAt z := by
        rintro (z | l) <;> rfl
      have h2 : (D.swapSlots v i j).graph.pair (Sum.inl (v, s)) =
          Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (D.graph.pair
            ((Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))).symm (Sum.inl (v, s)))) := rfl
      rw [h1, h2, labelAt_swap_inl, Equiv.symm_swap]
  rw [vertexSign, vertexSign, key, key, key]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp only [Equiv.swap_apply_def, Sum.inl.injEq, Prod.mk.injEq, true_and, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, if_true, if_false]
       first
         | exact cyclicSign_swap01 _ _ _
         | exact cyclicSign_swap02 _ _ _
         | exact cyclicSign_swap12 _ _ _)

theorem tripodSign_swapSlots (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : (D.swapSlots v i j).tripodSign = -D.tripodSign := by
  by_cases h : Fintype.card D.V = 1
  · rw [tripodSign_eq_vertexSign D v h, tripodSign_eq_vertexSign (D.swapSlots v i j) v h,
      vertexSign_swapSlots D v hij]
  · rw [tripodSign_eq_zero D h, tripodSign_eq_zero (D.swapSlots v i j) h, neg_zero]

theorem card_ne_one_of_ne (D : ListedDiagram (X ⊕ Fin 3)) {v w : D.V} (hvw : v ≠ w) :
    Fintype.card D.V ≠ 1 := fun h => by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h
  exact hvw ((hx v).trans (hx w).symm)

theorem fuse_vertexSign_none (D : ListedDiagram (X ⊕ Fin 3)) {x : X} {p q : D.L} (hpq : p ≠ q)
    (hp : p ∈ D.legs (Sum.inl x)) : (D.fuse p q hpq).vertexSign none = 0 := by
  have e : (D.fuse p q hpq).graph.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := by
    change (Diagram.ofPerm (Diagram.fuseEquiv p q hpq) _ _ _).pair
      (Sum.inl ((none : Option D.V), 0)) = Sum.inr (⟨p, hpq⟩ : {l : D.L // l ≠ q})
    rw [← Diagram.fuseEquiv_inr_zero p q hpq, Diagram.ofPerm_pair_apply]
    simp
  have hm : (⟨p, hpq⟩ : {l : D.L // l ≠ q}) ∈ (D.fuse p q hpq).legs (Sum.inl x) :=
    List.mem_filterMap.2 ⟨p, hp, by simp [hpq]⟩
  unfold vertexSign
  rw [e, labelAt_of_mem_inl _ hm, cyclicSign_none]

theorem tripodSign_fuse (D : ListedDiagram (X ⊕ Fin 3)) {x : X} {p q : D.L} (hpq : p ≠ q)
    (hp : p ∈ D.legs (Sum.inl x)) : (D.fuse p q hpq).tripodSign = 0 := by
  by_cases h : Fintype.card (D.fuse p q hpq).V = 1
  · rw [tripodSign_eq_vertexSign (D.fuse p q hpq) (none : Option D.V) h,
      fuse_vertexSign_none D hpq hp]
  · exact tripodSign_eq_zero _ h

theorem tripodSign_permLegs_swap (D : ListedDiagram (X ⊕ Fin 3)) {x : X} {p q : D.L}
    (hp : p ∈ D.legs (Sum.inl x)) (hq : q ∈ D.legs (Sum.inl x)) :
    (D.permLegs (Equiv.swap p q)).tripodSign = D.tripodSign := by
  have hne : ∀ i, ∀ a ∈ D.legs (Sum.inr i), a ≠ p ∧ a ≠ q := fun i a ha =>
    ⟨fun e => D.legs_disjoint (Sum.inl x) (Sum.inr i) (by simp) hp (e ▸ ha),
      fun e => D.legs_disjoint (Sum.inl x) (Sum.inr i) (by simp) hq (e ▸ ha)⟩
  have hmem : ∀ (i : Fin 3) (l : D.L),
      l ∈ (D.legs (Sum.inr i)).map (Equiv.swap p q) ↔ l ∈ D.legs (Sum.inr i) := fun i l => by
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [Equiv.swap_apply_of_ne_of_ne (hne i a ha).1 (hne i a ha).2]
    · intro hl
      exact ⟨l, hl, Equiv.swap_apply_of_ne_of_ne (hne i l hl).1 (hne i l hl).2⟩
  have hlab : ∀ a, (D.permLegs (Equiv.swap p q)).labelAt a = D.labelAt a := by
    rintro (a | l)
    · rfl
    · exact labelAt_congr fun i => hmem i l
  have hv : ∀ v, (D.permLegs (Equiv.swap p q)).vertexSign v = D.vertexSign v := fun v => by
    unfold vertexSign
    rw [hlab, hlab, hlab]
    rfl
  rw [tripodSign, tripodSign]
  exact if_congr Iff.rfl (Finset.sum_congr rfl fun v _ => hv v) rfl

/-- A diagram whose only trivalent vertex has its edges in the slots `0, 1, 2` ending at
univalent vertices with the labels `c 0, c 1, c 2` has the sign of that triple of labels. -/
theorem tripodSign_of_pair (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V) (l : Fin 3 → D.L)
    (c : Fin 3 → Fin 3) (hv : ∀ u : D.V, u = v)
    (hp : ∀ i, D.graph.pair (Sum.inl (v, i)) = Sum.inr (l i))
    (hl : ∀ i, l i ∈ D.legs (Sum.inr (c i))) :
    D.tripodSign = cyclicSign (some (c 0)) (some (c 1)) (some (c 2)) := by
  rw [tripodSign_eq_vertexSign D v (Fintype.card_eq_one_iff.2 ⟨v, hv⟩), vertexSign, hp, hp, hp,
    D.labelAt_of_mem_inr (hl 0), D.labelAt_of_mem_inr (hl 1), D.labelAt_of_mem_inr (hl 2)]

end ListedDiagram

namespace BasedSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)

/-- The signed tripod form on the space of Jacobi diagrams based on a skeleton and the three
labels `0, 1, 2`: the class of a diagram goes to its tripod sign. -/
def tripodForm : BasedSpace k closed (Fin 3) →ₗ[k] k :=
  lift k closed (Fin 3) (fun D => (D.tripodSign : k))
    (fun _ _ h => by rw [ListedDiagram.tripodSign_eq_of_basedIso h])
    (fun D v _ _ hij => by rw [D.tripodSign_swapSlots v hij, Int.cast_neg])
    (fun D v w hvw _ => by
      rw [D.tripodSign_eq_zero (D.card_ne_one_of_ne hvw),
        (D.ihxH v w).tripodSign_eq_zero (D.card_ne_one_of_ne hvw),
        (D.ihxX v w).tripodSign_eq_zero (D.card_ne_one_of_ne hvw), Int.cast_zero, sub_zero])
    (fun D x l₁ l₂ p q hpq hl => by
      have hp : p ∈ D.legs (Sum.inl x) := by rw [hl]; simp
      have hq : q ∈ D.legs (Sum.inl x) := by rw [hl]; simp
      rw [D.tripodSign_fuse hpq hp, D.tripodSign_permLegs_swap hp hq, sub_self, Int.cast_zero])

@[simp]
theorem tripodForm_of (D : ListedDiagram (X ⊕ Fin 3)) :
    tripodForm k closed (of k closed (Fin 3) D) = (D.tripodSign : k) :=
  lift_of _ _ _ _ _ D

end BasedSpace

end Jacobi
