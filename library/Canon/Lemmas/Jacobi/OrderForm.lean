import Canon.Lemmas.Jacobi.BasedTripod
import Canon.Lemmas.Jacobi.SupportSplit

/-!
# A linear form that sees the order of chords along an interval

On the chord diagrams whose support has three intervals with the labels `0, 1, 2` among its
components, the signed tripod indicator of `Canon.Lemmas.Jacobi.BasedTripod` is completed to a
linear form on the space of chord diagrams, in which the univalent vertices on the three
intervals are ordered: a diagram without trivalent vertices counts the pairs of univalent
vertices on a labelled interval whose chords, read in the order of the interval, end on the
other two labelled intervals against the cyclic order of the labels. By STU the difference of
two diagrams in which two such chords are met in either order is a tripod, and the form takes
different values on them: the order of the univalent vertices along an interval matters in the
space of chord diagrams.
-/

noncomputable section

namespace Jacobi

theorem cyclicSign_none_mid : ∀ a c, cyclicSign a none c = 0 := by decide

theorem cyclicSign_self_left : ∀ a c, cyclicSign a a c = 0 := by decide

theorem ite_cyclicSign_sub : ∀ a b c : Option (Fin 3),
    (if cyclicSign a b c = -1 then (1 : ℤ) else 0) - (if cyclicSign a c b = -1 then 1 else 0)
      = cyclicSign a c b := by
  decide

/-- The sum of `φ a b` over the pairs of entries of a list in which `a` comes before `b`. -/
def pairSum {α : Type*} (φ : α → α → ℤ) : List α → ℤ
  | [] => 0
  | a :: l => (l.map (φ a)).sum + pairSum φ l

theorem pairSum_map {α β : Type*} (g : α → β) (φ : β → β → ℤ) (l : List α) :
    pairSum φ (l.map g) = pairSum (fun a b => φ (g a) (g b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, pairSum, pairSum, ih, List.map_map]
    rfl

/-- Exchanging two neighbours in a list changes the sum over the ordered pairs by the
difference of the two terms of that pair. -/
theorem pairSum_swap {α : Type*} (φ : α → α → ℤ) (l₁ l₂ : List α) (p q : α) :
    pairSum φ (l₁ ++ p :: q :: l₂) - pairSum φ (l₁ ++ q :: p :: l₂) = φ p q - φ q p := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, pairSum, List.map_cons, List.sum_cons]
    ring
  | cons a l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons]
    linarith

namespace ListedDiagram

variable {X : Type}

/-- The label of the other end of the edge at a univalent vertex. -/
def partnerLabel (D : ListedDiagram (X ⊕ Fin 3)) (l : D.L) : Option (Fin 3) :=
  D.labelAt (D.graph.pair (Sum.inr l))

/-- The term of two univalent vertices `a`, `b` on the interval with the label `i`: `1` when the
edges at `a` and at `b` end on the other two labelled intervals, against the cyclic order of the
labels, and `0` otherwise. -/
def orderTerm (D : ListedDiagram (X ⊕ Fin 3)) (i : Fin 3) (a b : D.L) : ℤ :=
  if cyclicSign (some i) (D.partnerLabel a) (D.partnerLabel b) = -1 then 1 else 0

/-- The number of pairs of univalent vertices on a labelled interval, the first before the
second, whose edges end on the other two labelled intervals against the cyclic order of the
labels. -/
def orderCount (D : ListedDiagram (X ⊕ Fin 3)) : ℤ :=
  ∑ i : Fin 3, pairSum (D.orderTerm i) (D.legs (Sum.inr i))

/-- The value of the order form on a diagram: the count of the pairs against the cyclic order on
a diagram without trivalent vertices, and the signed tripod indicator on the others. -/
def orderSign (D : ListedDiagram (X ⊕ Fin 3)) : ℤ :=
  if Fintype.card D.V = 0 then D.orderCount else D.tripodSign

theorem orderSign_of_card_ne_zero (D : ListedDiagram (X ⊕ Fin 3)) (h : Fintype.card D.V ≠ 0) :
    D.orderSign = D.tripodSign :=
  if_neg h

theorem card_ne_zero_of_vertex (D : ListedDiagram (X ⊕ Fin 3)) (v : D.V) :
    Fintype.card D.V ≠ 0 :=
  (Fintype.card_pos_iff.mpr ⟨v⟩).ne'

/-- Identified diagrams have the same value, when the three labelled components are
intervals. -/
theorem orderSign_eq_of_iso {closed : X ⊕ Fin 3 → Bool} (hc : ∀ i, closed (Sum.inr i) = false)
    {D E : ListedDiagram (X ⊕ Fin 3)} (h : Iso closed D E) : E.orderSign = D.orderSign := by
  obtain ⟨f, g, hG, hl⟩ := h
  have hlegs : ∀ i, E.legs (Sum.inr i) = (D.legs (Sum.inr i)).map g := fun i => by
    have := hl (Sum.inr i)
    rwa [hc i, if_neg (by simp)] at this
  have hlab : ∀ a, E.labelAt (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g a)
      = D.labelAt a := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact labelAt_congr fun i => by
        rw [hlegs i, List.mem_map_of_injective g.injective]
  have hpair : ∀ a, E.graph.pair (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g a)
      = Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g (D.graph.pair a) := fun a => by
    rw [hG]
    exact Diagram.map_pair_apply _ D.graph a
  have hterm : ∀ i a b, E.orderTerm i (g a) (g b) = D.orderTerm i a b := fun i a b => by
    have h1 : ∀ l, E.partnerLabel (g l) = D.partnerLabel l := fun l =>
      (congrArg E.labelAt (hpair (Sum.inr l))).trans (hlab _)
    rw [orderTerm, orderTerm, h1, h1]
  rw [orderSign, orderSign, ← Fintype.card_congr f]
  split_ifs
  · rw [orderCount, orderCount]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlegs i, pairSum_map]
    exact congrArg (fun φ => pairSum φ (D.legs (Sum.inr i))) (funext fun a => funext (hterm i a))
  · exact tripodSign_eq_of_basedIso (closed := fun x => closed (Sum.inl x))
      ⟨f, g, hG, fun x => hl (Sum.inl x), fun y => by rw [hlegs y]⟩

/-- Exchanging two univalent vertices of one component keeps the univalent vertices of every
component. -/
theorem swap_mem_legs (D : ListedDiagram (X ⊕ Fin 3)) {x : X ⊕ Fin 3} {p q : D.L}
    (hp : p ∈ D.legs x) (hq : q ∈ D.legs x) (y : X ⊕ Fin 3) (a : D.L) :
    Equiv.swap p q a ∈ D.legs y ↔ a ∈ D.legs y := by
  have key : ∀ a, a ∈ D.legs y → Equiv.swap p q a ∈ D.legs y := by
    intro a ha
    have hyx : ∀ b, b ∈ D.legs y → b ∈ D.legs x → y = x := fun b hb hb' => by
      by_contra hne
      exact D.legs_disjoint y x hne hb hb'
    by_cases hap : a = p
    · rw [hap, Equiv.swap_apply_left, hyx a ha (hap ▸ hp)]
      exact hq
    · by_cases haq : a = q
      · rw [haq, Equiv.swap_apply_right, hyx a ha (haq ▸ hq)]
        exact hp
      · rwa [Equiv.swap_apply_of_ne_of_ne hap haq]
  refine ⟨fun h => ?_, key a⟩
  have := key _ h
  rwa [Equiv.swap_apply_self] at this

/-- Exchanging two univalent vertices of one component keeps the labels. -/
theorem labelAt_permLegs_swap (D : ListedDiagram (X ⊕ Fin 3)) {x : X ⊕ Fin 3} {p q : D.L}
    (hp : p ∈ D.legs x) (hq : q ∈ D.legs x)
    (a : HalfEdge (D.permLegs (Equiv.swap p q)).V (D.permLegs (Equiv.swap p q)).L) :
    (D.permLegs (Equiv.swap p q)).labelAt a = D.labelAt a := by
  rcases a with a | l
  · rfl
  · refine labelAt_congr fun i => ?_
    change l ∈ (D.legs (Sum.inr i)).map (Equiv.swap p q) ↔ _
    rw [← D.swap_mem_legs hp hq (Sum.inr i) l]
    constructor
    · rintro h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      rwa [Equiv.swap_apply_self]
    · intro h
      exact List.mem_map.mpr ⟨_, h, Equiv.swap_apply_self p q l⟩

/-- Exchanging two univalent vertices of one component keeps the signed tripod indicator. -/
theorem tripodSign_permLegs_swap_of_mem (D : ListedDiagram (X ⊕ Fin 3)) {x : X ⊕ Fin 3}
    {p q : D.L} (hp : p ∈ D.legs x) (hq : q ∈ D.legs x) :
    (D.permLegs (Equiv.swap p q)).tripodSign = D.tripodSign := by
  have hv : ∀ v, (D.permLegs (Equiv.swap p q)).vertexSign v = D.vertexSign v := fun v => by
    unfold vertexSign
    rw [labelAt_permLegs_swap D hp hq, labelAt_permLegs_swap D hp hq,
      labelAt_permLegs_swap D hp hq]
    rfl
  rw [tripodSign, tripodSign]
  exact if_congr Iff.rfl (Finset.sum_congr rfl fun v _ => hv v) rfl

/-- Exchanging two univalent vertices that follow each other on a labelled interval changes the
count by the difference of the two terms of that pair; on another component it does not change
it. -/
theorem orderCount_sub_permLegs_swap (D : ListedDiagram (X ⊕ Fin 3)) {x : X ⊕ Fin 3}
    {l₁ l₂ : List D.L} {p q : D.L} (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    D.orderCount - (D.permLegs (Equiv.swap p q)).orderCount
      = Sum.elim (fun _ => 0) (fun j => D.orderTerm j p q - D.orderTerm j q p) x := by
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  have hsum : ∀ i, pairSum ((D.permLegs (Equiv.swap p q)).orderTerm i)
        ((D.permLegs (Equiv.swap p q)).legs (Sum.inr i))
      = pairSum (D.orderTerm i) ((D.legs (Sum.inr i)).map (Equiv.swap p q)) := fun i => by
    have h1 : ∀ l : (D.permLegs (Equiv.swap p q)).L,
        (D.permLegs (Equiv.swap p q)).partnerLabel l = D.partnerLabel l := fun l =>
      labelAt_permLegs_swap D hp hq _
    have h2 : (D.permLegs (Equiv.swap p q)).orderTerm i = D.orderTerm i := by
      funext a b
      unfold orderTerm
      rw [h1, h1]
    rw [h2]
    rfl
  have hU : (D.permLegs (Equiv.swap p q)).orderCount
      = ∑ i : Fin 3, pairSum (D.orderTerm i) ((D.legs (Sum.inr i)).map (Equiv.swap p q)) :=
    Finset.sum_congr rfl fun i _ => hsum i
  rw [hU, orderCount, ← Finset.sum_sub_distrib]
  rcases x with x | j
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [D.map_swap_legs_of_ne hl (by simp), sub_self]
  · rw [Finset.sum_eq_single j]
    · rw [D.map_swap_legs_self hl, hl]
      exact pairSum_swap _ _ _ _ _
    · intro i _ hij
      rw [D.map_swap_legs_of_ne hl (fun h => hij (Sum.inr.inj h)), sub_self]
    · exact fun h => absurd (Finset.mem_univ j) h

/-- The label at an old half-edge of a diagram with two univalent vertices merged. -/
theorem labelAt_fuseEquiv (D : ListedDiagram (X ⊕ Fin 3)) {p q : D.L} (hpq : p ≠ q)
    (z : HalfEdge D.V D.L) :
    (D.fuse p q hpq).labelAt (Diagram.fuseEquiv p q hpq (Sum.inl z))
      = if z = Sum.inr q ∨ z = Sum.inr p then none else D.labelAt z := by
  rcases z with ⟨v, i⟩ | l
  · rw [if_neg (by simp)]
    rfl
  · by_cases hq : l = q
    · rw [if_pos (Or.inl (congrArg Sum.inr hq)), hq, Diagram.fuseEquiv_inl_inr_right]
      rfl
    · by_cases hp : l = p
      · rw [if_pos (Or.inr (congrArg Sum.inr hp)), hp, Diagram.fuseEquiv_inl_inr_left]
        rfl
      · rw [if_neg (by simp [hq, hp]), Diagram.fuseEquiv_inl_inr_of_ne p q hpq hq hp]
        exact labelAt_congr fun i => D.mem_legs_fuse hpq (Sum.inr i) ⟨l, hq⟩

/-- The sign at the new vertex of a diagram in which two univalent vertices of the interval with
the label `j` are merged: the sign of the cyclic order of `j` and the labels of the other ends of
the two edges. -/
theorem vertexSign_fuse_none (D : ListedDiagram (X ⊕ Fin 3)) {j : Fin 3} {p q : D.L}
    (hpq : p ≠ q) (hp : p ∈ D.legs (Sum.inr j)) (hq : q ∈ D.legs (Sum.inr j)) :
    (D.fuse p q hpq).vertexSign none
      = cyclicSign (some j) (D.partnerLabel q) (D.partnerLabel p) := by
  have e0 : (D.fuse p q hpq).graph.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := by
    change (Diagram.ofPerm (Diagram.fuseEquiv p q hpq) _ _ _).pair
      (Sum.inl ((none : Option D.V), 0)) = Sum.inr (⟨p, hpq⟩ : {l : D.L // l ≠ q})
    rw [← Diagram.fuseEquiv_inr_zero p q hpq, Diagram.ofPerm_pair_apply]
    simp
  have e1 : (D.fuse p q hpq).graph.pair (Sum.inl (none, 1))
      = Diagram.fuseEquiv p q hpq (Sum.inl (D.graph.pair (Sum.inr q))) := by
    change (Diagram.ofPerm (Diagram.fuseEquiv p q hpq) _ _ _).pair
      (Sum.inl ((none : Option D.V), 1)) = _
    rw [← Diagram.fuseEquiv_inl_inr_right p q hpq, Diagram.ofPerm_pair_apply]
    rfl
  have e2 : (D.fuse p q hpq).graph.pair (Sum.inl (none, 2))
      = Diagram.fuseEquiv p q hpq (Sum.inl (D.graph.pair (Sum.inr p))) := by
    change (Diagram.ofPerm (Diagram.fuseEquiv p q hpq) _ _ _).pair
      (Sum.inl ((none : Option D.V), 2)) = _
    rw [← Diagram.fuseEquiv_inl_inr_left p q hpq, Diagram.ofPerm_pair_apply]
    rfl
  have hm : (⟨p, hpq⟩ : {l : D.L // l ≠ q}) ∈ (D.fuse p q hpq).legs (Sum.inr j) :=
    (D.mem_legs_fuse hpq (Sum.inr j) ⟨p, hpq⟩).mpr hp
  unfold vertexSign
  rw [e0, e1, e2, labelAt_of_mem_inr _ hm, labelAt_fuseEquiv, labelAt_fuseEquiv]
  by_cases hqp : D.graph.pair (Sum.inr q) = Sum.inr p
  · have hpq' : D.graph.pair (Sum.inr p) = Sum.inr q := by
      rw [← hqp, D.graph.pair_pair]
    rw [if_pos (Or.inr hqp), if_pos (Or.inl hpq'), cyclicSign_none_mid, partnerLabel,
      partnerLabel, hqp, hpq', D.labelAt_of_mem_inr hp, D.labelAt_of_mem_inr hq,
      cyclicSign_self_left]
  · have hpq' : D.graph.pair (Sum.inr p) ≠ Sum.inr q := fun h => hqp (by
      rw [← h, D.graph.pair_pair])
    rw [if_neg (by simp [hqp, D.graph.pair_ne]), if_neg (by simp [hpq', D.graph.pair_ne])]
    rfl

/-- The value on the three diagrams of an STU relation. -/
theorem orderSign_fuse (D : ListedDiagram (X ⊕ Fin 3)) {x : X ⊕ Fin 3} {l₁ l₂ : List D.L}
    {p q : D.L} (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    (D.fuse p q hpq).orderSign = D.orderSign - (D.permLegs (Equiv.swap p q)).orderSign := by
  have hp : p ∈ D.legs x := by rw [hl]; simp
  have hq : q ∈ D.legs x := by rw [hl]; simp
  have hcard : Fintype.card (D.fuse p q hpq).V = Fintype.card D.V + 1 :=
    Fintype.card_option
  have hU : (D.permLegs (Equiv.swap p q)).orderSign
      = if Fintype.card D.V = 0 then (D.permLegs (Equiv.swap p q)).orderCount
        else (D.permLegs (Equiv.swap p q)).tripodSign :=
    rfl
  rw [orderSign_of_card_ne_zero _ (by rw [hcard]; exact Nat.succ_ne_zero _), hU, orderSign]
  by_cases h0 : Fintype.card D.V = 0
  · rw [if_pos h0, if_pos h0, D.orderCount_sub_permLegs_swap hl,
      tripodSign_eq_vertexSign (D.fuse p q hpq) (none : Option D.V) (by rw [hcard, h0])]
    rcases x with x | j
    · exact D.fuse_vertexSign_none hpq hp
    · rw [D.vertexSign_fuse_none hpq hp hq]
      exact (ite_cyclicSign_sub _ _ _).symm
  · rw [if_neg h0, if_neg h0, D.tripodSign_permLegs_swap_of_mem hp hq, sub_self]
    exact tripodSign_eq_zero _ (by rw [hcard]; simpa using h0)

end ListedDiagram

namespace SupportSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X ⊕ Fin 3 → Bool)

/-- The order form on the space of chord diagrams whose support has three intervals with the
labels `0, 1, 2` among its components: the class of a diagram without trivalent vertices goes to
the number of pairs of univalent vertices on a labelled interval, the first before the second,
whose edges end on the other two labelled intervals against the cyclic order of the labels; the
class of a diagram with trivalent vertices goes to its signed tripod indicator. -/
def orderForm (hc : ∀ i, closed (Sum.inr i) = false) : SupportSpace k closed →ₗ[k] k :=
  lift (fun D => (D.orderSign : k))
    (fun _ _ h => by rw [ListedDiagram.orderSign_eq_of_iso hc h])
    (fun D v _ _ hij => by
      rw [D.orderSign_of_card_ne_zero (D.card_ne_zero_of_vertex v),
        (D.swapSlots v _ _).orderSign_of_card_ne_zero (D.card_ne_zero_of_vertex v),
        D.tripodSign_swapSlots v hij, Int.cast_neg])
    (fun D v w hvw _ => by
      rw [D.orderSign_of_card_ne_zero (D.card_ne_zero_of_vertex v),
        (D.ihxH v w).orderSign_of_card_ne_zero (D.card_ne_zero_of_vertex v),
        (D.ihxX v w).orderSign_of_card_ne_zero (D.card_ne_zero_of_vertex v),
        D.tripodSign_eq_zero (D.card_ne_one_of_ne hvw),
        (D.ihxH v w).tripodSign_eq_zero (D.card_ne_one_of_ne hvw),
        (D.ihxX v w).tripodSign_eq_zero (D.card_ne_one_of_ne hvw), Int.cast_zero, sub_zero])
    (fun D _ _ _ _ _ hpq hl => by rw [D.orderSign_fuse hpq hl, Int.cast_sub])

@[simp]
theorem orderForm_of (hc : ∀ i, closed (Sum.inr i) = false) (D : ListedDiagram (X ⊕ Fin 3)) :
    orderForm k closed hc (of k closed D) = (D.orderSign : k) :=
  lift_of _ _ _ _ _ D

end SupportSpace

end Jacobi
