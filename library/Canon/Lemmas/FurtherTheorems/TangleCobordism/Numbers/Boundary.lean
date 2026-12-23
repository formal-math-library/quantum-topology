/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Levels
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Close
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Box
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.LinkParity
import Canon.FurtherTheorems.TangleMovie

/-!
# The boundary of a tangle cobordism

The boundary of a tangle cobordism consists of its two tangles and of their common end points at all
times.  It has as many components as the last tangle, closed by the mirror image of the first one.
So the parity of a tangle cobordism is that of the Euler characteristic of every link cobordism
between its closed ends.

## Main results

* `FurtherTheorems.TangleCobordism.natCard_connectedComponents_boundary`
* `FurtherTheorems.TangleCobordism.parityShift_eq`
-/

open Set Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (openBox)

section Boundary

open TangleMovie (HasStraightEnds longCarrier)

variable {k l k' l' : ℕ} {T : TangleB k l} {T₀ : TangleB k l} {T₁ : TangleB k' l'}

variable (S : TangleMovie.TangleCobordism T₀ T₁)

include S in
/-- The first tangle of a cobordism runs along half-lines outside the box. -/
theorem hasRays_left : HasRays T₀ := by
  obtain ⟨δ, hδ, h⟩ := S.bottom'
  exact hasRays (h 0 hδ).2.2.1

include S in
/-- The last tangle of a cobordism runs along half-lines outside the box. -/
theorem hasRays_right : HasRays T₁ := by
  obtain ⟨δ, hδ, h⟩ := S.top'
  exact hasRays (h 1 (by linarith)).2.2.1

/-- The boundary of a tangle cobordism. -/
theorem mem_boundary_iff {p : (ℝ × ℝ × ℝ) × ℝ} : p ∈ S.boundary ↔
    p.1 ∈ T₀.carrier ∧ p.2 = 0 ∨ p.1 ∈ T₁.carrier ∧ p.2 = 1 ∨
      (∃ i, ∃ t ∈ ({0, 1} : Set ℝ), T₀.arc i t = p.1) ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨x, t⟩ := p
  obtain ⟨K, hK, -, hs⟩ := S.side'
  obtain ⟨δ₀, hδ₀, h0⟩ := S.bottom'
  obtain ⟨δ₁, hδ₁, h1⟩ := S.top'
  have h0 := h0 0 hδ₀
  have h1 := h1 1 (by linarith)
  have e0 : (x, (0 : ℝ)) ∈ S.carrier ∧ x ∈ closure (openBox T₀.width T₀.height) ↔
      x ∈ T₀.carrier := by
    rw [(hasRays_left S).mem_carrier_iff, h0.2.2.2.1 x]
  have e1 : (x, (1 : ℝ)) ∈ S.carrier ∧ x ∈ closure (openBox T₀.width T₀.height) ↔
      x ∈ T₁.carrier := by
    rw [(hasRays_right S).mem_carrier_iff, h1.2.2.2.1 x, h1.1, h1.2.1]
  have es : x ∉ openBox T₀.width T₀.height → ((x, t) ∈ S.carrier ∧
      x ∈ closure (openBox T₀.width T₀.height) ↔
        ∃ i, ∃ t ∈ ({0, 1} : Set ℝ), T₀.arc i t = x) := fun hx => by
    rw [← mem_carrier_diff_openBox, mem_sdiff, (hasRays_left S).mem_carrier_iff,
      hs x fun h => hx (hK h)]
    exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  simp only [TangleMovie.TangleCobordism.boundary, TangleMovie.TangleCobordism.surface, mem_sdiff,
    mem_inter_iff, mem_prod]
  constructor
  · rintro ⟨⟨hp, hb, ht⟩, hn⟩
    by_cases hx : x ∈ openBox T₀.width T₀.height
    · rcases ht.1.eq_or_lt with rfl | h2
      · exact Or.inl ⟨e0.1 ⟨hp, hb⟩, rfl⟩
      · rcases ht.2.eq_or_lt with rfl | h3
        · exact Or.inr (Or.inl ⟨e1.1 ⟨hp, hb⟩, rfl⟩)
        · exact absurd ⟨hx, h2, h3⟩ hn
    · exact Or.inr (Or.inr ⟨(es hx).1 ⟨hp, hb⟩, ht⟩)
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨⟨i, r, hr, rfl⟩, ht⟩)
    · obtain ⟨hp, hb⟩ := e0.2 hx
      exact ⟨⟨hp, hb, by simp⟩, fun h => lt_irrefl _ h.2.1⟩
    · obtain ⟨hp, hb⟩ := e1.2 hx
      exact ⟨⟨hp, hb, by simp⟩, fun h => lt_irrefl _ h.2.2⟩
    · have hn := (arc_mem_closure_diff_openBox T₀ i hr).2
      obtain ⟨hp, hb⟩ := (es hn).2 ⟨i, r, hr, rfl⟩
      exact ⟨⟨hp, hb, ht⟩, fun h => hn h.1⟩

/-- The circles and arcs of which the boundary of a tangle cobordism consists: the components of the
last tangle, and those of the first one together with their end points at all times. -/
def boundaryPiece (T₀ : TangleB k l) (T₁ : TangleB k' l') :
    (Fin k' ⊕ Fin l') ⊕ (Fin k ⊕ Fin l) → Set ((ℝ × ℝ × ℝ) × ℝ)
  | Sum.inl (Sum.inl i) => (T₁.arc i '' Icc 0 1) ×ˢ {1}
  | Sum.inl (Sum.inr j) => range (T₁.circle j) ×ˢ {1}
  | Sum.inr (Sum.inl i) => (T₀.arc i '' Icc 0 1) ×ˢ {0} ∪
      ({T₀.arc i 0} ×ˢ Icc 0 1 ∪ {T₀.arc i 1} ×ˢ Icc 0 1)
  | Sum.inr (Sum.inr j) => range (T₀.circle j) ×ˢ {0}

theorem isCompact_boundaryPiece (x : (Fin k' ⊕ Fin l') ⊕ (Fin k ⊕ Fin l)) :
    IsCompact (boundaryPiece T₀ T₁ x) := by
  have hc : ∀ {k l : ℕ} (T : TangleB k l) (j : Fin l), IsCompact (range (T.circle j)) :=
    fun T j => (T.circle_periodic j).image_Icc one_pos 0 ▸
      isCompact_Icc.image (T.circle_contDiff j).continuous
  have ha : ∀ {k l : ℕ} (T : TangleB k l) (i : Fin k), IsCompact (T.arc i '' Icc 0 1) :=
    fun T i => isCompact_Icc.image (T.arc_contDiff i).continuous
  rcases x with (i | j) | i | j
  · exact (ha T₁ i).prod isCompact_singleton
  · exact (hc T₁ j).prod isCompact_singleton
  · exact ((ha T₀ i).prod isCompact_singleton).union
      ((isCompact_singleton.prod isCompact_Icc).union (isCompact_singleton.prod isCompact_Icc))
  · exact (hc T₀ j).prod isCompact_singleton

theorem isConnected_boundaryPiece (x : (Fin k' ⊕ Fin l') ⊕ (Fin k ⊕ Fin l)) :
    IsConnected (boundaryPiece T₀ T₁ x) := by
  have hI : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have hc : ∀ {k l : ℕ} (T : TangleB k l) (j : Fin l), IsConnected (range (T.circle j)) :=
    fun T j => isConnected_range (T.circle_contDiff j).continuous
  have ha : ∀ {k l : ℕ} (T : TangleB k l) (i : Fin k), IsConnected (T.arc i '' Icc 0 1) :=
    fun T i => hI.image _ (T.arc_contDiff i).continuous.continuousOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rcases x with (i | j) | i | j
  · exact (ha T₁ i).prod isConnected_singleton
  · exact (hc T₁ j).prod isConnected_singleton
  · rw [boundaryPiece, ← union_assoc]
    refine IsConnected.union ⟨(T₀.arc i 1, 0), Or.inl ⟨⟨1, h1, rfl⟩, rfl⟩, rfl, h0⟩
      (IsConnected.union ⟨(T₀.arc i 0, 0), ⟨⟨0, h0, rfl⟩, rfl⟩, rfl, h0⟩
        ((ha T₀ i).prod isConnected_singleton) (isConnected_singleton.prod hI))
      (isConnected_singleton.prod hI)
  · exact (hc T₀ j).prod isConnected_singleton

theorem boundary_eq : S.boundary = ⋃ x, boundaryPiece T₀ T₁ x := by
  ext p
  rw [mem_boundary_iff, mem_iUnion]
  constructor
  · rintro (⟨hp | hp, h⟩ | ⟨hp | hp, h⟩ | ⟨⟨i, t, rfl | rfl, hi⟩, h⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inr (Sum.inl i), Or.inl ⟨hi, h⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inr (Sum.inr j), hj, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inl (Sum.inl i), hi, h⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      exact ⟨Sum.inl (Sum.inr j), hj, h⟩
    · exact ⟨Sum.inr (Sum.inl i), Or.inr (Or.inl ⟨hi.symm, h⟩)⟩
    · exact ⟨Sum.inr (Sum.inl i), Or.inr (Or.inr ⟨hi.symm, h⟩)⟩
  · rintro ⟨(i | j) | i | j, hp⟩
    · exact Or.inr (Or.inl ⟨Or.inl (mem_iUnion.2 ⟨i, hp.1⟩), hp.2⟩)
    · exact Or.inr (Or.inl ⟨Or.inr (mem_iUnion.2 ⟨j, hp.1⟩), hp.2⟩)
    · rcases hp with hp | hp | hp
      · exact Or.inl ⟨Or.inl (mem_iUnion.2 ⟨i, hp.1⟩), hp.2⟩
      · exact Or.inr (Or.inr ⟨⟨i, 0, by simp, hp.1.symm⟩, hp.2⟩)
      · exact Or.inr (Or.inr ⟨⟨i, 1, by simp, hp.1.symm⟩, hp.2⟩)
    · exact Or.inl ⟨Or.inr (mem_iUnion.2 ⟨j, hp.1⟩), hp.2⟩

/-- The points of a component of a tangle. -/
def component (T : TangleB k l) : Fin k ⊕ Fin l → Set (ℝ × ℝ × ℝ)
  | Sum.inl i => T.arc i '' Icc 0 1
  | Sum.inr j => range (T.circle j)

/-- The components of a tangle do not meet. -/
theorem eq_of_mem_component {x y : Fin k ⊕ Fin l} {p : ℝ × ℝ × ℝ} (hx : p ∈ component T x)
    (hy : p ∈ component T y) : x = y := by
  rcases x with i | j <;> rcases y with i' | j'
  · obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, e⟩ := hy
    exact congrArg _ (T.arc_injective i' i t ht s hs e).1.symm
  · obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, e⟩ := hy
    exact absurd e.symm (T.arc_ne_circle i j' s hs t)
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, ht, e⟩ := hy
    exact absurd e (T.arc_ne_circle i' j t ht s)
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, e⟩ := hy
    exact congrArg _ (T.circle_eq_imp e).1.symm

theorem mem_component_of_mem_boundaryPiece {x : Fin k ⊕ Fin l} {p : (ℝ × ℝ × ℝ) × ℝ}
    (hp : p ∈ boundaryPiece T₀ T₁ (Sum.inr x)) : p.1 ∈ component T₀ x := by
  rcases x with i | j
  · rcases hp with hp | hp | hp
    · exact hp.1
    · exact ⟨0, by simp, hp.1.symm⟩
    · exact ⟨1, by simp, hp.1.symm⟩
  · exact hp.1

variable {a b : Fin k' ≃ Fin k}

/-- Pieces of the boundary that meet lie on one circle. -/
theorem sameCycle_of_mem_boundaryPiece (he : EndsAgree T₀ T₁ a b)
    {x y : (Fin k' ⊕ Fin l') ⊕ (Fin k ⊕ Fin l)} {p : (ℝ × ℝ × ℝ) × ℝ}
    (hx : p ∈ boundaryPiece T₀ T₁ x) (hy : p ∈ boundaryPiece T₀ T₁ y) :
    (closePerm l' l a b).SameCycle x y := by
  have hl : ∀ {x}, p ∈ boundaryPiece T₀ T₁ (Sum.inl x) → p.1 ∈ component T₁ x ∧ p.2 = 1 := by
    rintro (i | j) hp <;> exact hp
  have key : ∀ {x y}, p ∈ boundaryPiece T₀ T₁ (Sum.inl x) → p ∈ boundaryPiece T₀ T₁ (Sum.inr y) →
      (closePerm l' l a b).SameCycle (Sum.inl x) (Sum.inr y) := by
    rintro x (i | j) hx hy
    · obtain ⟨h1, h2⟩ := hl hx
      rcases hy with hy | hy | hy
      · exact absurd (h2.symm.trans hy.2) one_ne_zero
      · have h3 : p.1 ∈ component T₁ (Sum.inl (a.symm i)) :=
          ⟨0, by simp, by rw [he.start, Equiv.apply_symm_apply]; exact hy.1.symm⟩
        obtain rfl := eq_of_mem_component h1 h3
        exact Equiv.Perm.SameCycle.symm ⟨1, rfl⟩
      · have h3 : p.1 ∈ component T₁ (Sum.inl (b.symm i)) :=
          ⟨1, by simp, by rw [he.stop, Equiv.apply_symm_apply]; exact hy.1.symm⟩
        obtain rfl := eq_of_mem_component h1 h3
        exact ⟨1, by simp [closePerm]⟩
    · exact absurd ((hl hx).2.symm.trans hy.2) one_ne_zero
  rcases x with x | x <;> rcases y with y | y
  · rw [eq_of_mem_component (hl hx).1 (hl hy).1]
  · exact key hx hy
  · exact (key hy hx).symm
  · rw [eq_of_mem_component (mem_component_of_mem_boundaryPiece hx)
      (mem_component_of_mem_boundaryPiece hy)]

/-- Consecutive pieces of the boundary meet. -/
theorem boundaryPiece_inter_nonempty (he : EndsAgree T₀ T₁ a b)
    (x : (Fin k' ⊕ Fin l') ⊕ (Fin k ⊕ Fin l)) :
    (boundaryPiece T₀ T₁ x ∩ boundaryPiece T₀ T₁ (closePerm l' l a b x)).Nonempty := by
  rcases x with (i | j) | i | j
  · exact ⟨(T₁.arc i 1, 1), ⟨⟨1, by simp, rfl⟩, rfl⟩, Or.inr (Or.inr ⟨he.stop i, by simp⟩)⟩
  · exact ⟨(T₁.circle j 0, 1), ⟨⟨0, rfl⟩, rfl⟩, ⟨0, rfl⟩, rfl⟩
  · exact ⟨(T₀.arc i 0, 1), Or.inr (Or.inl ⟨rfl, by simp⟩),
      ⟨0, by simp, by rw [he.start, Equiv.apply_symm_apply]⟩, rfl⟩
  · exact ⟨(T₀.circle j 0, 0), ⟨⟨0, rfl⟩, rfl⟩, ⟨0, rfl⟩, rfl⟩

/-- A relation that generates the same classes as a permutation has as many classes as the
permutation has cycles. -/
theorem natCard_quot_eq_numCyc {J : Type*} [Finite J] {σ : Equiv.Perm J} {r : J → J → Prop}
    (h : ∀ x y, r x y → σ.SameCycle x y) (hσ : ∀ x, r x (σ x)) : Nat.card (Quot r) = numCyc σ := by
  refine Nat.card_eq_of_bijective (Quot.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
    fun x y hxy => Quotient.sound (h x y hxy)) ⟨?_, fun q => ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨n, rfl⟩ : σ.SameCycle x y := Quotient.exact hxy
    have key : ∀ z, Quot.mk r (σ z) = Quot.mk r z := fun z => (Quot.sound (hσ z)).symm
    suffices ∀ (n : ℕ) z, Quot.mk r ((σ ^ n) z) = Quot.mk r z by
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact (this n x).symm
      · have h1 := this n ((σ ^ (-(n : ℤ))) x)
        rwa [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero] at h1
    intro n
    induction n with
    | zero => exact fun z => rfl
    | succ n ih => exact fun z => by rw [pow_succ, Equiv.Perm.mul_apply, ih, key]
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quot.mk r x, rfl⟩

/-- **The number of circles of the boundary of a tangle cobordism** is the number of components of
the last tangle, closed by the mirror image of the first one. -/
theorem natCard_connectedComponents_boundary (he : EndsAgree T₀ T₁ a b) :
    Nat.card (ConnectedComponents S.boundary) = numCyc (closePerm l' l a b) := by
  obtain ⟨e⟩ := nonempty_equiv_connectedComponents_of_eq_iUnion
    (fun x => isConnected_boundaryPiece (T₀ := T₀) (T₁ := T₁) x)
    (fun x => (isCompact_boundaryPiece x).isClosed) (boundary_eq S)
  rw [← Nat.card_congr e, natCard_quot_eq_numCyc
    (fun x y ⟨p, hx, hy⟩ => sameCycle_of_mem_boundaryPiece he hx hy)
    (boundaryPiece_inter_nonempty he)]

/-- A tangle closed by its own mirror image has as many components as the tangle has arcs, and two
for every circle of the tangle. -/
theorem numCyc_closePerm_refl (k l : ℕ) :
    numCyc (closePerm l l (Equiv.refl (Fin k)) (Equiv.refl (Fin k))) = k + 2 * l := by
  let f : (Fin k ⊕ Fin l) ⊕ (Fin k ⊕ Fin l) → Fin k ⊕ (Fin l ⊕ Fin l) := Sum.elim
    (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  have h1 : Nat.card (Quot fun x y => f x = f y) = k + 2 * l := by
    rw [Nat.card_eq_of_bijective (Quot.lift f fun _ _ => id) ⟨?_, ?_⟩]
    · simp [two_mul]
    · rintro ⟨x⟩ ⟨y⟩ h
      exact Quot.sound h
    · rintro (i | j | j)
      exacts [⟨Quot.mk _ (Sum.inl (Sum.inl i)), rfl⟩, ⟨Quot.mk _ (Sum.inl (Sum.inr j)), rfl⟩,
        ⟨Quot.mk _ (Sum.inr (Sum.inr j)), rfl⟩]
  rw [← h1, natCard_quot_eq_numCyc]
  · rintro ((i | j) | i | j) ((i' | j') | i' | j') h <;> simp [f] at h <;> subst h
    exacts [.rfl, ⟨1, rfl⟩, .rfl, ⟨1, rfl⟩, .rfl, .rfl]
  · rintro ((i | j) | i | j) <;> rfl

end Boundary

section Parity

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'}
  (S : TangleMovie.TangleCobordism T₀ T₁) {a b : Fin k' ≃ Fin k} {a₀ b₀ : Fin k ≃ Fin k}
  {h₀ : HasRays T₀} {h₁ : HasRays T₁} {he₀ : EndsAgree T₀ T₀ a₀ b₀} {he₁ : EndsAgree T₀ T₁ a b}

/-- The arcs of a tangle that start and end at the same points are the same. -/
theorem EndsAgree.eq_refl (he : EndsAgree T₀ T₀ a₀ b₀) :
    a₀ = Equiv.refl (Fin k) ∧ b₀ = Equiv.refl (Fin k) :=
  ⟨Equiv.ext fun i => (T₀.arc_injective i _ 0 (by simp) 0 (by simp) (he.start i)).1.symm,
    Equiv.ext fun i => (T₀.arc_injective i _ 1 (by simp) 1 (by simp) (he.stop i)).1.symm⟩

/-- **The parity of a tangle cobordism** is that of the Euler characteristic of every link cobordism
between its ends, closed by the mirror image of the first one. -/
theorem parityShift_eq
    (E : Knot.LinkCobordism (closeLink h₀ h₀ he₀) (closeLink h₀ h₁ he₁)) :
    S.parityShift = (AlgebraicTopology.eulerCharacteristic E.surface : ZMod 2) := by
  have h := even_eulerCharacteristic_add_add E
  obtain ⟨rfl, rfl⟩ := he₀.eq_refl
  generalize AlgebraicTopology.eulerCharacteristic E.surface = χ at h ⊢
  rw [numCyc_closePerm_refl, ← natCard_connectedComponents_boundary S he₁,
    ← ZMod.intCast_eq_zero_iff_even] at h
  push_cast at h
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero] at h
  rw [TangleMovie.TangleCobordism.parityShift, add_comm, ← CharTwo.add_eq_zero, add_comm, h]

end Parity

end FurtherTheorems.TangleCobordism
