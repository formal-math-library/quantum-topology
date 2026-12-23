/-
The values of the faces of one diagram by kinds.
-/
import Canon.Lemmas.Jacobi.Invariance.Classify

/-!
# The faces of a diagram by kinds

The sum of the values of all the faces of a diagram is the sum over the pairs of trivalent
vertices, the pairs of a leg and a vertex, the pairs of neighbouring legs without chord and the
components on blocks of legs.

## Main definitions

* `Jacobi.Invariance.vertexPairs`, `Jacobi.Invariance.neighbourPairs`: kinds of pairs.

## Main results

* `Jacobi.Invariance.sum_faceValue_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)

variable {t s : ℕ}

/-- The pairs of trivalent vertices. -/
def vertexPairs (t s : ℕ) : Finset (Finset (Fin t ⊕ Fin s)) :=
  Finset.univ.filter fun A => ∃ v w, v ≠ w ∧ A = {Sum.inl v, Sum.inl w}

/-- The pairs of neighbouring legs. -/
def neighbourPairs (t s : ℕ) : Finset (Finset (Fin t ⊕ Fin s)) :=
  Finset.univ.filter fun A =>
    ∃ a b : Fin s, a ≠ b ∧ ((b - a : Fin s) : ℕ) = 1 ∧ A = {Sum.inr a, Sum.inr b}

theorem mem_blockSet_inr {A : Finset (Fin t)} {j l : Fin s} {k : ℕ} :
    Sum.inr l ∈ blockSet A j k ↔ ((l - j : Fin s) : ℕ) < k := by
  simp [blockSet]

theorem mem_blockSet_inl {A : Finset (Fin t)} {j : Fin s} {k : ℕ} {v : Fin t} :
    Sum.inl v ∈ blockSet A j k ↔ v ∈ A := by
  simp [blockSet]

/-- A block of at least two legs has two legs. -/
theorem exists_two_legs_blockSet (A : Finset (Fin t)) (j : Fin s) {m : ℕ} (hm : m + 2 ≤ s) :
    ∃ l l', l ≠ l' ∧ Sum.inr l ∈ blockSet A j (m + 2) ∧ Sum.inr l' ∈ blockSet A j (m + 2) := by
  have := NeZero.of_pos j.pos
  refine ⟨j + ⟨1, by omega⟩, j, ?_, mem_blockSet_inr.2 (by simp), mem_blockSet_inr.2 (by simp)⟩
  intro h
  simpa [Fin.ext_iff] using (add_eq_left.1 h)

/-- A proper block determines its start. -/
theorem blockSet_start_unique {A A' : Finset (Fin t)} {j j' : Fin s} {k : ℕ} (hk : 0 < k)
    (hks : k < s) (h : blockSet A j k = blockSet A' j' k) : j = j' := by
  have := NeZero.of_pos j.pos
  have hiff : ∀ l : Fin s, ((l - j : Fin s) : ℕ) < k ↔ ((l - j' : Fin s) : ℕ) < k := fun l => by
    rw [← mem_blockSet_inr (A := A), ← mem_blockSet_inr (A := A'), h]
  by_contra hne
  have hd : ((j' - j : Fin s) : ℕ) < k := (hiff j').2 (by simpa using hk)
  have hd0 : j' - j ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have h1 : ((j' - 1 - j : Fin s) : ℕ) < k := by
    rw [sub_right_comm, Fin.val_sub_one_of_ne_zero hd0]
    omega
  have h2 := (hiff (j' - 1)).1 h1
  rw [show j' - 1 - j' = (-1 : Fin s) from by abel] at h2
  have h3 : ((-1 : Fin s) : ℕ) = s - 1 := by
    rcases s with _ | s
    · omega
    · simp [Fin.coe_neg_one]
  omega

theorem card_blockSet_legs (j : Fin s) {k : ℕ} (hk : k ≤ s) :
    (Finset.univ.filter fun l : Fin s => ((l - j : Fin s) : ℕ) < k).card = k := by
  have := NeZero.of_pos j.pos
  rw [← Finset.card_map (Equiv.subRight j).toEmbedding,
    show (Finset.univ.filter fun l : Fin s => ((l - j : Fin s) : ℕ) < k).map
        (Equiv.subRight j).toEmbedding = Finset.univ.filter fun l : Fin s => (l : ℕ) < k from ?_]
  · exact Fin.card_filter_val_lt.trans (min_eq_right hk)
  · ext l
    simp [Finset.mem_map_equiv]

/-- A proper block set determines the block. -/
theorem blockSet_inj {A A' : Finset (Fin t)} {j j' : Fin s} {m m' : ℕ} (hm : m + 2 ≤ s)
    (hm' : m' + 2 ≤ s) (h : blockSet A j (m + 2) = blockSet A' j' (m' + 2)) :
    A = A' ∧ m = m' ∧ (m + 2 < s → j = j') := by
  refine ⟨Finset.ext fun v => by rw [← mem_blockSet_inl (j := j), h, mem_blockSet_inl], ?_⟩
  have he : (Finset.univ.filter fun l : Fin s => ((l - j : Fin s) : ℕ) < m + 2) =
      Finset.univ.filter fun l : Fin s => ((l - j' : Fin s) : ℕ) < m' + 2 := Finset.ext fun l => by
    simp [← mem_blockSet_inr (A := A) (j := j), h, mem_blockSet_inr]
  have hc := congrArg Finset.card he
  rw [card_blockSet_legs j hm, card_blockSet_legs j' hm'] at hc
  obtain rfl : m = m' := by omega
  exact ⟨rfl, fun hlt => blockSet_start_unique (by omega) hlt h⟩

theorem blockSet_univ (j : Fin s) : blockSet (Finset.univ : Finset (Fin t)) j s = Finset.univ := by
  ext (v | l) <;> simp [blockSet]

variable {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)}
  {q : (Fin s → ℝ) → ℝ} (hD : D.IsLoopFree) (hq : IsSectorWeight Γ u₀ t s q)
  (hw : ∀ F : Face t s, ∃ qA, F.HasWeight (Γ.curve u₀) q qA ∧
    ∀ c c' : Config t s, c.1 = c'.1 → qA c = qA c')
  (hl : D.IsLegLinked) (B : Finset (Fin t) → Fin s → ℕ → ℝ)
  (hblock : ∀ A j m, m + 2 < s → IsComponent D (blockSet A j (m + 2)) →
    faceValue V D q (blockSet A j (m + 2)) = B A j m)
  (hwhole : ∀ m, m + 2 = s → IsComponent D Finset.univ →
    faceValue V D q Finset.univ = ∑ j, B Finset.univ j m)
  (hscattered : ∀ S, IsComponent D S → (∃ l l', l ≠ l' ∧ Sum.inr l ∈ S ∧ Sum.inr l' ∈ S) →
    (∀ A j m, m + 2 ≤ s → S ≠ blockSet A j (m + 2)) → faceValue V D q S = 0)
include hblock hwhole hscattered hl

/-- The components with two legs, by blocks. -/
theorem sum_component_eq :
    (∑ S : Finset (Fin t ⊕ Fin s),
        if IsComponent D S ∧ ∃ l l', l ≠ l' ∧ Sum.inr l ∈ S ∧ Sum.inr l' ∈ S then
          faceValue V D q S else 0) =
      ∑ m ∈ Finset.range (s - 1), ∑ A : Finset (Fin t), ∑ j : Fin s,
        if IsComponent D (blockSet A j (m + 2)) then B A j m else 0 := by
  set P : Finset (Fin t ⊕ Fin s) → Prop := fun S =>
    IsComponent D S ∧ ∃ l l', l ≠ l' ∧ Sum.inr l ∈ S ∧ Sum.inr l' ∈ S
  set X := (Finset.range (s - 1) ×ˢ ((Finset.univ : Finset (Finset (Fin t))) ×ˢ
      (Finset.univ : Finset (Fin s)))).filter fun x =>
    IsComponent D (blockSet x.2.1 x.2.2 (x.1 + 2))
  have hX : ∀ {x}, x ∈ X → x.1 + 2 ≤ s ∧ IsComponent D (blockSet x.2.1 x.2.2 (x.1 + 2)) :=
    fun {x} hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      have := Finset.mem_range.1 (Finset.mem_product.1 h1).1
      exact ⟨by omega, h2⟩
  have hrhs : (∑ m ∈ Finset.range (s - 1), ∑ A : Finset (Fin t), ∑ j : Fin s,
      if IsComponent D (blockSet A j (m + 2)) then B A j m else 0) =
        ∑ x ∈ X, B x.2.1 x.2.2 x.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_product]
  rw [hrhs, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter P)
      (g := fun x : ℕ × Finset (Fin t) × Fin s => blockSet x.2.1 x.2.2 (x.1 + 2)) fun x hx =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hX hx).2,
          exists_two_legs_blockSet _ _ (hX hx).1⟩]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hcomp, hlegs⟩ := (Finset.mem_filter.1 hS).2
  by_cases hblk : ∃ A j m, m + 2 ≤ s ∧ S = blockSet A j (m + 2)
  swap
  · push Not at hblk
    rw [Finset.filter_eq_empty_iff.2 fun x hx => (hblk x.2.1 x.2.2 x.1 (hX hx).1).symm,
      Finset.sum_empty, hscattered S hcomp hlegs hblk]
  obtain ⟨A, j, m, hm, rfl⟩ := hblk
  have hmem : ∀ j', IsComponent D (blockSet A j' (m + 2)) → (m, A, j') ∈ X := fun j' hc =>
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (show m < s - 1 by omega),
      Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hc⟩
  have hfib : ∀ x ∈ X, blockSet x.2.1 x.2.2 (x.1 + 2) = blockSet A j (m + 2) →
      x.2.1 = A ∧ x.1 = m ∧ (x.1 + 2 < s → x.2.2 = j) := fun x hx e =>
    blockSet_inj (hX hx).1 hm e
  rcases hm.lt_or_eq with hlt | heq
  · rw [Finset.sum_eq_single (m, A, j), hblock A j m hlt hcomp]
    · intro x hx hne
      obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
      obtain ⟨hA, hm', hj⟩ := hfib x hx e
      exact absurd (Prod.ext hm' (Prod.ext hA (hj (hm' ▸ hlt)))) hne
    · exact fun h => (h (Finset.mem_filter.2 ⟨hmem j hcomp, rfl⟩)).elim
  · have huniv : blockSet A j (m + 2) = Finset.univ :=
      hcomp.eq_univ hl fun l => mem_blockSet_inr.2 (heq.symm ▸ (l - j).isLt)
    obtain rfl : A = Finset.univ := Finset.eq_univ_iff_forall.2 fun v =>
      mem_blockSet_inl.1 (huniv.symm ▸ Finset.mem_univ (Sum.inl v))
    have hall : ∀ j', blockSet (Finset.univ : Finset (Fin t)) j' (m + 2) = Finset.univ := fun j' => by
      rw [heq, blockSet_univ]
    rw [show X.filter (fun x => blockSet x.2.1 x.2.2 (x.1 + 2) =
        blockSet Finset.univ j (m + 2)) =
          Finset.univ.map ⟨fun j' : Fin s => (m, Finset.univ, j'), fun a b h => by simpa using h⟩
        from ?_, Finset.sum_map, huniv, hwhole m heq (huniv ▸ hcomp)]
    · rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, e⟩
      obtain ⟨hA, hm', -⟩ := hfib x hx e
      exact ⟨x.2.2, Prod.ext hm'.symm (Prod.ext hA.symm rfl)⟩
    · rintro ⟨j', rfl⟩
      refine ⟨hmem j' ?_, (hall j').trans (hall j).symm⟩
      rw [hall j', ← huniv]
      exact hcomp

include hD hq hw in
/-- **The values of the faces of a diagram by kinds.** -/
theorem sum_faceValue_eq
    (hapart : ∀ a b : Fin s, a ≠ b → D.pair (Sum.inr a) ≠ Sum.inr b →
      ((b - a : Fin s) : ℕ) ≠ 1 → ((a - b : Fin s) : ℕ) ≠ 1 →
      faceValue V D q {Sum.inr a, Sum.inr b} = 0) :
    ∑ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card}, faceValue V D q A.1 =
      ∑ A ∈ vertexPairs t s, faceValue V D q A +
        ∑ v : Fin t, ∑ l : Fin s, faceValue V D q {Sum.inr l, Sum.inl v} +
        (∑ A ∈ neighbourPairs t s, if IsComponent D A then 0 else faceValue V D q A) +
        ∑ m ∈ Finset.range (s - 1), ∑ A : Finset (Fin t), ∑ j : Fin s,
          if IsComponent D (blockSet A j (m + 2)) then B A j m else 0 := by
  rw [← sum_component_eq V hl B hblock hwhole hscattered]
  set P : Finset (Fin t ⊕ Fin s) → Prop := fun S =>
    IsComponent D S ∧ ∃ l l', l ≠ l' ∧ Sum.inr l ∈ S ∧ Sum.inr l' ∈ S
  set LV : Finset (Finset (Fin t ⊕ Fin s)) :=
    Finset.univ.image fun x : Fin t × Fin s => {Sum.inr x.2, Sum.inl x.1}
  have hlv : (∑ v : Fin t, ∑ l : Fin s, faceValue V D q {Sum.inr l, Sum.inl v}) =
      ∑ A ∈ LV, faceValue V D q A := by
    rw [Finset.sum_image, Fintype.sum_prod_type]
    intro x _ y _ h
    have h1 := congrArg (Sum.inl x.1 ∈ ·) h
    have h2 := congrArg (Sum.inr x.2 ∈ ·) h
    simp at h1 h2
    exact Prod.ext h1 h2
  set f : Finset (Fin t ⊕ Fin s) → ℝ := fun A =>
    (if A ∈ vertexPairs t s then faceValue V D q A else 0) +
    (if A ∈ LV then faceValue V D q A else 0) +
    (if A ∈ neighbourPairs t s then (if IsComponent D A then 0 else faceValue V D q A) else 0) +
    (if P A then faceValue V D q A else 0)
  have hsmall : ∀ A, A ∈ vertexPairs t s ∨ A ∈ LV ∨ A ∈ neighbourPairs t s → A.card = 2 := by
    intro A h
    rcases h with h | h | h
    · obtain ⟨v, w, hvw, rfl⟩ := (Finset.mem_filter.1 h).2
      rw [Finset.card_pair (by simp [hvw])]
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.card_pair (by simp)]
    · obtain ⟨a, b, hab, -, rfl⟩ := (Finset.mem_filter.1 h).2
      rw [Finset.card_pair (by simp [hab])]
  have hval : ∀ A : Finset (Fin t ⊕ Fin s), 2 ≤ A.card → faceValue V D q A = f A := by
    intro A hA
    rcases hA.lt_or_eq with h3 | h2
    · have hno : ¬(A ∈ vertexPairs t s ∨ A ∈ LV ∨ A ∈ neighbourPairs t s) := fun h => by
        have := hsmall A h
        omega
      simp only [f, if_neg fun h => hno (.inl h), if_neg fun h => hno (.inr (.inl h)),
        if_neg fun h => hno (.inr (.inr h)), zero_add]
      split_ifs with hP
      · rfl
      · exact faceValue_eq_zero_of_three_le V hD hq hw hl h3 hP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2.symm
    have hvert : ∀ v w : Fin t, v ≠ w → faceValue V D q {Sum.inl v, Sum.inl w} =
        f {Sum.inl v, Sum.inl w} := fun v w hvw => by
      have h1 : ({Sum.inl v, Sum.inl w} : Finset (Fin t ⊕ Fin s)) ∈ vertexPairs t s :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, v, w, hvw, rfl⟩
      have hnl : ∀ l : Fin s, (Sum.inr l : Fin t ⊕ Fin s) ∉
          ({Sum.inl v, Sum.inl w} : Finset (Fin t ⊕ Fin s)) := fun l => by simp
      simp only [f, if_pos h1]
      rw [if_neg fun h => ?_, if_neg fun h => ?_, if_neg fun h => ?_]
      · simp
      · obtain ⟨-, l, -, -, hl, -⟩ := h
        exact hnl l hl
      · obtain ⟨a, b, -, -, e⟩ := (Finset.mem_filter.1 h).2
        exact hnl a (e ▸ by simp)
      · obtain ⟨p, -, e⟩ := Finset.mem_image.1 h
        exact hnl p.2 (e ▸ by simp)
    have hmix : ∀ (v : Fin t) (l : Fin s), faceValue V D q {Sum.inr l, Sum.inl v} =
        f {Sum.inr l, Sum.inl v} := fun v l => by
      have h1 : ({Sum.inr l, Sum.inl v} : Finset (Fin t ⊕ Fin s)) ∈ LV :=
        Finset.mem_image.2 ⟨(v, l), Finset.mem_univ _, rfl⟩
      have honly : ∀ l' : Fin s, Sum.inr l' ∈ ({Sum.inr l, Sum.inl v} : Finset (Fin t ⊕ Fin s)) →
          l' = l := fun l' h => by simpa using h
      simp only [f, if_pos h1]
      rw [if_neg fun h => ?_, if_neg fun h => ?_, if_neg fun h => ?_]
      · simp
      · obtain ⟨-, a, b, hab, ha, hb⟩ := h
        exact hab ((honly a ha).trans (honly b hb).symm)
      · obtain ⟨a, b, hab, -, e⟩ := (Finset.mem_filter.1 h).2
        exact hab ((honly a (e ▸ by simp)).trans (honly b (e ▸ by simp)).symm)
      · obtain ⟨p, w, -, e⟩ := (Finset.mem_filter.1 h).2
        have : (Sum.inr l : Fin t ⊕ Fin s) ∈ ({Sum.inl p, Sum.inl w} : Finset _) := e ▸ by simp
        simp at this
    rcases x with v | a <;> rcases y with w | b
    · exact hvert v w (by simpa using hxy)
    · rw [Finset.pair_comm]
      exact hmix v b
    · exact hmix w a
    · have hab : a ≠ b := by simpa using hxy
      have hnv : ∀ w : Fin t, (Sum.inl w : Fin t ⊕ Fin s) ∉
          ({Sum.inr a, Sum.inr b} : Finset (Fin t ⊕ Fin s)) := fun w => by simp
      simp only [f]
      rw [if_neg fun h => ?_, if_neg fun h => ?_]
      · by_cases hc : IsComponent D ({Sum.inr a, Sum.inr b} : Finset (Fin t ⊕ Fin s))
        · have hP : P {Sum.inr a, Sum.inr b} := ⟨hc, a, b, hab, by simp, by simp⟩
          simp [hc, hP]
        · have hP : ¬P {Sum.inr a, Sum.inr b} := fun h => hc h.1
          simp only [hc, hP, if_false, zero_add, add_zero]
          split_ifs with hn
          · rfl
          refine hapart a b hab (fun e => hc ?_)
            (fun e => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b, hab, e, rfl⟩))
            (fun e => hn (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, a, hab.symm, e,
              Finset.pair_comm _ _⟩))
          have he' : D.pair (Sum.inr b) = Sum.inr a := by rw [← e, D.pair_pair]
          refine ⟨?_, ⟨Sum.inr a, by simp⟩, ?_⟩
          · rintro (⟨i, j⟩ | l) h <;> simp [Diagram.vertexOf] at h
            rcases h with rfl | rfl <;> simp [e, he', Diagram.vertexOf]
          · have hlk : D.Linked (Sum.inr a) (Sum.inr b) := by
              simpa [e, Diagram.vertexOf] using D.linked_pair (Sum.inr a)
            intro x hx y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            exacts [Diagram.Linked.refl D _, hlk, hlk.symm, Diagram.Linked.refl D _]
      · obtain ⟨p, -, e⟩ := Finset.mem_image.1 h
        exact hnv p.1 (e ▸ by simp)
      · obtain ⟨p, w, -, e⟩ := (Finset.mem_filter.1 h).2
        exact hnv p (e ▸ by simp)
  have hzero : ∀ A : Finset (Fin t ⊕ Fin s), f A ≠ 0 → 2 ≤ A.card := fun A hA => by
    by_contra hlt
    have hno : ¬(A ∈ vertexPairs t s ∨ A ∈ LV ∨ A ∈ neighbourPairs t s) := fun h => by
      have := hsmall A h
      omega
    have hP : ¬P A := fun h => by
      obtain ⟨a, b, hab, ha, hb⟩ := h.2
      have : 1 < A.card := Finset.one_lt_card.2 ⟨_, ha, _, hb, by simpa using hab⟩
      omega
    refine hA ?_
    simp only [f, if_neg fun h => hno (.inl h), if_neg fun h => hno (.inr (.inl h)),
      if_neg fun h => hno (.inr (.inr h)), if_neg hP, add_zero]
  rw [Finset.sum_congr rfl fun A _ => hval A.1 A.2, ← Finset.sum_subtype (p := fun A => 2 ≤ A.card)
      (Finset.univ.filter fun A => 2 ≤ A.card) (by simp) f,
    Finset.sum_filter_of_ne fun A _ => hzero A, hlv]
  simp only [f, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

end Jacobi.Invariance
