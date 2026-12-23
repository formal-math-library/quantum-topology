import Canon.Lemmas.Braid.DeleteStrand

/-!
# Keeping some of the strands of a braid

Some of the strands of a braid are kept and the others are removed.  The places of the kept strands
are followed through a braid word; a crossing of two kept strands stays and is renumbered, and every
other crossing is dropped.  This gives an action of the braid group on `n` strands on pairs of a set
of `k` places and a braid on `k` strands.

## Main definitions

* `Published3.Braid.movedPlaces`: the places of the kept strands after a crossing.
* `Published3.Braid.keptCrossing`: what is left of a crossing.
* `Published3.Braid.keepHom n k`: the action.
-/

open Finset

namespace Published3.Braid

open _root_.Braid BraidGroup Combing

variable {n k : ℕ} {S : Finset (Fin n)} {i j : Fin (n - 1)} {a b : Fin n}

/-! ### The places of the kept strands -/

/-- The places of the kept strands after the crossing of the places `i` and `i + 1`. -/
def movedPlaces (S : Finset (Fin n)) (i : Fin (n - 1)) : Finset (Fin n) :=
  S.map (adjSwap n i).toEmbedding

/-- A place is occupied after a crossing if the strand there comes from an occupied place. -/
theorem mem_movedPlaces : a ∈ movedPlaces S i ↔ adjSwap n i a ∈ S := by
  rw [movedPlaces, mem_map_equiv]
  rfl

/-- The places away from a crossing are not affected by it. -/
theorem mem_movedPlaces_of_ne (h : a.val ≠ i.val) (h' : a.val ≠ i.val + 1) :
    a ∈ movedPlaces S i ↔ a ∈ S := by
  have e : adjSwap n i a = a := Fin.ext (by simp [val_adjSwap_apply, h, h'])
  rw [mem_movedPlaces, e]

/-- The strand at the left place of a crossing comes from the right place. -/
theorem mem_movedPlaces_left (ha : a.val = i.val) (hb : b.val = i.val + 1) :
    a ∈ movedPlaces S i ↔ b ∈ S := by
  have e : adjSwap n i a = b := Fin.ext (by simp [val_adjSwap_apply, ha, hb])
  rw [mem_movedPlaces, e]

/-- The strand at the right place of a crossing comes from the left place. -/
theorem mem_movedPlaces_right (ha : a.val = i.val) (hb : b.val = i.val + 1) :
    b ∈ movedPlaces S i ↔ a ∈ S := by
  have e : adjSwap n i b = a := Fin.ext (by simp [val_adjSwap_apply, ha, hb])
  rw [mem_movedPlaces, e]

/-- A crossing moves no strand from one side of a place `c` to the other, unless it is the crossing
in front of this place. -/
theorem card_movedPlaces {c : ℕ} (h : c ≤ i.val ∨ i.val + 2 ≤ c) :
    #{a ∈ movedPlaces S i | a.val < c} = #{a ∈ S | a.val < c} := by
  rw [movedPlaces, filter_map, card_map]
  congr 1
  ext a
  simp only [mem_filter, Function.comp_apply, Equiv.coe_toEmbedding, val_adjSwap_apply]
  refine and_congr_right fun _ => ?_
  split_ifs <;> omega

/-- The number of kept strands in front of the next place. -/
theorem card_lt_succ (a : Fin n) :
    #{b ∈ S | b.val < a.val + 1} = #{b ∈ S | b.val < a.val} + if a ∈ S then 1 else 0 := by
  have hd : {b ∈ S | b.val < a.val + 1} = {b ∈ S | b.val < a.val} ∪ {b ∈ S | b = a} := by
    ext b
    simp only [mem_union, mem_filter, Fin.ext_iff, ← and_or_left, Nat.lt_succ_iff_lt_or_eq]
  rw [hd, card_union_of_disjoint, filter_eq' S a]
  · split_ifs <;> simp
  · rw [disjoint_filter]
    rintro b - hb rfl
    exact lt_irrefl _ hb

/-! ### The crossings that are left -/

/-- What is left of the crossing of the places `i` and `i + 1` when only the strands at the places
in `S` are kept: a crossing of neighbours if both strands are kept, and nothing otherwise. -/
def keptCrossing (k : ℕ) (S : Finset (Fin n)) (i : Fin (n - 1)) : BraidGroup k :=
  if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∈ S then
    gen k #{a ∈ S | a.val < i.val}
  else 1

/-- What is left of a crossing, in terms of any description of the occupied places. -/
theorem keptCrossing_eq {P Q : Prop} [Decidable P] [Decidable Q] {c : ℕ} (ha : a.val = i.val)
    (hb : b.val = i.val + 1) (hP : a ∈ S ↔ P) (hQ : b ∈ S ↔ Q)
    (hc : #{x ∈ S | x.val < i.val} = c) :
    keptCrossing k S i = if P ∧ Q then gen k c else 1 := by
  have ea : (⟨i.val, by omega⟩ : Fin n) = a := Fin.ext ha.symm
  have eb : (⟨i.val + 1, by omega⟩ : Fin n) = b := Fin.ext hb.symm
  simp only [keptCrossing, ea, eb, hP, hQ, hc]

/-- What is left of two crossings that are not neighbours does not depend on their order. -/
theorem keptCrossing_comm (h : i.val + 2 ≤ j.val) :
    keptCrossing k S i * keptCrossing k (movedPlaces S i) j =
      keptCrossing k S j * keptCrossing k (movedPlaces S j) i := by
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let c : Fin n := ⟨j.val, by omega⟩
  let d : Fin n := ⟨j.val + 1, by omega⟩
  rw [keptCrossing_eq (i := i) (S := S) (a := a) (b := b) rfl rfl Iff.rfl Iff.rfl rfl,
    keptCrossing_eq (i := j) (S := S) (a := c) (b := d) rfl rfl Iff.rfl Iff.rfl rfl,
    keptCrossing_eq (i := j) (a := c) (b := d) rfl rfl
      (mem_movedPlaces_of_ne (by simp only [c]; omega) (by simp only [c]; omega))
      (mem_movedPlaces_of_ne (by simp only [d]; omega) (by simp only [d]; omega))
      (card_movedPlaces (Or.inr h)),
    keptCrossing_eq (i := i) (a := a) (b := b) rfl rfl
      (mem_movedPlaces_of_ne (by simp only [a]; omega) (by simp only [a]; omega))
      (mem_movedPlaces_of_ne (by simp only [b]; omega) (by simp only [b]; omega))
      (card_movedPlaces (Or.inl (by omega)))]
  split_ifs with hi hj hj
  · refine (gen_commute k _ _ ?_).eq
    have h1 : _ = _ + _ := card_lt_succ (S := S) a
    have h2 : _ = _ + _ := card_lt_succ (S := S) b
    rw [if_pos hi.1] at h1
    rw [if_pos hi.2] at h2
    have h3 : #{x ∈ S | x.val < b.val + 1} ≤ #{x ∈ S | x.val < j.val} :=
      card_le_card (monotone_filter_right S fun x _ (hx : x.val < i.val + 1 + 1) => by omega)
    simp only [a, b] at h1 h2 h3
    omega
  all_goals simp

/-- What is left of the two sides of a braid relation is equal. -/
theorem keptCrossing_braid (hS : S.card = k) (h : i.val + 1 = j.val) :
    keptCrossing k S i * keptCrossing k (movedPlaces S i) j *
        keptCrossing k (movedPlaces (movedPlaces S i) j) i =
      keptCrossing k S j * keptCrossing k (movedPlaces S j) i *
        keptCrossing k (movedPlaces (movedPlaces S j) i) j := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = i.val + 1 := ⟨⟨i.val + 1, by omega⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val = j.val + 1 := ⟨⟨j.val + 1, by omega⟩, rfl⟩
  have hb' : b.val = j.val := by omega
  -- the places after each crossing
  have a1 : a ∈ movedPlaces S i ↔ b ∈ S := mem_movedPlaces_left ha hb
  have b1 : b ∈ movedPlaces S i ↔ a ∈ S := mem_movedPlaces_right ha hb
  have c1 : c ∈ movedPlaces S i ↔ c ∈ S := mem_movedPlaces_of_ne (by omega) (by omega)
  have a2 : a ∈ movedPlaces (movedPlaces S i) j ↔ b ∈ S :=
    (mem_movedPlaces_of_ne (by omega) (by omega)).trans a1
  have b2 : b ∈ movedPlaces (movedPlaces S i) j ↔ c ∈ S := (mem_movedPlaces_left hb' hc).trans c1
  have a3 : a ∈ movedPlaces S j ↔ a ∈ S := mem_movedPlaces_of_ne (by omega) (by omega)
  have b3 : b ∈ movedPlaces S j ↔ c ∈ S := mem_movedPlaces_left hb' hc
  have c3 : c ∈ movedPlaces S j ↔ b ∈ S := mem_movedPlaces_right hb' hc
  have a4 : a ∈ movedPlaces (movedPlaces S j) i ↔ c ∈ S := (mem_movedPlaces_left ha hb).trans b3
  have b4 : b ∈ movedPlaces (movedPlaces S j) i ↔ a ∈ S := (mem_movedPlaces_right ha hb).trans a3
  have c4 : c ∈ movedPlaces (movedPlaces S j) i ↔ b ∈ S :=
    (mem_movedPlaces_of_ne (by omega) (by omega)).trans c3
  -- the numbers of the crossings
  have hn (T : Finset (Fin n)) :
      #{x ∈ T | x.val < j.val} = #{x ∈ T | x.val < i.val} + if a ∈ T then 1 else 0 := by
    rw [← h, ← ha]
    exact card_lt_succ a
  have hi : #{x ∈ movedPlaces S i | x.val < i.val} = #{x ∈ S | x.val < i.val} :=
    card_movedPlaces (Or.inl le_rfl)
  have hj (T : Finset (Fin n)) :
      #{x ∈ movedPlaces T j | x.val < i.val} = #{x ∈ T | x.val < i.val} :=
    card_movedPlaces (Or.inl (by omega))
  have n2 := hn (movedPlaces S i)
  have n4 := hn (movedPlaces (movedPlaces S j) i)
  rw [card_movedPlaces (Or.inl le_rfl), hj] at n4
  rw [hi] at n2
  simp only [a1] at n2
  simp only [a4] at n4
  rw [keptCrossing_eq ha hb (S := S) Iff.rfl Iff.rfl rfl, keptCrossing_eq hb' hc b1 c1 n2,
    keptCrossing_eq ha hb a2 b2 ((hj _).trans hi),
    keptCrossing_eq hb' hc (S := S) Iff.rfl Iff.rfl (hn S), keptCrossing_eq ha hb a3 b3 (hj S),
    keptCrossing_eq hb' hc b4 c4 n4]
  by_cases hA : a ∈ S <;> by_cases hB : b ∈ S <;> by_cases hC : c ∈ S <;>
    simp only [hA, hB, hC, and_self, and_true, and_false, if_true, if_false, one_mul, mul_one,
      add_zero]
  refine gen_braid k _ ?_
  have m0 := card_lt_succ (S := S) a
  have m1 := card_lt_succ (S := S) b
  have m2 := card_lt_succ (S := S) c
  rw [if_pos hA, ha] at m0
  rw [if_pos hB, hb] at m1
  rw [if_pos hC, hc, ← h] at m2
  have m3 : #{x ∈ S | x.val < i.val + 1 + 1 + 1} ≤ S.card := card_filter_le _ _
  omega

/-! ### The action -/

/-- Two equal crossings in a row leave every place occupied as before. -/
theorem movedPlaces_movedPlaces (S : Finset (Fin n)) (i : Fin (n - 1)) :
    movedPlaces (movedPlaces S i) i = S := by
  ext a
  rw [mem_movedPlaces, mem_movedPlaces, adjSwap, Equiv.swap_apply_self]

/-- The step of one crossing: the places of the kept strands move, and the crossing that is left is
appended on the right. -/
def keepStep (n k : ℕ) (i : Fin (n - 1)) :
    Equiv.Perm ({S : Finset (Fin n) // S.card = k} × BraidGroup k) where
  toFun x := (⟨movedPlaces x.1 i, (card_map _).trans x.1.2⟩, x.2 * keptCrossing k x.1 i)
  invFun x := (⟨movedPlaces x.1 i, (card_map _).trans x.1.2⟩,
    x.2 * (keptCrossing k (movedPlaces x.1 i) i)⁻¹)
  left_inv x := by simp only [movedPlaces_movedPlaces, mul_inv_cancel_right]
  right_inv x := by simp only [movedPlaces_movedPlaces, inv_mul_cancel_right]

/-- The steps of crossings that are not neighbours commute. -/
theorem keepStep_comm (h : i.val + 2 ≤ j.val) :
    keepStep n k j * keepStep n k i = keepStep n k i * keepStep n k j := by
  refine Equiv.ext fun x => Prod.ext (Subtype.ext (Finset.ext fun a => ?_)) ?_
  · change a ∈ movedPlaces (movedPlaces x.1 i) j ↔ a ∈ movedPlaces (movedPlaces x.1 j) i
    simp only [mem_movedPlaces, ← Equiv.Perm.mul_apply, adjSwap_comm n i j h]
  · change x.2 * keptCrossing k x.1 i * keptCrossing k (movedPlaces x.1 i) j =
      x.2 * keptCrossing k x.1 j * keptCrossing k (movedPlaces x.1 j) i
    rw [mul_assoc, mul_assoc, keptCrossing_comm h]

/-- The steps of neighbouring crossings satisfy the braid relation. -/
theorem keepStep_braid (h : i.val + 1 = j.val) :
    keepStep n k i * keepStep n k j * keepStep n k i =
      keepStep n k j * keepStep n k i * keepStep n k j := by
  refine Equiv.ext fun x => Prod.ext (Subtype.ext (Finset.ext fun a => ?_)) ?_
  · change a ∈ movedPlaces (movedPlaces (movedPlaces x.1 i) j) i ↔
      a ∈ movedPlaces (movedPlaces (movedPlaces x.1 j) i) j
    simp only [mem_movedPlaces, ← Equiv.Perm.mul_apply, ← mul_assoc, adjSwap_braid n i j h]
  · have key := keptCrossing_braid x.1.2 h
    simp only [mul_assoc] at key
    change x.2 * keptCrossing k x.1 i * keptCrossing k (movedPlaces x.1 i) j *
        keptCrossing k (movedPlaces (movedPlaces x.1 i) j) i =
      x.2 * keptCrossing k x.1 j * keptCrossing k (movedPlaces x.1 j) i *
        keptCrossing k (movedPlaces (movedPlaces x.1 j) i) j
    simp only [mul_assoc, key]

/-- Keeping `k` of `n` strands: the action of the braid group on `n` strands on pairs of a set of
`k` places and a braid on `k` strands. -/
def keepHom (n k : ℕ) :
    BraidGroup n →* (Equiv.Perm ({S : Finset (Fin n) // S.card = k} × BraidGroup k))ᵐᵒᵖ :=
  BraidGroup.lift (fun i => MulOpposite.op (keepStep n k i))
    (fun i j h => by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, keepStep_comm h])
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← mul_assoc, ← mul_assoc, keepStep_braid h])

/-- The action of one generator. -/
theorem unop_keepHom_σ (i : Fin (n - 1)) : (keepHom n k (σ i)).unop = keepStep n k i := by
  rw [keepHom, BraidGroup.lift_σ, MulOpposite.unop_op]

end Published3.Braid
