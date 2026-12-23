/-
Just right standard bases of linear lattices with a triangle in the intersection graph.
-/
import Canon.Lemmas.Greene.DecomposableStructure

/-!
# All vectors just right, with a triangle

Proposition 6.2 of Greene's paper on the lens space realisation problem: if the intersection graph
of a just right standard basis of a linear lattice has a triangle, then the basis belongs to one
of three families.

## Main definitions

* `Greene.JustRight.IsTriangleShape₁`, `IsTriangleShape₂`, `IsTriangleShape₃`: the three families.

## Main statements

* `Greene.JustRight.IsIntersectionGraph.triangleShape`: Proposition 6.2.
-/

namespace Greene.JustRight

variable (low : ℕ → ℕ)

/-- The family with norms `s + 1, 3, 3, 5` at the indices `s, …, s + 3`. -/
def IsTriangleShape₁ (n : ℕ) : Prop :=
  ∃ s, 2 ≤ s ∧ n = s + 3 ∧ SmallBelow low s ∧ low s = 0 ∧ low (s + 1) + 1 = s ∧
    low (s + 2) = s ∧ low (s + 3) + 1 = s

/-- The family with norms `s + 1, 3, 4, 4` at the indices `s, …, s + 3`. -/
def IsTriangleShape₂ (n : ℕ) : Prop :=
  ∃ s, 2 ≤ s ∧ n = s + 3 ∧ SmallBelow low s ∧ low s = 0 ∧ low (s + 1) + 1 = s ∧
    low (s + 2) + 1 = s ∧ low (s + 3) = s

/-- The family with norms `3` at `3` and `m` at some `m > 3`, followed by expansions. -/
def IsTriangleShape₃ (n : ℕ) : Prop :=
  ∃ m, 3 < m ∧ m ≤ n ∧ low 2 = 1 ∧ low 3 = 1 ∧ low m = 1 ∧
    (∀ j, 3 < j → j < m → low j + 1 = j) ∧ IsExpandedFrom low m n

variable {low}

namespace IsIntersectionGraph

variable {n : ℕ}

/-- Case (I) of Proposition 6.2: the vertex after the smallest corner has norm at least three. -/
theorem triangleShape_of_big (h : IsIntersectionGraph low n)
    (hconn : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach low n a b) {i m : ℕ} (hi : 1 ≤ i)
    (him : i + 2 < m) (hmn : m ≤ n) (hj : low (i + 2) = i) (hm : low m = i)
    (hsmall : ∀ l, 1 ≤ l → l ≤ i → low l + 1 = l) (hnext : Big low (i + 1)) :
    IsTriangleShape₁ low n ∨ IsTriangleShape₂ low n := by
  have hbelow : SmallBelow low (i + 1) := fun l hl hli => hsmall l hl (by omega)
  have hs0 : low (i + 1) = 0 := by
    refine (h.low_first (by omega) hnext hbelow).resolve_right fun he => ?_
    simp only [Big] at hnext
    exact h.no_heavy_run 1 i (i + 1) (i + 2) m le_rfl hi (by omega) hsmall (by omega) (by omega)
      (by omega)
      ⟨by omega, by simp only [Big]; omega, 1, le_rfl, hi, adj_of_lt (by omega) (Or.inl he)⟩
      ⟨by omega, by simp only [Big]; omega, i, hi, le_rfl, adj_of_lt (by omega) (Or.inl hj)⟩
      ⟨hmn, by simp only [Big]; omega, i, hi, le_rfl, adj_of_lt (by omega) (Or.inl hm)⟩
  obtain ⟨x, hx⟩ : ∃ x, AdjWithin low n (i + 1) x := by
    rcases (hconn (i + 1) 1 (by omega) (by omega) le_rfl (by omega)).cases_head with e | ⟨x, hx, -⟩
    · omega
    · exact ⟨x, hx⟩
  obtain ⟨-, -, hx1, hxn, hx⟩ := hx
  have hsx : i + 1 < x := by
    by_contra hc
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hc) with rfl | hlt
    · rcases hx with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    · have := hsmall x hx1 (by omega)
      rcases hx.symm.of_lt hlt with e | ⟨e, e'⟩ <;> omega
  have hxj : x ≠ i + 2 := by rintro rfl; rcases hx.of_lt hsx with e | ⟨e, e'⟩ <;> omega
  have hxm : x ≠ m := by rintro rfl; rcases hx.of_lt hsx with e | ⟨e, e'⟩ <;> omega
  have hlx : low x = i + 1 := by
    refine (hx.of_lt hsx).resolve_right fun e => ?_
    rcases Nat.lt_or_gt_of_ne hxm with hlt | hlt
    · have := h.pairing x m hx1 hlt hmn (by omega) (by omega)
      omega
    · have := h.pairing m x (by omega) hlt hxn (by omega) (by omega)
      omega
  have hlow4 : i + 4 ≤ n → low (i + 4) < i + 4 := fun hn => h.low_lt _ (by omega) hn
  have hlow5 : i + 5 ≤ n → low (i + 5) < i + 5 := fun hn => h.low_lt _ (by omega) hn
  rcases Nat.lt_or_gt_of_ne hxm with hlt | hlt
  · have hp := h.pairing x m hx1 hlt hmn (by omega) (by omega)
    obtain rfl : x = i + 3 := by omega
    have hjm : Adj low (i + 2) m := adj_of_lt him (Or.inr ⟨by omega, by omega⟩)
    have hxm' : Adj low (i + 3) m := adj_of_lt hlt (Or.inr ⟨by omega, by omega⟩)
    have hm4 : m = i + 4 := by
      by_contra hne
      have hl := hlow4 (by omega)
      by_cases hk3 : low (i + 4) = i + 3
      · rcases h.no_claw (i + 3) (i + 1) (i + 4) m ⟨hx1, hxn⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, hmn⟩ (by omega) (by omega) (by omega) hx.symm
          (adj_of_lt (by omega) (Or.inl hk3)) hxm' with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      by_cases hk2 : low (i + 4) = i + 2
      · exact h.no_heavy_triangle (i + 2) (i + 4) m (by omega) (by omega) (by omega) hmn
          (by simp only [Big]; omega) (by simp only [Big]; omega) (by simp only [Big]; omega)
          (adj_of_lt (by omega) (Or.inl hk2)) hjm
          (adj_of_lt (by omega) (Or.inr ⟨by omega, by omega⟩))
      · have := h.pairing (i + 4) m (by omega) (by omega) hmn (by omega) (by omega)
        omega
    subst hm4
    refine Or.inl ⟨i + 1, by omega, ?_, hbelow, hs0, ?_, hlx, ?_⟩
    · by_contra hne
      have hl := hlow5 (by omega)
      by_cases hk4 : low (i + 5) = i + 4
      · rcases h.no_claw (i + 4) (i + 2) (i + 3) (i + 5) ⟨by omega, hmn⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hjm.symm
          hxm'.symm (adj_of_lt (by omega) (Or.inl hk4)) with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      by_cases hk3 : low (i + 5) = i + 3
      · rcases h.no_claw (i + 3) (i + 1) (i + 4) (i + 5) ⟨hx1, hxn⟩ ⟨by omega, by omega⟩
          ⟨by omega, hmn⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hx.symm hxm'
          (adj_of_lt (by omega) (Or.inl hk3)) with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      by_cases hk2 : low (i + 5) = i + 2
      · exact h.no_heavy_triangle (i + 2) (i + 4) (i + 5) (by omega) (by omega) (by omega)
          (by omega) (by simp only [Big]; omega) (by simp only [Big]; omega)
          (by simp only [Big]; omega) hjm (adj_of_lt (by omega) (Or.inl hk2))
          (adj_of_lt (by omega) (Or.inr ⟨by omega, by omega⟩))
      · have := h.pairing (i + 4) (i + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
    · simp only [Nat.add_assoc, Nat.reduceAdd]; omega
    · exact congrArg (· + 1) hm
  · have hp := h.pairing m x (by omega) hlt hxn (by omega) (by omega)
    obtain rfl : m = i + 3 := by omega
    have hjm : Adj low (i + 2) (i + 3) := adj_of_lt (by omega) (Or.inr ⟨by omega, by omega⟩)
    have hmx : Adj low (i + 3) x := adj_of_lt hlt (Or.inr ⟨by omega, by omega⟩)
    have hx4 : x = i + 4 := by
      by_contra hne
      have hl := hlow4 (by omega)
      by_cases hk3 : low (i + 4) = i + 3
      · rcases h.no_claw (i + 3) (i + 2) (i + 4) x ⟨by omega, hmn⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨hx1, hxn⟩ (by omega) (by omega) (by omega) hjm.symm
          (adj_of_lt (by omega) (Or.inl hk3)) hmx with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      by_cases hk2 : low (i + 4) = i + 2
      · rcases h.no_claw x (i + 1) (i + 3) (i + 4) ⟨hx1, hxn⟩ ⟨by omega, by omega⟩
          ⟨by omega, hmn⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hx.symm hmx.symm
          (adj_of_lt (by omega : i + 4 < x) (Or.inr ⟨by omega, by omega⟩)).symm with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      · have := h.pairing (i + 4) x (by omega) (by omega) hxn (by omega) (by omega)
        omega
    subst hx4
    refine Or.inr ⟨i + 1, by omega, ?_, hbelow, hs0, ?_, ?_, hlx⟩
    · by_contra hne
      have hl := hlow5 (by omega)
      by_cases hk3 : low (i + 5) = i + 3
      · rcases h.no_claw (i + 3) (i + 2) (i + 4) (i + 5) ⟨by omega, hmn⟩ ⟨by omega, by omega⟩
          ⟨by omega, hxn⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hjm.symm hmx
          (adj_of_lt (by omega) (Or.inl hk3)) with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      by_cases hk : low (i + 5) = i + 4 ∨ low (i + 5) = i + 2
      · rcases h.no_claw (i + 4) (i + 1) (i + 3) (i + 5) ⟨hx1, hxn⟩ ⟨by omega, by omega⟩
          ⟨by omega, hmn⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) hx.symm hmx.symm
          (adj_of_lt (by omega) (hk.imp id fun e => ⟨by omega, by omega⟩)) with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
      · have := h.pairing (i + 4) (i + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
    · simp only [Nat.add_assoc, Nat.reduceAdd]; omega
    · exact congrArg (· + 1) hm

/-- Case (II) of Proposition 6.2: the vertex after the smallest corner has norm two. -/
theorem triangleShape_of_small (h : IsIntersectionGraph low n) {i m : ℕ} (hi : 1 ≤ i)
    (him : i + 2 < m) (hmn : m ≤ n) (hj : low (i + 2) = i) (hm : low m = i)
    (hsmall : ∀ l, 1 ≤ l → l ≤ i → low l + 1 = l) (hnext : low (i + 1) + 1 = i + 1) :
    IsTriangleShape₃ low n := by
  obtain rfl : i = 1 := by
    by_contra hne
    have := hsmall i hi le_rfl
    rcases h.no_claw i (i - 1) (i + 1) (i + 2) ⟨hi, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
      (adj_of_lt (by omega) (Or.inl (by omega))).symm
      (adj_of_lt (by omega) (Or.inl (by omega))) (adj_of_lt (by omega) (Or.inl hj))
      with e | e | e <;>
    · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
  have h2 : low 2 = 1 := Nat.succ.inj hnext
  have h3 : low 3 = 1 := hj
  have hmid : ∀ l, 3 < l → l < m → low l + 1 = l := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl hlm
      rcases h.small_or_big (by omega) (by omega : l ≤ n) with hs | hb
      · exact hs
      exfalso
      simp only [Big] at hb
      have hp := h.pairing l m (by omega) hlm hmn (by omega) hb
      have hlm' : Adj low l m := adj_of_lt hlm (Or.inr ⟨by omega, hb⟩)
      by_cases h4 : l = 4
      · subst h4
        exact h.no_heavy_run 1 2 3 4 m le_rfl (by omega) (by omega)
          (fun x hx hx2 => by
            rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl
            · exact hsmall 1 le_rfl le_rfl
            · omega)
          (by omega) (by omega) (by omega)
          ⟨by omega, by simp only [Big]; omega, 1, le_rfl, by omega,
            adj_of_lt (by omega) (Or.inl h3)⟩
          ⟨by omega, by simp only [Big]; omega, 2, by omega, le_rfl,
            adj_of_lt (by omega) (Or.inl (by omega))⟩
          ⟨hmn, by simp only [Big]; omega, 1, le_rfl, by omega,
            adj_of_lt (by omega) (Or.inl hm)⟩
      by_cases h5 : l = 5
      · subst h5
        exact h.no_heavy_triangle 3 5 m (by omega) (by omega) hlm hmn
          (by simp only [Big]; omega) hb (by simp only [Big]; omega)
          (adj_of_lt (by omega) (Or.inl (by omega)))
          (adj_of_lt (by omega) (Or.inr ⟨by omega, by omega⟩)) hlm'
      · have e1 := ih (l - 2) (by omega) (by omega) (by omega)
        have e2 := ih (l - 1) (by omega) (by omega) (by omega)
        rcases h.no_claw (l - 2) (l - 3) (l - 1) l ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
          (adj_of_lt (by omega) (Or.inl (by omega))).symm
          (adj_of_lt (by omega) (Or.inl (by omega))) (adj_of_lt (by omega) (Or.inl (by omega)))
          with e | e | e <;>
        · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega
  refine ⟨m, him, hmn, h2, h3, hm, hmid, fun j hmj hjn => ?_⟩
  have hlow2 : ∀ x, m < x → x ≤ n → low x + 2 ≤ x → 2 ≤ low x := by
    intro x hmx hxn hbx
    by_contra hc
    have := h.pairing m x (by omega) hmx hxn (by omega) (by omega)
    omega
  rcases h.small_or_big (by omega) hjn with hs | hb
  · exact Or.inl hs
  simp only [Big] at hb
  have hk := hlow2 j hmj hjn hb
  have hjk : Adj low j (low j) := (adj_low (by omega : low j < j)).symm
  have hbet : ∀ x, low j + 1 < x → x < j → low x + 1 = x := by
    intro x hx hxj
    refine (h.small_or_big (by omega) (by omega)).resolve_right fun hbx => ?_
    simp only [Big] at hbx
    have hjx : Adj low j x := (adj_of_lt hxj (Or.inr ⟨by omega, hbx⟩)).symm
    have hr : Reach low (j - 1) 1 3 :=
      .of_adj (adj_of_lt (by omega) (Or.inl h3)) le_rfl (by omega) (by omega) (by omega)
    have hbelow : SmallBelow low 3 := fun l hl hl3 => by
      rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
      · exact hsmall 1 le_rfl le_rfl
      · omega
    obtain ⟨-, e2, -, e4, e5⟩ := h.of_triangle (by omega) (by omega : low j < x) hxj hjn
      (h.adj_of_reach j (low j) x hjn (by omega) (by omega) (by omega) hxj (by omega) hjk hjx
        (h.reach_of_reach_one_first (by simp only [Big]; omega) hbelow hr (by omega) (by omega)
          (by omega) (by omega) (by omega))) hjk.symm hjx.symm
    have : low j < 3 := by
      by_contra hc
      have := e5 3 (by omega) (by omega)
      omega
    obtain rfl : x = 4 := by omega
    rcases Nat.eq_or_lt_of_le (by omega : 4 ≤ m) with rfl | hlt
    · omega
    · have := hmid 4 (by omega) hlt
      omega
  rcases (h.small_or_big (by omega) (by omega : low j + 1 ≤ n)).symm with hn' | hn'
  · exact Or.inr ⟨by simpa only [Big] using hb, hn', hbet⟩
  exfalso
  have hne : low j ≠ 2 := fun e => by rw [e] at hn'; simp only [Nat.reduceAdd] at hn'; omega
  have hn'' : low (low j + 1) = low j := by omega
  obtain ⟨a, ha, haI, hIa⟩ : ∃ a, 1 ≤ a ∧ a < low j ∧ Adj low (low j) a := by
    have hlt := h.low_lt (low j) (by omega) (by omega)
    refine ⟨low (low j), ?_, hlt, (adj_low hlt).symm⟩
    rcases h.small_or_big (by omega) (by omega : low j ≤ n) with e | e
    · omega
    · simp only [Big] at e
      rcases (by omega : low j = 3 ∨ low j = m ∨ (3 < low j ∧ low j < m) ∨ m < low j) with
        e' | e' | e' | e'
      · rw [e']; omega
      · rw [e']; omega
      · have := hmid (low j) e'.1 e'.2
        omega
      · have := hlow2 (low j) e' (by omega) e
        omega
  rcases h.no_claw (low j) a (low j + 1) j ⟨by omega, by omega⟩ ⟨ha, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, hjn⟩ (by omega) (by omega) (by omega) hIa
    (adj_of_lt (by omega) (Or.inl hn'')) hjk.symm with e | e | e <;>
  · rcases e.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega

/-- **Greene, Proposition 6.2.** A just right standard basis of a linear lattice with a triangle
in its intersection graph belongs to one of three families. -/
theorem triangleShape (h : IsIntersectionGraph low n)
    (hconn : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach low n a b)
    {i j m : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjm : j < m) (hmn : m ≤ n) (hij' : Adj low i j)
    (him' : Adj low i m) (hjm' : Adj low j m) :
    IsTriangleShape₁ low n ∨ IsTriangleShape₂ low n ∨ IsTriangleShape₃ low n := by
  obtain ⟨-, hj, hm, rfl, hsmall⟩ := h.of_triangle hi hij hjm hmn hij' him' hjm'
  rcases (h.small_or_big (by omega) (by omega : i + 1 ≤ n)).symm with hb | hs
  · rcases h.triangleShape_of_big hconn hi hjm hmn hj hm hsmall hb with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (h.triangleShape_of_small hi hjm hmn hj hm hsmall hs))

end IsIntersectionGraph

end Greene.JustRight
