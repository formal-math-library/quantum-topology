/-
Cocycles on the exchanges of a binary matroid are indicators of unions of its components.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Cocycles on exchanges of cycles

Let `K` be a family of finite sets that is closed under symmetric difference, such as the cycle
space of a graph.  Two elements outside a set `A` are an exchange over `A` when each is free over
`A` and either spans the other.  Let the elements have two colours and let `φ` be a function on
exchanges of two colours whose sums over the six faces of every cube vanish.  Then `φ` is the
indicator of a set `T` such that every minimal member of `K` lies in `T` or avoids it.

The proof compares the values on the minimal members of `K`: on one of them the value is constant
by the cubes of three of its elements, on two that form a theta graph the values agree, and two
that meet are joined by such steps.

* `KhovanovOdd.IsSpanned`, `KhovanovOdd.IsExchange`, `KhovanovOdd.IsCircuit`: the notions used.
* `KhovanovOdd.exists_cocycle_support`: the set `T`.
-/

open scoped symmDiff

namespace KhovanovOdd

variable {E : Type*} [DecidableEq E] (K : Finset E → Prop)

/-- The element `c` lies on a member of `K` with all other elements in `A`. -/
def IsSpanned (A : Finset E) (c : E) : Prop := ∃ Z, K Z ∧ c ∈ Z ∧ Z ⊆ insert c A

/-- Two elements outside `A`, each free over `A`, of which the first spans the second. -/
def IsExchange (A : Finset E) (a b : E) : Prop :=
  a ∉ A ∧ b ∉ A ∧ a ≠ b ∧ ¬ IsSpanned K A a ∧ ¬ IsSpanned K A b ∧ IsSpanned K (insert a A) b

/-- A minimal nonempty member of `K`. -/
def IsCircuit (C : Finset E) : Prop := Minimal (fun Z => K Z ∧ Z.Nonempty) C

variable {K}

/-- Two colours that differ from a third are equal. -/
theorem colour_eq {x y z : Bool} (hxy : x ≠ y) (hzy : z ≠ y) : x = z :=
  (Bool.eq_not.2 hxy).trans (Bool.eq_not.2 hzy).symm

/-- A larger set spans no less. -/
theorem IsSpanned.mono {A B : Finset E} {c : E} (h : IsSpanned K A c) (hAB : A ⊆ B) :
    IsSpanned K B c := by
  obtain ⟨Z, hZ, hc, hZA⟩ := h
  exact ⟨Z, hZ, hc, hZA.trans (Finset.insert_subset_insert c hAB)⟩

/-- The two elements of an exchange lie on one member of `K`. -/
theorem IsExchange.exists_mem {A : Finset E} {a b : E} (h : IsExchange K A a b) :
    ∃ Z, K Z ∧ a ∈ Z ∧ b ∈ Z ∧ Z ⊆ insert a (insert b A) := by
  obtain ⟨-, -, -, -, hb, Z, hZ, hbZ, hs⟩ := h
  rw [Finset.insert_comm] at hs
  refine ⟨Z, hZ, by_contra fun ha => hb ⟨Z, hZ, hbZ, fun x hx => ?_⟩, hbZ, hs⟩
  rcases Finset.mem_insert.1 (hs hx) with rfl | h
  · exact absurd hx ha
  · exact h

/-- Exchanges are symmetric. -/
theorem IsExchange.symm {A : Finset E} {a b : E} (h : IsExchange K A a b) :
    IsExchange K A b a := by
  obtain ⟨Z, hZ, haZ, -, hs⟩ := h.exists_mem
  obtain ⟨ha, hb, hab, hna, hnb, -⟩ := h
  exact ⟨hb, ha, hab.symm, hnb, hna, Z, hZ, haZ, hs⟩

/-- Every element of a member of `K` lies on a minimal member inside it. -/
theorem exists_isCircuit_mem (hK : ∀ X Y, K X → K Y → K (X ∆ Y)) {Z : Finset E} (hZ : K Z) {a : E}
    (ha : a ∈ Z) : ∃ C, IsCircuit K C ∧ a ∈ C ∧ C ⊆ Z := by
  induction Z using Finset.strongInduction generalizing a with
  | H Z ih =>
    by_cases hC : IsCircuit K Z
    · exact ⟨Z, hC, ha, subset_rfl⟩
    simp only [IsCircuit, Minimal, hZ, Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem ha),
      and_self, true_and, not_forall] at hC
    obtain ⟨W, ⟨hW, hWne⟩, hWZ, hZW⟩ := hC
    have hss : W ⊂ Z := Finset.ssubset_iff_subset_ne.2 ⟨hWZ, fun e => hZW (e ▸ subset_rfl)⟩
    by_cases haW : a ∈ W
    · obtain ⟨C, h1, h2, h3⟩ := ih W hss hW haW
      exact ⟨C, h1, h2, h3.trans hWZ⟩
    · have hsub : Z ∆ W ⊂ Z := by
        obtain ⟨w, hw⟩ := hWne
        refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2
          ⟨w, hWZ hw, fun h => ?_⟩
        · rcases Finset.mem_symmDiff.1 hx with h | h
          · exact h.1
          · exact hWZ h.1
        · rcases Finset.mem_symmDiff.1 h with h | h
          · exact h.2 hw
          · exact h.2 (hWZ hw)
      obtain ⟨C, h1, h2, h3⟩ := ih _ hsub (hK _ _ hZ hW) (Finset.mem_symmDiff.2 (Or.inl ⟨ha, haW⟩))
      exact ⟨C, h1, h2, h3.trans hsub.subset⟩

omit [DecidableEq E] in
/-- A member of `K` inside a circuit is empty or the circuit. -/
theorem IsCircuit.eq_of_subset {C Z : Finset E} (h : IsCircuit K C) (hZ : K Z) (hne : Z.Nonempty)
    (hs : Z ⊆ C) : Z = C :=
  (subset_antisymm (h.2 ⟨hZ, hne⟩ hs) hs).symm

/-- An element of a circuit is free over the elements of the circuit other than a second one. -/
theorem IsCircuit.not_isSpanned {C A : Finset E} (h : IsCircuit K C) {x d : E} (hx : x ∈ C)
    (hd : d ∈ C) (hdA : d ∉ insert x A) (hA : A ⊆ C) : ¬ IsSpanned K A x := by
  rintro ⟨Z, hZ, hxZ, hs⟩
  have e := h.eq_of_subset hZ ⟨x, hxZ⟩ (hs.trans (Finset.insert_subset hx hA))
  exact hdA (hs (e ▸ hd))

/-- Two elements of a circuit are an exchange over the others. -/
theorem IsCircuit.isExchange {C : Finset E} (h : IsCircuit K C) {a b : E} (ha : a ∈ C)
    (hb : b ∈ C) (hab : a ≠ b) : IsExchange K (C \ {a, b}) a b :=
  ⟨by simp, by simp, hab, h.not_isSpanned ha hb (by simp [hab.symm]) Finset.sdiff_subset,
    h.not_isSpanned hb ha (by simp [hab]) Finset.sdiff_subset,
    C, h.1.1, hb, fun x hx => by simp [hx]; tauto⟩

variable (K) in
/-- Three disjoint paths with the same ends: their unions in pairs are the only nonempty members
of `K` inside their union. -/
structure IsTheta (X Y P : Finset E) : Prop where
  left : X.Nonempty
  right : Y.Nonempty
  middle : P.Nonempty
  disjoint_left_right : Disjoint X Y
  disjoint_left : Disjoint X P
  disjoint_right : Disjoint Y P
  mem_left_right : K (X ∪ Y)
  mem_left : K (X ∪ P)
  mem_right : K (Y ∪ P)
  eq_or : ∀ Z, K Z → Z ⊆ X ∪ Y ∪ P → Z.Nonempty → Z = X ∪ Y ∨ Z = X ∪ P ∨ Z = Y ∪ P

namespace IsTheta

variable {X Y P : Finset E}

/-- The first two paths can be exchanged. -/
theorem swap (h : IsTheta K X Y P) : IsTheta K Y X P where
  left := h.right
  right := h.left
  middle := h.middle
  disjoint_left_right := h.disjoint_left_right.symm
  disjoint_left := h.disjoint_right
  disjoint_right := h.disjoint_left
  mem_left_right := by rw [Finset.union_comm]; exact h.mem_left_right
  mem_left := h.mem_right
  mem_right := h.mem_left
  eq_or Z hZ hs hne := by
    rw [Finset.union_comm Y X] at hs ⊢
    rcases h.eq_or Z hZ hs hne with e | e | e <;> tauto

/-- The second and the third path can be exchanged. -/
theorem rotate (h : IsTheta K X Y P) : IsTheta K X P Y where
  left := h.left
  right := h.middle
  middle := h.right
  disjoint_left_right := h.disjoint_left
  disjoint_left := h.disjoint_left_right
  disjoint_right := h.disjoint_right.symm
  mem_left_right := h.mem_left
  mem_left := h.mem_left_right
  mem_right := by rw [Finset.union_comm]; exact h.mem_right
  eq_or Z hZ hs hne := by
    rw [Finset.union_right_comm] at hs
    rw [Finset.union_comm P Y]
    rcases h.eq_or Z hZ hs hne with e | e | e <;> tauto

/-- Replacing a path outside `D` by one inside it leaves fewer elements outside `D`. -/
theorem card_sdiff_lt (h : IsTheta K X Y P) {D : Finset E} (hP : P ⊆ D) (hY : ¬ Y ⊆ D) :
    ((X ∪ P) \ D).card < ((X ∪ Y) \ D).card := by
  obtain ⟨y, hy, hyD⟩ := Finset.not_subset.1 hY
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
    ⟨y, by simp [hy, hyD], ?_⟩)
  · simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    exact ⟨Or.inl (hx.1.resolve_right fun hh => hx.2 (hP hh)), hx.2⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
    rintro (hh | hh)
    · exact absurd hh (Finset.disjoint_right.1 h.disjoint_left_right hy)
    · exact hP hh

/-- The union of the first two paths is a circuit. -/
theorem isCircuit (h : IsTheta K X Y P) : IsCircuit K (X ∪ Y) := by
  refine ⟨⟨h.mem_left_right, h.left.mono Finset.subset_union_left⟩, fun Z hZ hs => ?_⟩
  obtain ⟨c, hc⟩ := h.middle
  have hcZ : c ∉ Z := fun hh => by
    rcases Finset.mem_union.1 (hs hh) with hx | hy
    · exact Finset.disjoint_left.1 h.disjoint_left hx hc
    · exact Finset.disjoint_left.1 h.disjoint_right hy hc
  rcases h.eq_or Z hZ.1 (hs.trans Finset.subset_union_left) hZ.2 with e | e | e
  · rw [e]
  all_goals exact absurd (e ▸ Finset.mem_union_right _ hc) hcZ

/-- At one element of each path the first two are an exchange over all other elements. -/
theorem isExchange (h : IsTheta K X Y P) {a b c : E} (ha : a ∈ X) (hb : b ∈ Y) (hc : c ∈ P) :
    IsExchange K ((X ∪ Y ∪ P) \ {a, b, c}) a b := by
  have hab : a ≠ b := fun e => Finset.disjoint_left.1 h.disjoint_left_right ha (e ▸ hb)
  have hac : a ≠ c := fun e => Finset.disjoint_left.1 h.disjoint_left ha (e ▸ hc)
  have hbc : b ≠ c := fun e => Finset.disjoint_left.1 h.disjoint_right hb (e ▸ hc)
  have free : ∀ x ∈ X ∪ Y ∪ P, (x = a ∨ x = b) → ¬ IsSpanned K ((X ∪ Y ∪ P) \ {a, b, c}) x := by
    rintro x hx hxab ⟨Z, hZ, hxZ, hs⟩
    have hsub : Z ⊆ X ∪ Y ∪ P := hs.trans (Finset.insert_subset hx Finset.sdiff_subset)
    have hno : ∀ y ∈ ({a, b, c} : Finset E), y ≠ x → y ∉ Z := fun y hy hyx hyZ => by
      rcases Finset.mem_insert.1 (hs hyZ) with e | e
      · exact hyx e
      · exact (Finset.mem_sdiff.1 e).2 hy
    rcases hxab with rfl | rfl <;> rcases h.eq_or Z hZ hsub ⟨x, hxZ⟩ with e | e | e
    · exact hno b (by simp) hab.symm (e ▸ Finset.mem_union_right _ hb)
    · exact hno c (by simp) hac.symm (e ▸ Finset.mem_union_right _ hc)
    · exact hno c (by simp) hac.symm (e ▸ Finset.mem_union_right _ hc)
    · exact hno a (by simp) hab (e ▸ Finset.mem_union_left _ ha)
    · exact hno c (by simp) hbc.symm (e ▸ Finset.mem_union_right _ hc)
    · exact hno c (by simp) hbc.symm (e ▸ Finset.mem_union_right _ hc)
  refine ⟨by simp, by simp, hab, free a (by simp [ha]) (Or.inl rfl),
    free b (by simp [hb]) (Or.inr rfl), X ∪ Y, h.mem_left_right, Finset.mem_union_right _ hb,
    fun x hx => ?_⟩
  have hxc : x ≠ c := by
    rintro rfl
    rcases Finset.mem_union.1 hx with hx | hy
    · exact Finset.disjoint_left.1 h.disjoint_left hx hc
    · exact Finset.disjoint_left.1 h.disjoint_right hy hc
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  rw [Finset.mem_union] at hx
  simp only [Finset.mem_union, hxc, or_false]
  tauto

end IsTheta

/-- A theta graph at two circuits that meet. -/
theorem exists_isTheta (hK : ∀ X Y, K X → K Y → K (X ∆ Y)) {C D : Finset E} (hC : IsCircuit K C)
    (hD : IsCircuit K D) (hne : C ≠ D) (hm : (C ∩ D).Nonempty) :
    ∃ X Y P, IsTheta K X Y P ∧ X ∪ Y = C ∧ P ⊆ D := by
  classical
  have hDC : (D \ C).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h => hne (hC.eq_of_subset hD.1.1 hD.1.2 h).symm
  let S : Finset (Finset E) :=
    (C ∪ D).powerset.filter fun Z => K Z ∧ (Z \ C).Nonempty
  obtain ⟨Z, hZS, hmin⟩ := S.exists_min_image (fun Z => (Z \ C).card)
    ⟨D, by simp [S, hD.1.1, hDC]⟩
  obtain ⟨hZs, hZ, hP⟩ : Z ⊆ C ∪ D ∧ K Z ∧ (Z \ C).Nonempty := by
    simpa [S] using hZS
  have hPD : Z \ C ⊆ D := fun x hx => by
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    exact (Finset.mem_union.1 (hZs hx1)).resolve_left hx2
  have hnot : ¬ K (Z \ C) := fun hh => by
    obtain ⟨x, hx⟩ := hm
    have e := hD.eq_of_subset hh hP hPD
    exact (Finset.mem_sdiff.1 (e ▸ (Finset.mem_inter.1 hx).2)).2 (Finset.mem_inter.1 hx).1
  have hXP : C ∩ Z ∪ Z \ C = Z := by ext x; simp; tauto
  have hXY : C ∩ Z ∪ C \ Z = C := by ext x; simp; tauto
  have hYP : C \ Z ∪ Z \ C = C ∆ Z := rfl
  refine ⟨C ∩ Z, C \ Z, Z \ C, ⟨?_, ?_, hP, ?_, ?_, ?_, by rw [hXY]; exact hC.1.1,
    by rw [hXP]; exact hZ, by rw [hYP]; exact hK _ _ hC.1.1 hZ, fun W hW hs hWne => ?_⟩, hXY, hPD⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e, Finset.empty_union] at hXP
    exact hnot (hXP.symm ▸ hZ)
  · rw [Finset.sdiff_nonempty]
    intro hs
    have e : C ∆ Z = Z \ C := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      have := @hs x
      tauto
    exact hnot (e ▸ hK _ _ hC.1.1 hZ)
  all_goals try
    simp only [Finset.disjoint_left, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hXY, hXP, hYP]
  rw [hXY] at hs
  by_cases hWC : W ⊆ C
  · exact Or.inl (hC.eq_of_subset hW hWne hWC)
  have hWP : W \ C = Z \ C := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (hmin W ?_)
    · obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      exact (Finset.mem_union.1 (hs hx1)).resolve_left hx2
    · simp only [S, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hs.trans (Finset.union_subset Finset.subset_union_left
        (hPD.trans Finset.subset_union_right)), hW, Finset.sdiff_nonempty.2 hWC⟩
  have hsub : W ∆ Z ⊆ C := fun x hx => by
    by_contra hxC
    have := Finset.ext_iff.1 hWP x
    simp only [Finset.mem_sdiff, hxC, not_false_eq_true, and_true] at this
    simp only [Finset.mem_symmDiff, this] at hx
    tauto
  rcases (W ∆ Z).eq_empty_or_nonempty with e | e
  · exact Or.inr (Or.inl (symmDiff_eq_bot.1 e))
  · refine Or.inr (Or.inr ?_)
    rw [← hC.eq_of_subset (hK _ _ hW hZ) e hsub, symmDiff_symmDiff_cancel_right]

variable (K) in
/-- A circuit of two colours on which `φ` takes the value `t`. -/
def HasValue (σ : E → Bool) (φ : Finset E → E → E → ZMod 2) (C : Finset E) (t : ZMod 2) : Prop :=
  IsCircuit K C ∧ ∃ a ∈ C, ∃ b ∈ C, σ a ≠ σ b ∧ φ (C \ {a, b}) a b = t

variable (K) in
/-- A function on exchanges of two colours with vanishing sums over cubes. -/
structure IsExchangeCocycle (σ : E → Bool) (φ : Finset E → E → E → ZMod 2) : Prop where
  symm : ∀ A a b, φ A a b = φ A b a
  support : ∀ A a b, φ A a b ≠ 0 → IsExchange K A a b ∧ σ a ≠ σ b
  cube : ∀ A a b c, a ≠ b → a ≠ c → b ≠ c → a ∉ A → b ∉ A → c ∉ A →
    φ A a b + φ (insert c A) a b + φ A a c + φ (insert b A) a c + φ A b c +
      φ (insert a A) b c = 0

variable {σ : E → Bool} {φ : Finset E → E → E → ZMod 2}

namespace IsExchangeCocycle

variable (h : IsExchangeCocycle K σ φ)
include h

/-- Nothing but exchanges carries a value. -/
theorem eq_zero {A : Finset E} {a b : E} (hn : ¬ IsExchange K A a b) : φ A a b = 0 :=
  by_contra fun e => hn (h.support A a b e).1

/-- Two elements of one colour carry no value. -/
theorem eq_zero_of_colour {A : Finset E} {a b : E} (hσ : σ a = σ b) : φ A a b = 0 :=
  by_contra fun e => (h.support A a b e).2 hσ

/-- **The value of an exchange does not depend on the set it is read over.** -/
theorem eq_of_subset {A B : Finset E} {a b : E} (hA : IsExchange K A a b)
    (hB : IsExchange K B a b) (hAB : A ⊆ B) : φ A a b = φ B a b := by
  induction hn : (B \ A).card generalizing A with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    rw [subset_antisymm hAB hn]
  | succ n ih =>
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    obtain ⟨hcB, hcA⟩ := Finset.mem_sdiff.1 hc
    obtain ⟨haA, hbA, hab, hna, hnb, hspan⟩ := hA
    obtain ⟨haB, hbB, -, hnaB, hnbB, -⟩ := hB
    have hac : a ≠ c := fun e => haB (e ▸ hcB)
    have hbc : b ≠ c := fun e => hbB (e ▸ hcB)
    have hsub : insert c A ⊆ B := Finset.insert_subset hcB hAB
    have hA' : IsExchange K (insert c A) a b := ⟨by simp [haA, hac], by simp [hbA, hbc], hab,
      fun e => hnaB (e.mono hsub), fun e => hnbB (e.mono hsub),
      hspan.mono (Finset.insert_subset_insert a (Finset.subset_insert c A))⟩
    have e := h.cube A a b c hab hac hbc haA hbA hcA
    rw [h.eq_zero (a := a) (b := c) (A := A) fun e => hnaB (e.symm.2.2.2.2.2.mono hsub),
      h.eq_zero (a := a) (b := c) (A := insert b A) fun e =>
        e.2.2.2.1 (IsExchange.symm ⟨haA, hbA, hab, hna, hnb, hspan⟩).2.2.2.2.2,
      h.eq_zero (a := b) (b := c) (A := A) fun e => hnbB (e.symm.2.2.2.2.2.mono hsub),
      h.eq_zero (a := b) (b := c) (A := insert a A) fun e => e.2.2.2.1 hspan] at e
    simp only [add_zero] at e
    rw [CharTwo.add_eq_zero.1 e]
    refine ih hA' hsub ?_
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem hc]
    omega

/-- The value of an exchange is read on any circuit through it. -/
theorem eq_circuit {A C : Finset E} {a b : E} (hA : IsExchange K A a b) (hC : IsCircuit K C)
    (ha : a ∈ C) (hb : b ∈ C) (hs : C ⊆ insert a (insert b A)) :
    φ (C \ {a, b}) a b = φ A a b :=
  h.eq_of_subset (hC.isExchange ha hb hA.2.2.1) hA fun x hx => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
    have := hs hx.1
    simp only [Finset.mem_insert] at this
    tauto

/-- Along three elements of a circuit the three values sum to zero. -/
theorem series {C : Finset E} {a b c : E} (hC : IsCircuit K C) (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    φ (C \ {a, b}) a b + φ (C \ {a, c}) a c + φ (C \ {b, c}) b c = 0 := by
  set A := C \ {a, b, c}
  have hA : A ⊆ C := Finset.sdiff_subset
  have e := h.cube A a b c hab hac hbc (by simp [A]) (by simp [A]) (by simp [A])
  rw [h.eq_zero (a := a) (b := b) (A := A) fun e => hC.not_isSpanned hb hc
      (by simp [A, hbc.symm, hac.symm]) (Finset.insert_subset ha hA) e.2.2.2.2.2,
    h.eq_zero (a := a) (b := c) (A := A) fun e => hC.not_isSpanned hc hb
      (by simp [A, hbc, hab.symm]) (Finset.insert_subset ha hA) e.2.2.2.2.2,
    h.eq_zero (a := b) (b := c) (A := A) fun e => hC.not_isSpanned hc ha
      (by simp [A, hab, hac]) (Finset.insert_subset hb hA) e.2.2.2.2.2] at e
  simp only [zero_add, add_zero] at e
  have ec : insert c A = C \ {a, b} := by ext x; simp [A]; grind
  have eb : insert b A = C \ {a, c} := by ext x; simp [A]; grind
  have ea : insert a A = C \ {b, c} := by ext x; simp [A]; grind
  rw [ec, eb, ea] at e
  exact e

/-- **A circuit has at most one value.** -/
theorem hasValue_eq {C : Finset E} {t : ZMod 2} (hv : HasValue K σ φ C t) {a b : E} (ha : a ∈ C)
    (hb : b ∈ C) (hσ : σ a ≠ σ b) : φ (C \ {a, b}) a b = t := by
  obtain ⟨hC, a', ha', b', hb', hσ', rfl⟩ := hv
  have step : ∀ {x y z : E}, x ∈ C → y ∈ C → z ∈ C → σ x = σ y → σ x ≠ σ z →
      φ (C \ {x, z}) x z = φ (C \ {y, z}) y z := by
    intro x y z hx hy hz hxy hxz
    rcases eq_or_ne x y with rfl | hne
    · rfl
    have e := h.series hC hx hy hz hne (fun e => hxz (e ▸ rfl)) fun e => hxz (e ▸ hxy)
    rw [h.eq_zero_of_colour hxy, zero_add] at e
    exact CharTwo.add_eq_zero.1 e
  have flip : ∀ x y, φ (C \ {x, y}) x y = φ (C \ {y, x}) y x := fun x y => by
    rw [h.symm, Finset.pair_comm]
  by_cases e : σ a = σ a'
  · rw [step ha ha' hb e hσ, flip, flip a' b']
    exact step hb hb' ha' (colour_eq hσ.symm (e ▸ hσ'.symm)) (e ▸ hσ.symm)
  · have e₁ : σ a = σ b' := colour_eq e hσ'.symm
    rw [step ha hb' hb e₁ hσ, flip]
    exact step hb ha' hb' (colour_eq hσ.symm (Ne.symm e)) (e₁ ▸ hσ.symm)

/-- At a theta graph the three values sum to zero. -/
theorem theta {X Y P : Finset E} (hθ : IsTheta K X Y P) {a b c : E} (ha : a ∈ X) (hb : b ∈ Y)
    (hc : c ∈ P) :
    φ ((X ∪ Y) \ {a, b}) a b + φ ((X ∪ P) \ {a, c}) a c + φ ((Y ∪ P) \ {b, c}) b c = 0 := by
  set A := (X ∪ Y ∪ P) \ {a, b, c} with hA
  have hab : a ≠ b := fun e => Finset.disjoint_left.1 hθ.disjoint_left_right ha (e ▸ hb)
  have hac : a ≠ c := fun e => Finset.disjoint_left.1 hθ.disjoint_left ha (e ▸ hc)
  have hbc : b ≠ c := fun e => Finset.disjoint_left.1 hθ.disjoint_right hb (e ▸ hc)
  have h₁ : IsExchange K A a b := hθ.isExchange ha hb hc
  have h₂ : IsExchange K A a c := by
    have := hθ.rotate.isExchange ha hc hb
    rwa [Finset.union_right_comm, Finset.pair_comm c b] at this
  have h₃ : IsExchange K A b c := by
    have := hθ.swap.rotate.isExchange hb hc ha
    rwa [show (Y ∪ P ∪ X) \ ({b, c, a} : Finset E) = A from by ext x; simp [A]; tauto] at this
  have e := h.cube A a b c hab hac hbc (by simp [A]) (by simp [A]) (by simp [A])
  rw [h.eq_zero (a := a) (b := b) (A := insert c A) fun e => e.2.2.2.1 h₂.symm.2.2.2.2.2,
    h.eq_zero (a := a) (b := c) (A := insert b A) fun e => e.2.2.2.1 h₁.symm.2.2.2.2.2,
    h.eq_zero (a := b) (b := c) (A := insert a A) fun e => e.2.2.2.1 h₁.2.2.2.2.2] at e
  simp only [add_zero] at e
  have sub : ∀ {U : Finset E} {u v w : E}, U ⊆ X ∪ Y ∪ P → w ∉ U →
      ({u, v, w} : Finset E) = {a, b, c} → U ⊆ insert u (insert v A) := by
    intro U u v w hU hw he x hx
    have := Finset.ext_iff.1 he x
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [A, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    have h1 := hU hx
    have h2 : x ≠ w := fun e => hw (e ▸ hx)
    tauto
  have hc' : c ∉ X ∪ Y := by
    simp [Finset.disjoint_right.1 hθ.disjoint_left hc, Finset.disjoint_right.1 hθ.disjoint_right hc]
  have hb' : b ∉ X ∪ P := by
    simp [Finset.disjoint_right.1 hθ.disjoint_left_right hb,
      Finset.disjoint_left.1 hθ.disjoint_right hb]
  have ha' : a ∉ Y ∪ P := by
    simp [Finset.disjoint_left.1 hθ.disjoint_left_right ha,
      Finset.disjoint_left.1 hθ.disjoint_left ha]
  rw [h.eq_circuit h₁ hθ.isCircuit (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
      (sub (by intro x; simp; tauto) hc' rfl),
    h.eq_circuit h₂ hθ.rotate.isCircuit (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hc)
      (sub (by intro x; simp; tauto) hb' (by ext x; simp; tauto)),
    h.eq_circuit h₃ hθ.swap.rotate.isCircuit (Finset.mem_union_left _ hb)
      (Finset.mem_union_right _ hc) (sub (by intro x; simp; tauto) ha' (by ext x; simp; tauto))]
  exact e

/-- **The two values at a theta graph agree.** -/
theorem eq_of_theta {X Y P : Finset E} (hθ : IsTheta K X Y P) {t t' : ZMod 2}
    (ht : HasValue K σ φ (X ∪ Y) t) (ht' : HasValue K σ φ (X ∪ P) t') : t = t' := by
  have val : ∀ {a b c}, a ∈ X → b ∈ Y → c ∈ P → σ a ≠ σ b → σ a ≠ σ c → t = t' := by
    intro a b c ha hb hc hab hac
    have e := h.theta hθ ha hb hc
    rw [h.hasValue_eq ht (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) hab,
      h.hasValue_eq ht' (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hc) hac,
      h.eq_zero_of_colour (a := b) (b := c) (colour_eq hab.symm hac.symm), add_zero] at e
    exact CharTwo.add_eq_zero.1 e
  by_cases hX : ∀ a ∈ X, ∀ a' ∈ X, σ a = σ a'
  · obtain ⟨a, ha⟩ := hθ.left
    have pick : ∀ {U : Finset E} {s}, HasValue K σ φ (X ∪ U) s → ∃ b ∈ U, σ a ≠ σ b := by
      rintro U s ⟨-, x, hx, y, hy, hxy, -⟩
      by_contra hn
      push Not at hn
      have : ∀ z ∈ X ∪ U, σ a = σ z := fun z hz =>
        (Finset.mem_union.1 hz).elim (hX a ha z) (hn z)
      exact hxy ((this x hx).symm.trans (this y hy))
    obtain ⟨b, hb, hab⟩ := pick ht
    obtain ⟨c, hc, hac⟩ := pick ht'
    exact val ha hb hc hab hac
  push Not at hX
  obtain ⟨a, ha, a', ha', haa⟩ := hX
  by_cases hbc : ∃ b ∈ Y, ∃ c ∈ P, σ b = σ c
  · obtain ⟨b, hb, c, hc, e⟩ := hbc
    rcases Bool.eq_or_eq_not (σ a) (σ b) with e' | e'
    · exact val ha' hb hc (fun x => haa (e'.trans x.symm)) fun x =>
        haa (e'.trans (e.trans x.symm))
    · exact val ha hb hc (by rw [e']; simp) (by rw [e', ← e]; simp)
  push Not at hbc
  obtain ⟨b, hb⟩ := hθ.right
  obtain ⟨c, hc⟩ := hθ.middle
  have hσ := hbc b hb c hc
  -- one of the two colours makes the first circuit drop out, the other the second
  have key : ∀ {x y}, x ∈ X → y ∈ X → σ x ≠ σ b → σ y ≠ σ c → t = t' := by
    intro x y hx hy hxb hyc
    have e := h.theta hθ hx hb hc
    have e' := h.theta hθ hy hb hc
    rw [h.hasValue_eq ht (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hb) hxb,
      h.eq_zero_of_colour (a := x) (b := c) (colour_eq hxb hσ.symm), add_zero] at e
    rw [h.hasValue_eq ht' (Finset.mem_union_left _ hy) (Finset.mem_union_right _ hc) hyc,
      h.eq_zero_of_colour (a := y) (b := b) (colour_eq hyc hσ), zero_add] at e'
    exact (CharTwo.add_eq_zero.1 e).trans (CharTwo.add_eq_zero.1 e').symm
  rcases Bool.eq_or_eq_not (σ a) (σ b) with e | e
  · exact key ha' ha (fun x => haa (e.trans x.symm)) (by rw [e]; exact hσ)
  · have hab : σ a ≠ σ b := by rw [e]; simp
    exact key ha ha' hab (colour_eq haa.symm hab.symm ▸ hσ)

/-- **Circuits that meet have one value.** -/
theorem eq_of_meet (hK : ∀ X Y, K X → K Y → K (X ∆ Y)) {C D : Finset E} {t t' : ZMod 2}
    (ht : HasValue K σ φ C t) (ht' : HasValue K σ φ D t') (hm : (C ∩ D).Nonempty) : t = t' := by
  induction hn : (C \ D).card using Nat.strong_induction_on generalizing C t with
  | _ n ih =>
  subst hn
  rcases eq_or_ne C D with rfl | hne
  · obtain ⟨-, a, ha, b, hb, hσ, rfl⟩ := ht
    exact h.hasValue_eq ht' ha hb hσ
  obtain ⟨X, Y, P, hθ, rfl, hPD⟩ := exists_isTheta hK ht.1 ht'.1 hne hm
  clear hm hne
  obtain ⟨p, hp⟩ := hθ.middle
  by_cases hX : X ⊆ D
  · have e := ht'.1.eq_of_subset hθ.mem_left ⟨p, by simp [hp]⟩ (Finset.union_subset hX hPD)
    exact h.eq_of_theta hθ ht (e ▸ ht')
  by_cases hY : Y ⊆ D
  · have e := ht'.1.eq_of_subset hθ.mem_right ⟨p, by simp [hp]⟩ (Finset.union_subset hY hPD)
    exact h.eq_of_theta hθ.swap (Finset.union_comm X Y ▸ ht) (e ▸ ht')
  wlog hXP : ∃ a ∈ X ∪ P, σ a ≠ σ p generalizing X Y
  · refine this Y X hθ.swap (by rwa [Finset.union_comm]) (by rwa [Finset.union_comm]) hY hX ?_
    by_contra hYP
    push Not at hXP hYP
    obtain ⟨-, a, ha, b, hb, hσ, -⟩ := ht
    have e : ∀ z ∈ X ∪ Y, σ z = σ p := fun z hz => (Finset.mem_union.1 hz).elim
      (fun hz => hXP z (Finset.mem_union_left _ hz)) fun hz => hYP z (Finset.mem_union_left _ hz)
    exact hσ ((e a ha).trans (e b hb).symm)
  obtain ⟨a, ha, hσ⟩ := hXP
  have hv : HasValue K σ φ (X ∪ P) (φ ((X ∪ P) \ {a, p}) a p) :=
    ⟨hθ.rotate.isCircuit, a, ha, p, by simp [hp], hσ, rfl⟩
  exact (h.eq_of_theta hθ ht hv).trans
    (ih _ (hθ.card_sdiff_lt hPD hY) hv ⟨p, by simp [hp, hPD hp]⟩ rfl)

/-- A circuit of one colour that meets a circuit with a value is covered by such circuits. -/
theorem exists_hasValue (hK : ∀ X Y, K X → K Y → K (X ∆ Y)) {C D : Finset E} {t : ZMod 2}
    (hC : IsCircuit K C) (hmono : ∀ a ∈ C, ∀ b ∈ C, σ a = σ b) (ht : HasValue K σ φ D t)
    (hm : (C ∩ D).Nonempty) {a : E} (ha : a ∈ C) : ∃ W, HasValue K σ φ W t ∧ a ∈ W := by
  induction hn : (C \ D).card using Nat.strong_induction_on generalizing C a with
  | _ n ih =>
  subst hn
  have hmixed : ¬ ∀ x ∈ D, ∀ y ∈ D, σ x = σ y := fun e => by
    obtain ⟨-, x, hx, y, hy, hσ, -⟩ := ht
    exact hσ (e x hx y hy)
  obtain ⟨X, Y, P, hθ, rfl, hPD⟩ := exists_isTheta hK hC ht.1 (fun e => hmixed (e ▸ hmono)) hm
  clear hm hC
  wlog haX : a ∈ X generalizing X Y
  · refine this Y X hθ.swap ?_ ?_ ?_ ((Finset.mem_union.1 ha).resolve_left haX)
    · rwa [Finset.union_comm]
    · rwa [Finset.union_comm]
    · rwa [Finset.union_comm]
  obtain ⟨p, hp⟩ := hθ.middle
  have haP : a ∈ X ∪ P := Finset.mem_union_left _ haX
  have hmeet : ((X ∪ P) ∩ D).Nonempty := ⟨p, by simp [hp, hPD hp]⟩
  by_cases hXP : ∀ x ∈ X ∪ P, σ x = σ p
  · have hY : ¬ Y ⊆ D := fun hY => hmixed (by
      have e := ht.1.eq_of_subset hθ.mem_right ⟨p, by simp [hp]⟩ (Finset.union_subset hY hPD)
      have : ∀ x ∈ D, σ x = σ p := by
        rw [← e]
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact (hmono x (Finset.mem_union_right _ hx) a ha).trans (hXP a haP)
        · exact hXP x (Finset.mem_union_right _ hx)
      exact fun x hx y hy => (this x hx).trans (this y hy).symm)
    exact ih _ (hθ.card_sdiff_lt hPD hY) hθ.rotate.isCircuit
      (fun x hx y hy => (hXP x hx).trans (hXP y hy).symm) hmeet haP rfl
  · push Not at hXP
    obtain ⟨x, hx, hσ⟩ := hXP
    have hv : HasValue K σ φ (X ∪ P) (φ ((X ∪ P) \ {x, p}) x p) :=
      ⟨hθ.rotate.isCircuit, x, hx, p, by simp [hp], hσ, rfl⟩
    exact ⟨X ∪ P, h.eq_of_meet hK hv ht hmeet ▸ hv, haP⟩

end IsExchangeCocycle

/-- **A cocycle on exchanges is the indicator of a union of components**: of a set that meets
every member of `K` in a member of `K`. -/
theorem exists_cocycle_support [Fintype E] (h0 : K ∅) (hK : ∀ X Y, K X → K Y → K (X ∆ Y))
    (h : IsExchangeCocycle K σ φ) :
    ∃ T : Finset E, (∀ Z, K Z → K (Z ∩ T)) ∧ ∀ A a b, IsExchange K A a b →
      (b ∈ T ↔ a ∈ T) ∧ (σ a ≠ σ b → (φ A a b = 1 ↔ a ∈ T)) := by
  classical
  let T : Finset E := Finset.univ.filter fun a => ∃ W, HasValue K σ φ W 1 ∧ a ∈ W
  have hT : ∀ {x}, x ∈ T ↔ ∃ W, HasValue K σ φ W 1 ∧ x ∈ W := by simp [T]
  have const : ∀ {C}, IsCircuit K C → ∀ {a b}, a ∈ C → b ∈ C → a ∈ T → b ∈ T := by
    intro C hC a b ha hb hTa
    obtain ⟨W, hW, haW⟩ := hT.1 hTa
    by_cases hmono : ∀ x ∈ C, ∀ y ∈ C, σ x = σ y
    · exact hT.2 (h.exists_hasValue hK hC hmono hW ⟨a, by simp [ha, haW]⟩ hb)
    push Not at hmono
    obtain ⟨x, hx, y, hy, hσ⟩ := hmono
    have e := h.eq_of_meet hK (t := φ (C \ {x, y}) x y) ⟨hC, x, hx, y, hy, hσ, rfl⟩ hW
      ⟨a, by simp [ha, haW]⟩
    exact hT.2 ⟨C, ⟨hC, x, hx, y, hy, hσ, e⟩, hb⟩
  refine ⟨T, fun Z hZ => ?_, fun A a b hA => ?_⟩
  · induction Z using Finset.strongInduction with
    | H Z ih =>
      rcases Z.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simpa using h0
      obtain ⟨C, hC, haC, hCZ⟩ := exists_isCircuit_mem hK hZ ha
      have hrest : Z ∆ C ⊂ Z := by
        refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨a, ha, ?_⟩
        · rcases Finset.mem_symmDiff.1 hx with h' | h'
          · exact h'.1
          · exact hCZ h'.1
        · simp [Finset.mem_symmDiff, ha, haC]
      have hCT : K (C ∩ T) := by
        by_cases haT : a ∈ T
        · rw [Finset.inter_eq_left.2 fun x hx => const hC haC hx haT]
          exact hC.1.1
        · rw [Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_left.2 fun x hx hxT =>
            haT (const hC hx haC hxT))]
          exact h0
      have e : Z ∩ T = ((Z ∆ C) ∩ T) ∆ (C ∩ T) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_symmDiff]
        have := @hCZ x
        tauto
      rw [e]
      exact hK _ _ (ih _ hrest (hK _ _ hZ hC.1.1)) hCT
  · obtain ⟨Z, hZ, haZ, hbZ, hs⟩ := hA.exists_mem
    obtain ⟨C, hC, haC, hCZ⟩ := exists_isCircuit_mem hK hZ haZ
    have hbC : b ∈ C := by
      by_contra hb
      refine hA.2.2.2.1 ⟨C, hC.1.1, haC, fun x hx => ?_⟩
      have := hs (hCZ hx)
      have hxb : x ≠ b := fun e => hb (e ▸ hx)
      simp only [Finset.mem_insert, hxb, false_or] at this ⊢
      exact this
    refine ⟨⟨const hC hbC haC, const hC haC hbC⟩, fun hσ => ?_⟩
    have e := h.eq_circuit hA hC haC hbC (hCZ.trans hs)
    refine ⟨fun e1 => hT.2 ⟨C, ⟨hC, a, haC, b, hbC, hσ, e.trans e1⟩, haC⟩, fun ha => ?_⟩
    obtain ⟨W, hW, haW⟩ := hT.1 ha
    exact h.eq_of_meet hK ⟨hC, a, haC, b, hbC, hσ, e⟩ hW ⟨a, by simp [haC, haW]⟩

end KhovanovOdd
