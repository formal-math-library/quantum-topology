/-
The intersection graph of a standard basis all of whose vectors are just right.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Tactic.WLOG

/-!
# Just right standard bases

A standard basis in which every vector is just right is a function `low` on the indices `1, …, n`:
the vector of index `j` is `-e_j + e_{j-1} + ⋯ + e_{low j}`, of norm `j - low j + 1`.  Two of them
pair non-trivially exactly if the indices are related by `JustRight.Adj`.  When the lattice
spanned is a sum of linear lattices and every vector is unbreakable, this pairing graph is the
intersection graph of intervals, and the facts about it that Sections 5 and 6 of Greene's paper
on the lens space realisation problem use are collected in `JustRight.IsIntersectionGraph`.

## Main definitions

* `Greene.JustRight.Big`, `Adj`, `Reach`: norm at least three, adjacency, connection within an
  initial segment.
* `Greene.JustRight.IsExpansion`: the step of Greene's Definition 5.4.
* `Greene.JustRight.IsIntersectionGraph`: the properties of the graph.

## Main statements

* `Greene.JustRight.IsIntersectionGraph.reach_one_or_first`: every index reaches `1` or the first
  vector of norm at least three, through smaller indices.
* `Greene.JustRight.IsIntersectionGraph.of_triangle`: the shape of a triangle.
-/

namespace Greene.JustRight

variable (low : ℕ → ℕ)

/-- The vector of index `j` has norm at least three. -/
def Big (j : ℕ) : Prop := low j + 2 ≤ j

/-- The vector of index `j` pairs non-trivially with that of the smaller index `i`. -/
def AdjLt (i j : ℕ) : Prop := i < j ∧ (low j = i ∨ (low j + 2 ≤ i ∧ low i + 2 ≤ i))

/-- Two vectors pair non-trivially. -/
def Adj (i j : ℕ) : Prop := AdjLt low i j ∨ AdjLt low j i

/-- Adjacency inside the indices `1, …, m`. -/
def AdjWithin (m i j : ℕ) : Prop := 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ m ∧ Adj low i j

/-- Connection inside the indices `1, …, m`. -/
def Reach (m i j : ℕ) : Prop := Relation.ReflTransGen (AdjWithin low m) i j

/-- The vector of index `j` is an expansion: it has norm two, or the vector after its first
support index has norm at least three and all later smaller ones have norm two. -/
def IsExpansion (j : ℕ) : Prop :=
  low j + 1 = j ∨
    (Big low j ∧ Big low (low j + 1) ∧ ∀ i, low j + 1 < i → i < j → low i + 1 = i)

variable {low}

/-- Adjacency is symmetric. -/
theorem Adj.symm {i j : ℕ} (h : Adj low i j) : Adj low j i := h.elim Or.inr Or.inl

/-- Adjacency with a larger index. -/
theorem adj_of_lt {i j : ℕ} (h : i < j)
    (h' : low j = i ∨ (low j + 2 ≤ i ∧ low i + 2 ≤ i)) : Adj low i j :=
  Or.inl ⟨h, h'⟩

/-- A vector is adjacent to the one at its first support index. -/
theorem adj_low {j : ℕ} (h : low j < j) : Adj low (low j) j := adj_of_lt h (Or.inl rfl)

/-- Adjacency with a larger index, unfolded. -/
theorem Adj.of_lt {i j : ℕ} (h : Adj low i j) (hij : i < j) :
    low j = i ∨ (low j + 2 ≤ i ∧ low i + 2 ≤ i) := by
  rcases h with h | h
  · exact h.2
  · exact absurd h.1 (by omega)

/-- Connection is symmetric. -/
theorem Reach.symm {m i j : ℕ} (h : Reach low m i j) : Reach low m j i := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩ ih

/-- Connection is transitive. -/
theorem Reach.trans {m i j l : ℕ} (h : Reach low m i j) (h' : Reach low m j l) :
    Reach low m i l :=
  Relation.ReflTransGen.trans h h'

/-- Connection grows with the segment. -/
theorem Reach.mono {m m' i j : ℕ} (hm : m ≤ m') (h : Reach low m i j) : Reach low m' i j := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨h.1, h.2.1.trans hm, h.2.2.1, h.2.2.2.1.trans hm, h.2.2.2.2⟩

/-- Adjacent indices of a segment are connected in it. -/
theorem Reach.of_adj {m i j : ℕ} (h : Adj low i j) (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j)
    (hjm : j ≤ m) : Reach low m i j :=
  .single ⟨hi, him, hj, hjm, h⟩

/-- An index is connected to the smaller indices of its run of vectors of norm two. -/
theorem reach_of_run {m a : ℕ} (ha : 1 ≤ a) :
    ∀ b, a ≤ b → b ≤ m → (∀ x, a < x → x ≤ b → low x + 1 = x) → Reach low m b a := by
  intro b
  induction b with
  | zero => intros; omega
  | succ b ih =>
    intro hab hbm hrun
    rcases hab.eq_or_lt with rfl | hlt
    · exact .refl
    · have h := hrun (b + 1) hlt le_rfl
      refine .head ⟨by omega, hbm, by omega, by omega, ?_⟩
        (ih (by omega) (by omega) fun x hx hxb => hrun x hx (by omega))
      exact (adj_of_lt (j := b + 1) (Nat.lt_succ_self b) (Or.inl (by omega))).symm

/-- The properties of the graph of a just right standard basis of unbreakable vectors of a sum of
linear lattices: the first support index is smaller, two vectors of norm at least three pair to at
most one, the graph has no claw, no triangle of three vectors of norm at least three, no run of
vectors of norm two next to three vectors of norm at least three, and two neighbours of the
largest index of a segment that are connected below it are adjacent. -/
structure IsIntersectionGraph (low : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The support of a vector begins below its index. -/
  low_lt : ∀ j, 1 ≤ j → j ≤ n → low j < j
  /-- Vectors of norm at least three pair to at most one. -/
  pairing : ∀ i j, 1 ≤ i → i < j → j ≤ n → low j + 2 ≤ i → low i + 2 ≤ i →
    low j + 2 = i ∨ low i + 2 = i
  /-- There is no claw. -/
  no_claw : ∀ c a b d, (1 ≤ c ∧ c ≤ n) → (1 ≤ a ∧ a ≤ n) → (1 ≤ b ∧ b ≤ n) → (1 ≤ d ∧ d ≤ n) →
    a ≠ b → a ≠ d → b ≠ d → Adj low c a → Adj low c b → Adj low c d →
    Adj low a b ∨ Adj low a d ∨ Adj low b d
  /-- There is no heavy triangle. -/
  no_heavy_triangle : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Big low a → Big low b →
    Big low c → Adj low a b → Adj low a c → Adj low b c → False
  /-- No run of vectors of norm two is next to three vectors of norm at least three. -/
  no_heavy_run : ∀ p q b₁ b₂ b₃, 1 ≤ p → p ≤ q → q ≤ n →
    (∀ x, p ≤ x → x ≤ q → low x + 1 = x) → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    (b₁ ≤ n ∧ Big low b₁ ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj low x b₁) →
    (b₂ ≤ n ∧ Big low b₂ ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj low x b₂) →
    (b₃ ≤ n ∧ Big low b₃ ∧ ∃ x, p ≤ x ∧ x ≤ q ∧ Adj low x b₃) → False
  /-- Connected neighbours of the top of a segment are adjacent. -/
  adj_of_reach : ∀ m a b, m ≤ n → 1 ≤ a → a < m → 1 ≤ b → b < m → a ≠ b →
    Adj low m a → Adj low m b → Reach low (m - 1) a b → Adj low a b

namespace IsIntersectionGraph

variable {n : ℕ}

/-- The vector of index `1` has norm two. -/
theorem low_one (h : IsIntersectionGraph low n) (hn : 1 ≤ n) : low 1 = 0 := by
  have := h.low_lt 1 le_rfl hn
  omega

/-- A vector is of norm two or of norm at least three. -/
theorem small_or_big (h : IsIntersectionGraph low n) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    low j + 1 = j ∨ Big low j := by
  have := h.low_lt j hj hjn
  simp only [Big]
  omega

/-- There is either no vector of norm at least three, or a first one. -/
theorem exists_first_big (h : IsIntersectionGraph low n) :
    (∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) ∨
      ∃ s, 2 ≤ s ∧ s ≤ n ∧ Big low s ∧ ∀ j, 1 ≤ j → j < s → low j + 1 = j := by
  classical
  by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ n ∧ Big low j
  · obtain ⟨s, ⟨-, hsn, hs⟩, hmin⟩ : ∃ s, (1 ≤ s ∧ s ≤ n ∧ Big low s) ∧
        ∀ j, j < s → ¬ (1 ≤ j ∧ j ≤ n ∧ Big low j) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j => Nat.find_min hex⟩
    refine Or.inr ⟨s, by simp only [Big] at hs; omega, hsn, hs, fun j hj hjs => ?_⟩
    exact (h.small_or_big hj (by omega)).resolve_right fun hb => hmin j hjs ⟨hj, by omega, hb⟩
  · exact Or.inl fun j hj hjn =>
      (h.small_or_big hj hjn).resolve_right fun hb => hex ⟨j, hj, hjn, hb⟩

/-- The first vector of norm at least three is supported from `0` or from `1`. -/
theorem low_first (h : IsIntersectionGraph low n) {s : ℕ} (hsn : s ≤ n) (hs : Big low s)
    (hbelow : ∀ j, 1 ≤ j → j < s → low j + 1 = j) : low s = 0 ∨ low s = 1 := by
  simp only [Big] at hs
  by_contra hc
  have h1 := hbelow (low s) (by omega) (by omega)
  have h2 := hbelow (low s + 1) (by omega) (by omega)
  have h3 := hbelow (low s - 1) (by omega) (by omega)
  rcases h.no_claw (low s) (low s - 1) (low s + 1) s ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, hsn⟩ (by omega) (by omega) (by omega)
    (adj_of_lt (by omega) (Or.inl (by omega))).symm (adj_of_lt (by omega) (Or.inl (by omega)))
    (adj_of_lt (by omega) (Or.inl rfl)) with ha | ha | ha <;>
    · rcases ha.of_lt (by omega) with e | ⟨e, e'⟩ <;> omega

/-- Every index reaches `1` or the first vector of norm at least three through smaller indices. -/
theorem reach_one_or_first (h : IsIntersectionGraph low n) {s : ℕ} (hs : Big low s)
    (hbelow : ∀ j, 1 ≤ j → j < s → low j + 1 = j) :
    ∀ i, 1 ≤ i → i ≤ n → Reach low i i 1 ∨ Reach low i i s := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hin
    by_cases h1 : i = 1
    · exact Or.inl (h1 ▸ .refl)
    by_cases h2 : i = s
    · exact Or.inr (h2 ▸ .refl)
    have hlt := h.low_lt i hi hin
    by_cases h0 : low i = 0
    · have hsi : s < i := by
        rcases Nat.lt_or_gt_of_ne h2 with hl | hl
        · have := hbelow i hi hl
          omega
        · exact hl
      simp only [Big] at hs
      exact Or.inr (.of_adj (adj_of_lt hsi (Or.inr ⟨by omega, hs⟩)).symm hi le_rfl (by omega)
        hsi.le)
    · have hstep : Reach low i i (low i) :=
        .of_adj (adj_low hlt).symm hi le_rfl (by omega) hlt.le
      rcases ih (low i) hlt (by omega) (by omega) with h' | h'
      · exact Or.inl (hstep.trans (h'.mono hlt.le))
      · exact Or.inr (hstep.trans (h'.mono hlt.le))

/-- If `1` and the first vector of norm at least three are connected, so are any two indices. -/
theorem reach_of_reach_one_first (h : IsIntersectionGraph low n) {s m : ℕ}
    (hs : Big low s) (hbelow : ∀ j, 1 ≤ j → j < s → low j + 1 = j) (hr : Reach low m 1 s)
    (hmn : m ≤ n) {i j : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    Reach low m i j := by
  have key : ∀ x, 1 ≤ x → x ≤ m → Reach low m x 1 := fun x hx hxm =>
    (h.reach_one_or_first hs hbelow x hx (by omega)).elim (·.mono hxm)
      fun h' => (h'.mono hxm).trans hr.symm
  exact (key i hi him).trans (key j hj hjm).symm

/-- In a triangle `i < j < m` the smallest vector has norm two, the other two are supported from
`i`, `j = i + 2`, and every vector below `i` has norm two. -/
theorem of_triangle (h : IsIntersectionGraph low n) {i j m : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjm : j < m) (hmn : m ≤ n) (hij' : Adj low i j) (him' : Adj low i m)
    (hjm' : Adj low j m) :
    low i + 1 = i ∧ low j = i ∧ low m = i ∧ j = i + 2 ∧
      ∀ l, 1 ≤ l → l ≤ i → low l + 1 = l := by
  have hnb : ¬ (Big low i ∧ Big low j ∧ Big low m) := fun ⟨a, b, c⟩ =>
    h.no_heavy_triangle i j m hi hij hjm hmn a b c hij' him' hjm'
  have e1 := hij'.of_lt hij
  have e2 := him'.of_lt (hij.trans hjm)
  have e3 := hjm'.of_lt hjm
  have hpi : low i + 1 = i := by
    rcases h.small_or_big hi (by omega) with hs | hb
    · exact hs
    · exfalso
      refine hnb ⟨hb, ?_, ?_⟩ <;> simp only [Big] at * <;> omega
  have hj' : low j = i := by omega
  have hm' : low m = i := by omega
  have hp := h.pairing j m (by omega) hjm hmn
  have hj2 : j = i + 2 := by omega
  refine ⟨hpi, hj', hm', hj2, fun l hl hli => ?_⟩
  by_contra hsmall
  have hex : ∃ d, d ≤ i ∧ low (i - d) + 1 ≠ i - d := ⟨i - l, by omega, by
    rwa [show i - (i - l) = l by omega]⟩
  obtain ⟨hdi, hd⟩ := Nat.find_spec hex
  have hmax : ∀ x, i - Nat.find hex < x → x ≤ i → low x + 1 = x := fun x hx hxi => by
    by_contra hne
    exact Nat.find_min hex (m := i - x) (by omega)
      ⟨by omega, by rwa [show i - (i - x) = x by omega]⟩
  have hdl : Nat.find hex ≤ i - l := Nat.find_le ⟨by omega, by
    rwa [show i - (i - l) = l by omega]⟩
  have hne : i - Nat.find hex ≠ i := fun e => hd (by rwa [e])
  have hbig : Big low (i - Nat.find hex) :=
    (h.small_or_big (by omega) (by omega)).resolve_left hd
  have hsucc := hmax (i - Nat.find hex + 1) (by omega) (by omega)
  refine h.no_heavy_run (i - Nat.find hex + 1) i (i - Nat.find hex) j m (by omega) (by omega)
    (by omega) (fun x hx hxi => hmax x (by omega) hxi) (by omega) (by omega) (by omega)
    ⟨by omega, hbig, _, le_rfl, by omega,
      (adj_of_lt (i := i - Nat.find hex) (by omega) (Or.inl (by omega))).symm⟩
    ⟨by omega, by simp only [Big]; omega, i, by omega, le_rfl, hij'⟩
    ⟨hmn, by simp only [Big]; omega, i, by omega, le_rfl, him'⟩

/-- An initial segment of such a graph is such a graph. -/
theorem mono (h : IsIntersectionGraph low n) {m : ℕ} (hmn : m ≤ n) :
    IsIntersectionGraph low m where
  low_lt j hj hjm := h.low_lt j hj (hjm.trans hmn)
  pairing i j hi hij hjm := h.pairing i j hi hij (hjm.trans hmn)
  no_claw c a b d hc ha hb hd := h.no_claw c a b d ⟨hc.1, hc.2.trans hmn⟩
    ⟨ha.1, ha.2.trans hmn⟩ ⟨hb.1, hb.2.trans hmn⟩ ⟨hd.1, hd.2.trans hmn⟩
  no_heavy_triangle a b c ha hab hbc hcm := h.no_heavy_triangle a b c ha hab hbc (hcm.trans hmn)
  no_heavy_run p q b₁ b₂ b₃ hp hpq hqm hr h12 h13 h23 k₁ k₂ k₃ :=
    h.no_heavy_run p q b₁ b₂ b₃ hp hpq (hqm.trans hmn) hr h12 h13 h23
      ⟨k₁.1.trans hmn, k₁.2⟩ ⟨k₂.1.trans hmn, k₂.2⟩ ⟨k₃.1.trans hmn, k₃.2⟩
  adj_of_reach j a b hjm := h.adj_of_reach j a b (hjm.trans hmn)

/-- Without triangles no index has three neighbours. -/
theorem not_three_adj (h : IsIntersectionGraph low n)
    (htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c → Adj low b c →
      False)
    {c a b d : ℕ} (hc : 1 ≤ c ∧ c ≤ n) (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (hd : 1 ≤ d ∧ d ≤ n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (h1 : Adj low c a)
    (h2 : Adj low c b) (h3 : Adj low c d) : False := by
  have key : ∀ x y, 1 ≤ x ∧ x ≤ n → 1 ≤ y ∧ y ≤ n → x ≠ y → Adj low c x → Adj low c y →
      Adj low x y → False := by
    intro x y hx hy hxy hcx hcy hxy'
    have hcx' : c ≠ x := by rintro rfl; rcases hcx with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    have hcy' : c ≠ y := by rintro rfl; rcases hcy with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    wlog hlt : x < y generalizing x y with H
    · exact H y x hy hx hxy.symm hcy hcx hxy'.symm hcy' hcx' (by omega)
    rcases Nat.lt_or_gt_of_ne hcx' with e | e
    · exact htri c x y hc.1 e hlt hy.2 hcx hcy hxy'
    rcases Nat.lt_or_gt_of_ne hcy' with e' | e'
    · exact htri x c y hx.1 e e' hy.2 hcx.symm hxy' hcy
    · exact htri x y c hx.1 hlt e' hc.2 hxy' hcx.symm hcy.symm
  rcases h.no_claw c a b d hc ha hb hd hab had hbd h1 h2 h3 with e | e | e
  · exact key a b ha hb hab h1 h2 e
  · exact key a d ha hd had h1 h3 e
  · exact key b d hb hd hbd h2 h3 e

end IsIntersectionGraph

end Greene.JustRight
