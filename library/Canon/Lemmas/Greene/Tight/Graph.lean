/-
The intersection graph of a standard basis with a tight vector, given by the other supports.
-/
import Canon.Lemmas.Greene.Gappy.OneGap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Group.Int

/-!
# Pairing graphs with a tight vector

A standard basis with a tight vector of index `t` is given by the supports `supp j` of the other
vectors.  When the lattice is a sum of linear lattices every vector is an interval; `Adj` says
that two intervals abut and `In j` that a vertex of norm at least three of the interval of `j`
lies in that of `t`.  `Tight.IsTightGraph` collects what Section 8 of Greene's paper on the lens
space realisation problem uses about them.

## Main definitions

* `Greene.Tight.tightPairing`, `pair`: the pairings.
* `Greene.Tight.Chain`: a chain of abutting intervals inside a set of indices.
* `Greene.Tight.IsTightGraph`: the properties of the graph.

## Main statements

* `Greene.Tight.IsTightGraph.false_of_gap`: a gap after a just right vector does not occur.
* `Greene.Tight.tightPairing_Ico`: the pairing of a just right vector with the tight one.
-/

namespace Greene.Tight

open Finset Gappy

variable (supp : ℕ → Finset ℕ) (t n : ℕ) (Adj : ℕ → ℕ → Prop) (In : ℕ → Prop)

/-- The pairing of the tight vector with that of index `j ≠ t`. -/
def tightPairing (j : ℕ) : ℤ :=
  ((supp j ∩ range t).card : ℤ) + (if 0 ∈ supp j then 1 else 0) -
    (if j < t ∨ t ∈ supp j then 1 else 0)

/-- The pairing of the vectors of two different indices. -/
def pair (i j : ℕ) : ℤ :=
  if i = t then tightPairing supp t j
  else if j = t then tightPairing supp t i
  else if i < j then pairing supp i j else pairing supp j i

/-- A chain of abutting intervals with indices in `P`. -/
def Chain (P : ℕ → Prop) (a b : ℕ) : Prop :=
  Relation.ReflTransGen (fun x y => Adj x y ∧ P x ∧ P y) a b

/-- An index other than `t` among `1, …, n`. -/
def Other (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ n ∧ j ≠ t

/-- The properties of the intersection graph of a standard basis with tight index `t`. -/
structure IsTightGraph : Prop where
  /-- The tight index is positive. -/
  one_le : 1 ≤ t
  /-- The tight index is one of the indices. -/
  le : t ≤ n
  /-- The support of a vector lies below its index. -/
  lt_of_mem : ∀ j, Other t n j → ∀ i ∈ supp j, i < j
  /-- The support of a vector contains the preceding index. -/
  pred_mem : ∀ j, Other t n j → j - 1 ∈ supp j
  /-- The vector after a gap is tight or has norm at least three. -/
  heavy_of_gap : ∀ j i, Other t n j → i ∈ supp j → i + 1 < j → i + 1 ∉ supp j →
    i + 1 = t ∨ Heavy supp (i + 1)
  /-- Adjacency is symmetric. -/
  symm : ∀ i j, Adj i j → Adj j i
  /-- Adjacent indices are different indices of the basis. -/
  dom : ∀ i j, Adj i j → 1 ≤ i ∧ i ≤ n ∧ i ≠ j
  /-- Among the vectors that are not tight adjacency is non-zero pairing, of absolute value one. -/
  adj_iff : ∀ i j, Other t n i → Other t n j → i ≠ j →
    (Adj i j ↔ pair supp t i j ≠ 0) ∧ |pair supp t i j| ≤ 1
  /-- So it is between the tight vector and one outside its interval. -/
  adj_tight : ∀ j, Other t n j → ¬ In j →
    (Adj t j ↔ tightPairing supp t j ≠ 0) ∧ |tightPairing supp t j| ≤ 1
  /-- A vector inside the tight interval shares an end with it or crosses it. -/
  of_inside : ∀ j, In j → Other t n j ∧ Heavy supp j ∧
    ((Adj t j ∧ tightPairing supp t j = (supp j).card) ∨
      (¬ Adj t j ∧ (tightPairing supp t j = (supp j).card - 1 ∨
        ((supp j).card = 2 ∧ tightPairing supp t j = -1))))
  /-- Lemma 4.3(2). -/
  not_inside_pred_add : ∀ j, j ≤ n → t + 1 < j → supp j = {t, j - 1} → ¬ In j
  /-- Lemma 4.3(3). -/
  not_inside_succ : t + 1 ≤ n → supp (t + 1) = range (t + 1) → t = 1 ∧ ¬ In (t + 1)
  /-- The irreducibility of `v_j - v_t` in part (c) of Lemma 8.4. -/
  not_inside_three : ∀ j m, j ≤ n → t < m → m + 1 < j →
    supp j = insert m (insert (j - 1) (range t)) → ¬ In j
  /-- There is no claw. -/
  no_claw : ∀ c a b d, a ≠ b → a ≠ d → b ≠ d → Adj c a → Adj c b → Adj c d →
    Adj a b ∨ Adj a d ∨ Adj b d
  /-- Two neighbours of an index that are connected away from it are adjacent. -/
  adj_of_chain : ∀ m a b, Adj m a → Adj m b → a ≠ b → Chain Adj (fun x => x ≠ m) a b → Adj a b
  /-- Every triangle is positive. -/
  pair_triangle : ∀ a b c, Adj a b → Adj a c → Adj b c →
    0 < pair supp t a b * pair supp t b c * pair supp t c a
  /-- There is no heavy triple avoiding `t`, nor one avoiding the vectors inside its interval. -/
  no_triple : ∀ P : ℕ → Prop, (∀ x, P x → x ≠ t) ∨ (∀ x, P x → ¬ In x) → ∀ a b c,
    a ≠ b → a ≠ c → b ≠ c → P a → P b → P c → (a = t ∨ Heavy supp a) → (b = t ∨ Heavy supp b) →
    (c = t ∨ Heavy supp c) → Chain Adj (fun x => P x ∧ x ≠ c) a b →
    Chain Adj (fun x => P x ∧ x ≠ b) a c → Chain Adj (fun x => P x ∧ x ≠ a) b c → False
  /-- Two vectors inside the tight interval that share ends with it do not abut. -/
  not_adj_ends : ∀ i j, In i → In j → Adj t i → Adj t j → ¬ Adj i j
  /-- What hangs between two abutting vertices of norm at least three inside the tight interval
  does not reach an end of it. -/
  between : ∀ i j c r, ∀ P : ℕ → Prop, In i → In j → Adj i j → Adj i c → Adj j c →
    (∀ x, P x → x ≠ t ∧ ¬ In x) → P r → P c → Chain Adj P r c → ¬ Adj t r
  /-- Lemma 8.5: an end piece `i` of the tight interval engulfs it. -/
  engulf : ∀ i b m, In i → Adj t i → Adj i b → b ≠ t → ¬ Adj t b →
    Chain Adj (fun x => x ≠ t ∧ ¬ In x) b m → ¬ In b → m ≠ t → Heavy supp m →
    t + 3 ≤ (supp i).card
  /-- A chain from an end of the tight interval across a vertex of norm at least three inside it
  to one outside covers it. -/
  crossing : ∀ i a b r m, ∀ S : Finset ℕ, ∀ P : ℕ → Prop, In i → i ∈ S →
    (∀ x, P x → x ≠ t ∧ x ≠ i ∧ (In x → x ∈ S)) → Adj t r → Adj i a → Adj i b → a ≠ b →
    ¬ Adj a b → P r → P b → ¬ In m → Heavy supp m → Chain Adj P r a → Chain Adj P b m →
    t + 2 ≤ ∑ x ∈ S, ((supp x).card - 1)

variable {supp t n Adj In}

/-- The pairing of two vectors that are not tight. -/
theorem pair_of_lt {i j : ℕ} (hi : i ≠ t) (hj : j ≠ t) (hij : i < j) :
    pair supp t i j = pairing supp i j := by
  rw [pair, if_neg hi, if_neg hj, if_pos hij]

/-- The pairing with the tight vector. -/
theorem pair_self_left (j : ℕ) : pair supp t t j = tightPairing supp t j := if_pos rfl

/-- The pairing is symmetric. -/
theorem pair_comm {i j : ℕ} (hij : i ≠ j) : pair supp t i j = pair supp t j i := by
  by_cases hi : i = t
  · subst hi
    rw [pair_self_left, pair, if_neg hij.symm, if_pos rfl]
  by_cases hj : j = t
  · subst hj
    rw [pair_self_left, pair, if_neg hi, if_pos rfl]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [pair_of_lt hi hj h, pair, if_neg hj, if_neg hi, if_neg h.asymm]
  · rw [pair_of_lt hj hi h, pair, if_neg hi, if_neg hj, if_neg h.asymm]

/-- The pairing of a just right vector with the tight one. -/
theorem tightPairing_Ico {j a : ℕ} (hj : supp j = Ico a j) (ha : a < j) :
    tightPairing supp t j = ((min j t - a : ℕ) : ℤ) + (if a = 0 then 1 else 0) -
      (if j < t ∨ a ≤ t ∧ t < j then 1 else 0) := by
  rw [tightPairing, hj, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, max_eq_left (Nat.zero_le a)]
  simp only [mem_Ico]
  congr 2
  exact if_congr (by omega) rfl rfl

/-- The pairing of a vector of norm two with the tight one, when its index is below. -/
theorem tightPairing_of_lt {j : ℕ} (hj : supp j = {j - 1}) (h1 : 1 ≤ j) (hjt : j < t) :
    tightPairing supp t j = if j = 1 then 1 else 0 := by
  rw [tightPairing_Ico (a := j - 1) (by rw [hj]; ext x; simp; omega) (by omega)]
  split_ifs <;> omega

/-- The pairing with the tight vector of a larger vector supported below `t` but not at it. -/
theorem tightPairing_of_not_mem {m : ℕ} (hm : t < m) (h : t ∉ supp m) :
    tightPairing supp t m = ((supp m ∩ range t).card : ℤ) + (if 0 ∈ supp m then 1 else 0) := by
  rw [tightPairing, if_neg (c := m < t ∨ t ∈ supp m) (not_or.2 ⟨hm.not_gt, h⟩), sub_zero]

/-- A chain of abutting intervals of a set is one of a larger set. -/
theorem Chain.mono {P Q : ℕ → Prop} (hPQ : ∀ x, P x → Q x) {a b : ℕ} (h : Chain Adj P a b) :
    Chain Adj Q a b :=
  Relation.ReflTransGen.mono (fun _ _ hl => ⟨hl.1, hPQ _ hl.2.1, hPQ _ hl.2.2⟩) _ _ h

/-- A chain of length one. -/
theorem Chain.single {P : ℕ → Prop} {a b : ℕ} (h : Adj a b) (ha : P a) (hb : P b) :
    Chain Adj P a b :=
  Relation.ReflTransGen.single ⟨h, ha, hb⟩

/-- Chains compose. -/
theorem Chain.trans {P : ℕ → Prop} {a b c : ℕ} (h : Chain Adj P a b) (h' : Chain Adj P b c) :
    Chain Adj P a c :=
  Relation.ReflTransGen.trans h h'

namespace IsTightGraph

variable (G : IsTightGraph supp t n Adj In)
include G

/-- A chain can be read backwards. -/
theorem chain_symm {P : ℕ → Prop} {a b : ℕ} (h : Chain Adj P a b) : Chain Adj P b a := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih => exact .head ⟨G.symm _ _ hl.1, hl.2.2, hl.2.1⟩ ih

/-- The tight index has no vertex inside its own interval. -/
theorem not_inside_self : ¬ In t := fun h => (G.of_inside t h).1.2.2 rfl

/-- A vector is of norm two, with support the preceding index, or of norm at least three. -/
theorem small_or_heavy {j : ℕ} (hj : Other t n j) : supp j = {j - 1} ∨ Heavy supp j := by
  by_cases hh : Heavy supp j
  · exact Or.inr hh
  · exact Or.inl (eq_singleton_iff_unique_mem.2 ⟨G.pred_mem j hj, fun x hx =>
      card_le_one.1 (by rw [Heavy] at hh; omega) x hx _ (G.pred_mem j hj)⟩)

/-- A vector of norm two has no vertex inside the tight interval. -/
theorem not_inside_of_small {j : ℕ} (hs : supp j = {j - 1}) : ¬ In j := fun h => by
  have := (G.of_inside j h).2.1
  rw [Heavy, hs, card_singleton] at this
  omega

/-- A support contains everything between a member and the first gap after it. -/
theorem Ico_subset {j x q : ℕ} (hj : Other t n j) (hx : x ∈ supp j) (hqj : q ≤ j)
    (hno : ∀ i, x < i → i < q → i ≠ t ∧ supp i = {i - 1}) : Ico x q ⊆ supp j := by
  intro y hy
  rw [mem_Ico] at hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy.1
  induction d with
  | zero => exact hx
  | succ d ih =>
    by_contra hne
    rcases G.heavy_of_gap j (x + d) hj (ih ⟨by omega, by omega⟩) (by omega) hne with e | e
    · exact (hno (x + d + 1) (by omega) (by omega)).1 e
    · rw [Heavy, (hno (x + d + 1) (by omega) (by omega)).2, card_singleton] at e
      omega

/-- A support is an interval or has a first gap, after which comes the tight vector or one of
norm at least three. -/
theorem eq_Ico_or_gap {j : ℕ} (hj : Other t n j) :
    firstSupport supp j < j ∧ (∀ x ∈ supp j, firstSupport supp j ≤ x) ∧
      (supp j = Ico (firstSupport supp j) j ∨
        ∃ k, firstSupport supp j ≤ k ∧ k + 1 < j ∧ Ico (firstSupport supp j) (k + 1) ⊆ supp j ∧
          k + 1 ∉ supp j ∧ (k + 1 = t ∨ Heavy supp (k + 1))) := by
  classical
  have hp := G.pred_mem j hj
  set l := firstSupport supp j with hl
  rw [firstSupport, dif_pos ⟨_, hp⟩] at hl
  have hlm : l ∈ supp j := hl ▸ min'_mem _ _
  have hlj := G.lt_of_mem j hj l hlm
  have hmin : ∀ x ∈ supp j, l ≤ x := fun x hx => hl ▸ min'_le _ x hx
  refine ⟨hlj, hmin, ?_⟩
  by_cases hall : Ico l j ⊆ supp j
  · exact Or.inl (Subset.antisymm (fun x hx => mem_Ico.2 ⟨hmin x hx, G.lt_of_mem j hj x hx⟩) hall)
  · have hex : ∃ y, l ≤ y ∧ y < j ∧ y ∉ supp j := by
      simp only [subset_iff, mem_Ico, not_forall] at hall
      obtain ⟨y, ⟨h1, h2⟩, h3⟩ := hall
      exact ⟨y, h1, h2, h3⟩
    obtain ⟨y, ⟨hly, hyj, hy⟩, hfirst⟩ : ∃ y, (l ≤ y ∧ y < j ∧ y ∉ supp j) ∧
        ∀ x, x < y → ¬ (l ≤ x ∧ x < j ∧ x ∉ supp j) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun x => Nat.find_min hex⟩
    have hne : y ≠ l := fun e => hy (e ▸ hlm)
    have hmem : Ico l (y - 1 + 1) ⊆ supp j := fun x hx => by
      rw [mem_Ico] at hx
      by_contra hxs
      exact hfirst x (by omega) ⟨hx.1, by omega, hxs⟩
    have hy' : y - 1 + 1 = y := by omega
    exact Or.inr ⟨y - 1, by omega, by omega, hmem, hy'.symm ▸ hy,
      G.heavy_of_gap j (y - 1) hj (hmem (mem_Ico.2 ⟨by omega, by omega⟩)) (by omega)
        (hy'.symm ▸ hy)⟩

/-- Two connected neighbours of an index pair negatively with it in total: the triangle they form
is positive. -/
theorem pair_pos_of_chain {m a b : ℕ} (ha : Adj m a) (hb : Adj m b) (hab : a ≠ b)
    (hc : Chain Adj (fun x => x ≠ m) a b) :
    Adj a b ∧ 0 < pair supp t m a * pair supp t a b * pair supp t b m :=
  ⟨G.adj_of_chain m a b ha hb hab hc, G.pair_triangle m a b ha hb (G.adj_of_chain m a b ha hb hab hc)⟩

/-- **No gap after a just right vector**: if `v_m` has least index `l`, no gap below `k` and a gap
at `k + 1`, and `v_{k+1}` is tight or just right of norm at least three, then `k` and `k + 1` are
not connected away from `m`. -/
theorem false_of_gap {m l k a : ℕ} (hm : Other t n m) (hnI : k + 1 = t ∨ k = t → ¬ In m)
    (hlk : l ≤ k)
    (hmem : Ico l (k + 1) ⊆ supp m) (hmin : ∀ x ∈ supp m, l ≤ x) (hkm : k + 1 < m)
    (hgap : k + 1 ∉ supp m)
    (hsucc : k + 1 = t ∨ (supp (k + 1) = Ico a (k + 1) ∧ a + 1 ≤ k))
    (hc : 1 ≤ k → Chain Adj (fun x => x ≠ m) k (k + 1)) : False := by
  have hk : k ∈ supp m := hmem (mem_Ico.2 ⟨hlk, lt_add_one k⟩)
  have hmn := hm.2.1
  -- the vector `k + 1` pairs to `1` with `v_m`, which starts at `k`
  obtain ⟨hkl, hk1, hadj, hk0⟩ :
      l = k ∧ pair supp t m (k + 1) = 1 ∧ Adj m (k + 1) ∧ 1 ≤ k := by
    by_cases hkt : k + 1 = t
    · obtain ⟨h1, h2⟩ := G.adj_tight m hm (hnI (Or.inl hkt))
      have hv := tightPairing_of_not_mem (m := m) (by omega) (hkt ▸ hgap)
      have hle : (Ico l (k + 1)).card ≤ (supp m ∩ range t).card := card_le_card fun x hx =>
        mem_inter.2 ⟨hmem hx, mem_range.2 (by rw [mem_Ico] at hx; omega)⟩
      rw [Nat.card_Ico] at hle
      rw [abs_le, hv] at h2
      have hp : tightPairing supp t m = 1 := by rw [hv]; split_ifs at h2 ⊢ <;> omega
      refine ⟨by split_ifs at h2 <;> omega, ?_, G.symm _ _ (hkt ▸ h1.2 (by omega)),
        Nat.pos_of_ne_zero fun e => ?_⟩
      · rw [pair_comm (by omega), hkt, pair_self_left, hp]
      · subst e
        rw [if_pos hk] at h2
        omega
    · obtain ⟨e, ha⟩ := hsucc.resolve_left hkt
      have hj : Other t n (k + 1) := ⟨by omega, by omega, hkt⟩
      obtain ⟨h1, h2⟩ := G.adj_iff (k + 1) m hj hm (by omega)
      rw [pair_of_lt hj.2.2 hm.2.2 hkm, pairing, if_neg hgap, sub_zero] at h1 h2
      have hle : (Ico (max a l) (k + 1)).card ≤ (supp (k + 1) ∩ supp m).card :=
        card_le_card fun x hx => by
          rw [mem_Ico] at hx
          exact mem_inter.2 ⟨e ▸ mem_Ico.2 ⟨by omega, hx.2⟩, hmem (mem_Ico.2 ⟨by omega, hx.2⟩)⟩
      rw [Nat.card_Ico] at hle
      rw [abs_le] at h2
      refine ⟨by omega, ?_, G.symm _ _ (h1.2 (by omega)), by omega⟩
      rw [pair_comm (by omega), pair_of_lt hj.2.2 hm.2.2 hkm, pairing, if_neg hgap, sub_zero]
      omega
  subst hkl
  -- and `v_l` pairs to `-1` with it
  have hkm' : Adj m l ∧ pair supp t m l = -1 := by
    by_cases hlt : l = t
    · obtain ⟨h1, -⟩ := G.adj_tight m hm (hnI (Or.inr hlt))
      have hv : tightPairing supp t m = -1 := by
        have h0 : supp m ∩ range t = ∅ := by
          ext x
          simp only [mem_inter, mem_range, notMem_empty, iff_false, not_and]
          intro hx
          have := hmin x hx
          omega
        rw [tightPairing, h0, if_neg (fun h => by have := hmin 0 h; omega),
          if_pos (Or.inr (hlt ▸ hk))]
        rfl
      exact ⟨G.symm _ _ (hlt ▸ h1.2 (by omega)), by
        rw [pair_comm (by omega), hlt, pair_self_left, hv]⟩
    · have hko : Other t n l := ⟨hk0, by omega, hlt⟩
      obtain ⟨h1, -⟩ := G.adj_iff l m hko hm (by omega)
      have hv : pair supp t l m = -1 := by
        have h0 : supp l ∩ supp m = ∅ := by
          ext x
          simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hx hxm
          have := hmin x hxm
          have := G.lt_of_mem l hko x hx
          omega
        rw [pair_of_lt hlt hm.2.2 (by omega), pairing, h0, if_pos hk]
        rfl
      exact ⟨G.symm _ _ (h1.2 (by omega)), (pair_comm (by omega)).trans hv⟩
  -- but `v_l` and `v_{l+1}` do not pair negatively
  obtain ⟨-, hpos⟩ := G.pair_pos_of_chain hkm'.1 hadj (by omega) (hc hk0)
  rw [hkm'.2, pair_comm (i := l + 1) (j := m) (by omega), hk1] at hpos
  have hnn : (0 : ℤ) ≤ pair supp t l (l + 1) := by
    by_cases hlt : l = t
    · subst hlt
      obtain ⟨e, ha⟩ := hsucc.resolve_left (by omega)
      rw [pair_self_left, tightPairing_Ico e (by omega)]
      split_ifs <;> omega
    have hp := G.pred_mem l ⟨hk0, by omega, hlt⟩
    by_cases hlt' : l + 1 = t
    · rw [pair_comm (by omega), hlt', pair_self_left, tightPairing]
      have : 1 ≤ (supp l ∩ range t).card :=
        card_pos.2 ⟨l - 1, mem_inter.2 ⟨hp, mem_range.2 (by omega)⟩⟩
      split_ifs <;> omega
    obtain ⟨e, ha⟩ := hsucc.resolve_left hlt'
    rw [pair_of_lt hlt hlt' (lt_add_one l), pairing]
    have : 1 ≤ (supp l ∩ supp (l + 1)).card :=
      card_pos.2 ⟨l - 1, mem_inter.2 ⟨hp, e ▸ mem_Ico.2 ⟨by omega, by omega⟩⟩⟩
    split_ifs <;> omega
  omega

end IsTightGraph

end Greene.Tight
