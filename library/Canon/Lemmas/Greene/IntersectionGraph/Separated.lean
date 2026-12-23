import Canon.Lemmas.Greene.IntersectionGraph.Graph

/-!
# Separated sets of standard vectors

A set of standard vectors is separated when no vertex of norm at least three of one of its
intervals lies in another of them.  The unbreakable vectors form such a set, and so does a set
containing a breakable tight vector into whose interval no other heavy vertex falls; on a
separated set the facts of Greene, section 4.2, hold as they do for unbreakable vectors.

## Main definitions

* `Greene.LinearModel.Inside j t`: a heavy vertex of the interval of `j` lies in that of `t`.
* `Greene.LinearModel.Separated P`: no two distinct indices in `P` are inside one another.

## Main statements

* `Greene.LinearModel.separated_unbreakable`.
* `Greene.LinearModel.Separated.adj_iff`, `not_heavyTriple`, `sign_of_triangle`.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace LinearModel

open LinearLatticeData (Interval)

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- A vertex of norm at least three of the interval of `j` lies in the interval of `t`. -/
def Inside (j t : Idx n) : Prop :=
  ∃ z ∈ (M.interval h j).heavy, (M.interval h t).left ≤ z ∧ z < (M.interval h t).right

/-- No interval of an index in `P` contains a heavy vertex of another. -/
def Separated (P : Idx n → Prop) : Prop := ∀ i x, P i → P x → i ≠ x → ¬ M.Inside h i x

/-- The unbreakable standard vectors form a separated set. -/
theorem separated_unbreakable : M.Separated h h.Unbreakable := by
  rintro i x hi hx hne ⟨z, hz, hin⟩
  have hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i := by
    rw [← M.form_interval_self h i, Interval.form_self]
    have hz' := mem_filter.1 hz
    have := single_le_sum (f := fun m => (M.data.excess m : ℤ))
      (fun m _ => Int.natCast_nonneg _) hz'.1
    simp only [Interval.commonExcess, max_self, min_self]
    omega
  obtain ⟨z', hz', -⟩ := M.exists_heavy h hi hi3
  rw [hz', mem_singleton] at hz
  exact M.not_mem_heavy_vertex h hne.symm hi hx hi3 hz' (hz ▸ hin)

namespace Separated

variable {M h} {P : Idx n → Prop}

/-- A separated set stays separated when shrunk. -/
theorem mono {Q : Idx n → Prop} (hP : M.Separated h P) (hQ : ∀ x, Q x → P x) :
    M.Separated h Q :=
  fun i x hi hx => hP i x (hQ i hi) (hQ x hx)

/-- Two intervals of a separated set have no common excess. -/
theorem commonExcess_eq_zero (hP : M.Separated h P) {i j : Idx n} (hi : P i) (hj : P j)
    (hne : i ≠ j) : (M.interval h i).commonExcess (M.interval h j) = 0 := by
  refine sum_eq_zero fun m hm => ?_
  rw [mem_Ico] at hm
  by_contra h0
  refine hP i j hi hj hne ⟨m, mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, by omega⟩, ?_, ?_⟩ <;> omega

/-- In a separated set adjacency is non-zero pairing, and pairings are at most one. -/
theorem adj_iff (hP : M.Separated h P) {i j : Idx n} (hi : P i) (hj : P j) (hne : i ≠ j) :
    ((M.graph h).Adj i j ↔ standardVector σ i ⬝ᵥ standardVector σ j ≠ 0) ∧
      |standardVector σ i ⬝ᵥ standardVector σ j| ≤ 1 := by
  suffices hs : ((M.interval h i).Abuts (M.interval h j) ↔
      M.data.form (M.interval h i).vec (M.interval h j).vec ≠ 0) ∧
      |M.data.form (M.interval h i).vec (M.interval h j).vec| ≤ 1 by
    rcases M.form_interval_eq_or_neg h i j with e | e <;> rw [e] at hs
    · exact hs
    · rwa [neg_ne_zero, abs_neg] at hs
  have hc := hP.commonExcess_eq_zero hi hj hne
  rcases Interval.relation_cases (M.interval_ne h hne) with
    ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨⟨-, hr⟩, hnc, hf⟩ | ⟨-, hnc, hr, hf⟩
  · rw [hf]; exact ⟨iff_of_true ⟨M.interval_ne h hne, Or.inl hr⟩ (by omega), by norm_num⟩
  · rw [hf, hc]; exact ⟨iff_of_true ⟨M.interval_ne h hne, Or.inr hr⟩ (by omega), by norm_num⟩
  · rw [hf, hc]; exact ⟨iff_of_false (fun ha => ha.2.elim hnc hr) (by omega), by norm_num⟩
  · rw [hf]; exact ⟨iff_of_false (fun ha => ha.2.elim hnc hr) (by omega), by norm_num⟩

/-- Adjacent intervals of norm at least three in a separated set are consecutive. -/
theorem consecutive (hP : M.Separated h P) {i j : Idx n} (hi : P i) (hj : P j)
    (hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i)
    (hj3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j) (hadj : (M.graph h).Adj i j) :
    (M.interval h i).Consecutive (M.interval h j) := by
  rcases hadj.2 with hc | hs
  · exact hc
  exfalso
  rw [← M.form_interval_self h] at hi3 hj3
  obtain ⟨z, hz⟩ := Interval.exists_mem_heavy hi3
  obtain ⟨z', hz'⟩ := Interval.exists_mem_heavy hj3
  have hzi := mem_Ico.1 (mem_filter.1 hz).1
  have hzj := mem_Ico.1 (mem_filter.1 hz').1
  have h1 : ¬((M.interval h j).left ≤ z ∧ z < (M.interval h j).right) :=
    fun hin => hP i j hi hj hadj.ne ⟨z, hz, hin⟩
  have h2 : ¬((M.interval h i).left ≤ z' ∧ z' < (M.interval h i).right) :=
    fun hin => hP j i hj hi hadj.ne' ⟨z', hz', hin⟩
  simp only [Interval.SharesEnd] at hs
  omega

/-- A heavy vertex of an index of a separated set separates the others. -/
theorem side_eq (hP : M.Separated h P) {i a b : Idx n} {z : ℕ} (hi : P i)
    (hz : z ∈ (M.interval h i).heavy) (hab : M.Connects h (fun x => P x ∧ x ≠ i) a b) :
    (M.interval h a).right ≤ z ↔ (M.interval h b).right ≤ z := by
  induction hab with
  | refl => exact Iff.rfl
  | tail _ hl ih =>
    exact ih.trans (M.side_of_abuts
      (fun hin => hP i _ hi hl.2.1.1 hl.2.1.2.symm ⟨z, hz, hin⟩)
      (fun hin => hP i _ hi hl.2.2.1 hl.2.2.2.symm ⟨z, hz, hin⟩) hl.1)

/-- A separated set contains no heavy triple. -/
theorem not_heavyTriple (hP : M.Separated h P) {a b c : Idx n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : P a) (hb : P b) (hc : P c)
    (ha3 : 3 ≤ standardVector σ a ⬝ᵥ standardVector σ a)
    (hb3 : 3 ≤ standardVector σ b ⬝ᵥ standardVector σ b)
    (hc3 : 3 ≤ standardVector σ c ⬝ᵥ standardVector σ c)
    (hcab : M.Connects h (fun x => P x ∧ x ≠ c) a b)
    (hbac : M.Connects h (fun x => P x ∧ x ≠ b) a c)
    (habc : M.Connects h (fun x => P x ∧ x ≠ a) b c) : False := by
  rw [← M.form_interval_self h] at ha3 hb3 hc3
  obtain ⟨za, hza⟩ := Interval.exists_mem_heavy ha3
  obtain ⟨zb, hzb⟩ := Interval.exists_mem_heavy hb3
  obtain ⟨zc, hzc⟩ := Interval.exists_mem_heavy hc3
  have := hP.side_eq hc hzc hcab
  have := hP.side_eq hb hzb hbac
  have := hP.side_eq ha hza habc
  have := mem_Ico.1 (mem_filter.1 hza).1
  have := mem_Ico.1 (mem_filter.1 hzb).1
  have := mem_Ico.1 (mem_filter.1 hzc).1
  have key : ∀ {x y : Idx n} {z : ℕ}, P x → P y → x ≠ y → z ∈ (M.interval h x).heavy →
      ¬((M.interval h y).left ≤ z ∧ z < (M.interval h y).right) :=
    fun hx hy hne hz hin => hP _ _ hx hy hne ⟨_, hz, hin⟩
  have := key ha hb hab hza
  have := key ha hc hac hza
  have := key hb ha hab.symm hzb
  have := key hb hc hbc hzb
  have := key hc ha hac.symm hzc
  have := key hc hb hbc.symm hzc
  omega

/-- A separated set contains no triangle of vectors of norm at least three. -/
theorem not_heavy_triangle (hP : M.Separated h P) {a b c : Idx n} (ha : P a) (hb : P b)
    (hc : P c) (ha3 : 3 ≤ standardVector σ a ⬝ᵥ standardVector σ a)
    (hb3 : 3 ≤ standardVector σ b ⬝ᵥ standardVector σ b)
    (hc3 : 3 ≤ standardVector σ c ⬝ᵥ standardVector σ c) (hab : (M.graph h).Adj a b)
    (hac : (M.graph h).Adj a c) (hbc : (M.graph h).Adj b c) : False :=
  hP.not_heavyTriple hab.ne hac.ne hbc.ne ha hb hc ha3 hb3 hc3
    (.single M h hab ⟨ha, hac.ne⟩ ⟨hb, hbc.ne⟩)
    (.single M h hac ⟨ha, hab.ne⟩ ⟨hc, hbc.ne'⟩)
    (.single M h hbc ⟨hb, hab.ne'⟩ ⟨hc, hac.ne'⟩)

/-- In a separated set a triangle with two vectors of norm at least three is positive. -/
theorem sign_of_triangle (hP : M.Separated h P) {a b c : Idx n} (ha : P a) (hb : P b)
    (ha3 : 3 ≤ standardVector σ a ⬝ᵥ standardVector σ a)
    (hb3 : 3 ≤ standardVector σ b ⬝ᵥ standardVector σ b) (hab : (M.graph h).Adj a b)
    (hac : (M.graph h).Adj a c) (hbc : (M.graph h).Adj b c) :
    0 < (standardVector σ a ⬝ᵥ standardVector σ b) * (standardVector σ b ⬝ᵥ standardVector σ c) *
      (standardVector σ c ⬝ᵥ standardVector σ a) :=
  M.sign_of_triangle h hab hac hbc (hP.consecutive ha hb ha3 hb3 hab)

end Separated

end LinearModel

end Greene
