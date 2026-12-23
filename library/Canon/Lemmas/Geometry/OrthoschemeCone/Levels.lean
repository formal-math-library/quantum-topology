/-
Levels of the weights of a point of an orthoscheme cone.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Transport

/-!
# Levels of weights

The weights of a point of the cone cut the line into consecutive intervals, one for each element,
the upper end at `x` being the sum of the weights from `x` on. The point is determined by these
ends, and a function telescopes along the intervals.

## Main results

* `Geometry.OrthoschemeCone.eq_of_forall_upSum_eq`: the sums from each element on fix the point.
* `Geometry.OrthoschemeCone.sum_upperLevel_sub_lowerLevel`: telescoping along the intervals.
-/

open Set Function

namespace Geometry.OrthoschemeCone

open Classical in
/-- A point with non-zero weight in its fibre is in the image of the support. -/
theorem mem_image_support_of_sum_ne_zero {α β : Type*} [Fintype α] {f : α → β} {w : α → ℝ} {y : β}
    (hy : (∑ z, if f z = y then w z else 0) ≠ 0) : y ∈ f '' support w := by
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hz
  exact ⟨z, hz.2, hz.1⟩

section Levels

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

/-- A point is determined by the weights from each element on. -/
theorem eq_of_forall_upSum_eq {p q : OrthoschemeCone N r a b}
    (h : ∀ x, a < x → x ≤ b → upSum x p.weight = upSum x q.weight) : p = q := by
  classical
  by_contra hne
  set T := Finset.univ.filter fun z => p.weight z ≠ q.weight z
  have hT : T.Nonempty := by
    by_contra hT
    refine hne (OrthoschemeCone.ext (funext fun z => ?_))
    by_contra hz
    exact hT ⟨z, by simp [T, hz]⟩
  obtain ⟨m, hm⟩ := T.exists_maximal hT
  have hm' : p.weight m ≠ q.weight m := by simpa [T] using hm.prop
  have hmem : a < m ∧ m ≤ b := by
    by_cases hp : p.weight m = 0
    · exact q.mem m fun hq => hm' (hp.trans hq.symm)
    · exact p.mem m hp
  refine hm' (sub_eq_zero.1 ?_)
  have := sub_eq_zero.2 (h m hmem.1 hmem.2)
  rw [upSum, upSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single m] at this
  · simpa using this
  · intro z _ hzm
    split_ifs with hz
    · by_contra hne'
      exact hzm (le_antisymm (hm.le_of_ge (by simpa [T, sub_eq_zero] using hne') hz) hz)
    · exact sub_self 0
  · simp

open Classical in
/-- Two sets of elements closed upwards in a chain meet in the smaller sum of weights. -/
theorem sum_ite_and_eq_min (p : OrthoschemeCone N r a b) {R R' : P → Prop}
    (hR : ∀ z ∈ Icc a b, ∀ y ∈ Icc a b, z ≤ y → R z → R y)
    (hR' : ∀ z ∈ Icc a b, ∀ y ∈ Icc a b, z ≤ y → R' z → R' y) (hb : R b) (hb' : R' b) :
    (∑ z, if R z ∧ R' z then p.weight z else 0) =
      min (∑ z, if R z then p.weight z else 0) (∑ z, if R' z then p.weight z else 0) := by
  have key : ∀ S S' : P → Prop, S b → S' b → (∀ z, p.weight z ≠ 0 → S z → S' z) →
      (∑ z, if S z ∧ S' z then p.weight z else 0) =
        min (∑ z, if S z then p.weight z else 0) (∑ z, if S' z then p.weight z else 0) := by
    intro S S' hS hS' h
    have e : ∀ z, (if S z ∧ S' z then p.weight z else 0) = if S z then p.weight z else 0 :=
      fun z => by
        by_cases hz : p.weight z = 0
        · simp [hz]
        · simp only [and_iff_left_of_imp (h z hz)]
    refine Eq.symm ?_
    simp only [e]
    refine min_eq_left (Finset.sum_le_sum fun z _ => ?_)
    rcases eq_or_ne z b with rfl | hzb
    · simp [hS, hS']
    have h0 := p.nonneg z hzb
    by_cases hz : p.weight z = 0
    · simp [hz]
    · by_cases hSz : S z
      · simp [hSz, h z hz hSz]
      · rw [if_neg hSz]
        split_ifs <;> linarith
  by_cases h : ∀ z, p.weight z ≠ 0 → R z → R' z
  · exact key R R' hb hb' h
  · push Not at h
    obtain ⟨z, hz, hRz, hRz'⟩ := h
    rw [min_comm, ← key R' R hb' hb fun y hy hy' => ?_]
    · exact Finset.sum_congr rfl fun y _ => if_congr and_comm rfl rfl
    rcases p.chain.total (mem_support.2 hz) (mem_support.2 hy) with hzy | hyz
    · exact hR z (Icc_of_weight_ne_zero hz) y (Icc_of_weight_ne_zero hy) hzy hRz
    · exact absurd (hR' y (Icc_of_weight_ne_zero hy) z (Icc_of_weight_ne_zero hz) hyz hy') hRz'

open Classical in
/-- The upper end of the interval of levels of `x`, with `M` at the bottom element. -/
noncomputable def upperLevel (o : OrthoschemeCone N r a b) (M : ℝ) (x : P) : ℝ :=
  if x = a then M else upSum x o.weight

open Classical in
/-- The lower end of the interval of levels of `x`, with `m` at the top element. -/
noncomputable def lowerLevel (o : OrthoschemeCone N r a b) (m : ℝ) (x : P) : ℝ :=
  if x = b then m else upSum x o.weight - o.weight x

variable {M m : ℝ} {o : OrthoschemeCone N r a b} {x y : P}

theorem upSum_le_sum (o : OrthoschemeCone N r a b) (hx : x ≤ b) :
    upSum x o.weight ≤ ∑ z, o.weight z := by
  classical
  have := sum_ite_le_sum_ite o (R := fun _ => True) (R' := (x ≤ ·)) (fun _ _ => trivial) fun _ => hx
  simpa [upSum] using this

theorem weight_top_le_upSum (o : OrthoschemeCone N r a b) (hx : x ≤ b) :
    o.weight b ≤ upSum x o.weight := by
  classical
  rw [← upSum_top o]
  exact sum_ite_le_sum_ite o (fun z hz => hx.trans hz) fun _ => le_rfl

theorem weight_top_le_upSum_sub (o : OrthoschemeCone N r a b) (hx : x < b) :
    o.weight b ≤ upSum x o.weight - o.weight x := by
  classical
  rw [← upSum_top o, upSum_sub_eq]
  exact sum_ite_le_sum_ite o (fun z hz => hx.trans_le hz) fun _ => le_rfl

theorem upperLevel_le (hM : ∑ z, o.weight z ≤ M) (hx : x ≤ b) : upperLevel o M x ≤ M := by
  rw [upperLevel]
  split_ifs
  · exact le_rfl
  · exact (upSum_le_sum o hx).trans hM

theorem le_lowerLevel (hm : m ≤ o.weight b) (hx : x ≤ b) : m ≤ lowerLevel o m x := by
  rw [lowerLevel]
  split_ifs with h
  · exact le_rfl
  · exact hm.trans (weight_top_le_upSum_sub o (hx.lt_of_ne h))

theorem lowerLevel_le_upperLevel (hab : a ≠ b) (hM : ∑ z, o.weight z ≤ M) (hm : m ≤ o.weight b)
    (hx : x ∈ Icc a b) : lowerLevel o m x ≤ upperLevel o M x := by
  rw [lowerLevel, upperLevel]
  split_ifs with h h' h'
  · exact absurd (h'.symm.trans h) hab
  · exact hm.trans (weight_top_le_upSum o hx.2)
  · subst h'
    rw [weight_bot, sub_zero]
    exact (upSum_le_sum o hx.2).trans hM
  · exact sub_le_self _ (o.nonneg x h)

/-- A larger element has its levels below. -/
theorem upperLevel_le_lowerLevel (hax : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    upperLevel o M y ≤ lowerLevel o m x := by
  classical
  rw [upperLevel, lowerLevel, if_neg (hax.trans_lt hxy).ne', if_neg (hxy.trans_le hy).ne,
    upSum_sub_eq]
  exact sum_ite_le_sum_ite o (fun z hz => hxy.trans_le hz) fun _ => hy

theorem upperLevel_eq_lowerLevel (ha : x ≠ a) (hb : x ≠ b) (hx : o.weight x = 0) :
    upperLevel o M x = lowerLevel o m x := by
  rw [upperLevel, lowerLevel, if_neg ha, if_neg hb, hx, sub_zero]

/-- Elements with levels of positive length are comparable. -/
theorem le_or_le_of_overlap (o : OrthoschemeCone N r a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hx' : lowerLevel o m x < upperLevel o M x)
    (hy' : lowerLevel o m y < upperLevel o M y) : x ≤ y ∨ y ≤ x := by
  have key : ∀ {z}, lowerLevel o m z < upperLevel o M z → z = a ∨ z = b ∨ o.weight z ≠ 0 :=
    fun {z} hz => by
      by_contra hc
      push Not at hc
      exact hz.ne (upperLevel_eq_lowerLevel hc.1 hc.2.1 hc.2.2).symm
  exact le_or_le_of_mem o hx hy (key hx') (key hy')

/-- Along the levels the differences of a function telescope. -/
theorem sum_upperLevel_sub_lowerLevel (o : OrthoschemeCone N r a b) (hab : a < b) (g : ℝ → ℝ) :
    ∑ x ∈ lowInterval a b, (g (upperLevel o M x) - g (lowerLevel o m x)) = g M - g m := by
  classical
  have e : ∀ x, g (upperLevel o M x) - g (lowerLevel o m x) =
      g (upSum x o.weight) - g (upSum x o.weight - o.weight x) +
        ((if x = a then g M - g (∑ z, o.weight z) else 0) + if x = b then g 0 - g m else 0) :=
    fun x => by
      rw [upperLevel, lowerLevel]
      rcases eq_or_ne x a with rfl | h₁
      · rw [if_pos rfl, if_pos rfl, if_neg hab.ne, if_neg hab.ne, weight_bot, sub_zero, upSum_bot]
        ring
      rcases eq_or_ne x b with rfl | h₂
      · rw [if_neg h₁, if_neg h₁, if_pos rfl, if_pos rfl, upSum_top, sub_self]
        ring
      · rw [if_neg h₁, if_neg h₁, if_neg h₂, if_neg h₂]
        ring
  simp only [e, Finset.sum_add_distrib, sum_upSum_sub o g, Finset.sum_ite_eq',
    show a ∈ lowInterval a b by simp [lowInterval, hab.le],
    show b ∈ lowInterval a b by simp [lowInterval, hab.le], if_true]
  ring

/-- The overlap of two intervals as an increment of a truncation. -/
theorem max_zero_min_sub_max {u d U D : ℝ} (hdu : d ≤ u) (hDU : D ≤ U) :
    max 0 (min u U - max d D) = max d (min u U) - max d (min u D) := by
  rcases le_or_gt (max d D) (min u U) with h | h
  · obtain ⟨hd, hD⟩ := max_le_iff.1 h
    rw [max_eq_right (sub_nonneg.2 h), max_eq_right hd,
      min_eq_right (hD.trans (min_le_left _ _))]
  · rw [max_eq_left (sub_nonpos.2 h.le), eq_comm, sub_eq_zero]
    rcases lt_max_iff.1 h with h' | h'
    · have hU : U < d := (min_lt_iff.1 h').resolve_left hdu.not_gt
      rw [max_eq_left h'.le, max_eq_left ((min_le_right _ _).trans (hDU.trans hU.le))]
    · have hu : u < D := (min_lt_iff.1 h').resolve_right hDU.not_gt
      rw [min_eq_left (hu.le.trans hDU), min_eq_left hu.le]

end Levels

end Geometry.OrthoschemeCone
