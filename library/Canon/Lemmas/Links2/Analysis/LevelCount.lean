/-
How often a function on a period takes a value, counted on the arcs between its critical points.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Counting the points of a level arc by arc

Cut an interval at finitely many points that contain the critical points of a real function.  On
each of the arcs `[s i, s (i + 1))` the function takes a value at most once: exactly when it is the
value at the start of the arc or lies strictly between the values at its two ends.

## Main results

* `Published2.LevelCount.encard_level_arc`: the points of a level on one arc.
* `Published2.LevelCount.ncard_level`: the points of a level on a chain of arcs.
* `Published2.LevelCount.exists_arcs`: the critical points of a periodic function whose critical
  points are non-degenerate cut a period into arcs.
-/

open Set

namespace Published2.LevelCount

/-- A differentiable function without critical points strictly between `a` and `b` takes the value
`r` once on `[a, b)` if `r` is its value at `a` or lies strictly between its values at `a` and `b`,
and not at all otherwise. -/
theorem encard_level_arc {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, deriv g t ≠ 0) (r : ℝ) :
    {t | t ∈ Ico a b ∧ g t = r}.encard =
      open Classical in if r = g a ∨ r ∈ uIoo (g a) (g b) then 1 else 0 := by
  have hc : ContinuousOn g (Icc a b) := hg.continuous.continuousOn
  have key : InjOn g (Icc a b) ∧ ∀ r, (r ∈ uIoo (g a) (g b) ↔ ∃ t ∈ Ioo a b, g t = r) := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
      (fun t _ => (hg t).hasDerivAt.hasDerivWithinAt) h with hs | hs
    · have hm : StrictAntiOn g (Icc a b) :=
        strictAntiOn_of_deriv_neg (convex_Icc a b) hc (by simpa using hs)
      have hlt : g b < g a := hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
      refine ⟨hm.injOn, fun r => ?_⟩
      rw [uIoo_comm, uIoo_of_lt hlt]
      refine ⟨fun hr => intermediate_value_Ioo' hab.le hc hr, ?_⟩
      rintro ⟨t, ht, rfl⟩
      exact ⟨hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab.le) ht.2,
        hm (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1⟩
    · have hm : StrictMonoOn g (Icc a b) :=
        strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by simpa using hs)
      have hlt : g a < g b := hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
      refine ⟨hm.injOn, fun r => ?_⟩
      rw [uIoo_of_lt hlt]
      refine ⟨fun hr => intermediate_value_Ioo hab.le hc hr, ?_⟩
      rintro ⟨t, ht, rfl⟩
      exact ⟨hm (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht) ht.1,
        hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab.le) ht.2⟩
  obtain ⟨hinj, hmem⟩ := key
  have hex : (r = g a ∨ r ∈ uIoo (g a) (g b)) ↔ ∃ t ∈ Ico a b, g t = r := by
    rw [hmem]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨a, left_mem_Ico.2 hab, rfl⟩
      · exact ⟨t, Ioo_subset_Ico_self ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | hat
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ⟨hat, ht.2⟩, rfl⟩
  split_ifs with hr
  · obtain ⟨t, ht, hgt⟩ := hex.1 hr
    rw [encard_eq_one]
    refine ⟨t, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨ht, hgt⟩)⟩
    rintro u ⟨hu, hgu⟩
    exact hinj (Ico_subset_Icc_self hu) (Ico_subset_Icc_self ht) (hgu.trans hgt.symm)
  · rw [encard_eq_zero]
    exact eq_empty_of_forall_notMem fun t ht => hr (hex.2 ⟨t, ht⟩)

/-- A chain of arcs covers the interval between its ends. -/
theorem mem_Ico_iff_exists_arc {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : StrictMono s) {t : ℝ} :
    t ∈ Ico (s 0) (s (Fin.last k)) ↔ ∃ i : Fin k, t ∈ Ico (s i.castSucc) (s i.succ) := by
  classical
  constructor
  · rintro ⟨h0, h1⟩
    have hne : (Finset.univ.filter fun i : Fin (k + 1) => s i ≤ t).Nonempty :=
      ⟨0, by simpa using h0⟩
    obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i : Fin (k + 1) => s i ≤ t).exists_maximal hne
    have hit : s i ≤ t := (Finset.mem_filter.1 hi).2
    have hlast : i ≠ Fin.last k := by
      rintro rfl
      exact absurd h1 (not_lt.2 hit)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hlast
    refine ⟨j, hit, ?_⟩
    by_contra hcon
    have hj := hmax (Finset.mem_filter.2 ⟨Finset.mem_univ j.succ, not_lt.1 hcon⟩)
      (Fin.castSucc_lt_succ).le
    exact absurd hj (not_le.2 Fin.castSucc_lt_succ)
  · rintro ⟨i, hi⟩
    exact ⟨(hs.monotone (Fin.zero_le _)).trans hi.1,
      hi.2.trans_le (hs.monotone (Fin.le_last _))⟩

/-- **The points of a level, arc by arc.**  Let the points `s 0 < s 1 < … < s k` contain the
critical points of a differentiable function between `s 0` and `s k`.  The number of points of
`[s 0, s k)` where the function takes the value `r` is the number of arcs at whose start it takes
this value, or for which this value lies strictly between those at the two ends. -/
theorem ncard_level {g : ℝ → ℝ} (hg : Differentiable ℝ g) {k : ℕ} {s : Fin (k + 1) → ℝ}
    (hs : StrictMono s) (h : ∀ i : Fin k, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), deriv g t ≠ 0)
    (r : ℝ) :
    {t | t ∈ Ico (s 0) (s (Fin.last k)) ∧ g t = r}.ncard =
      {i : Fin k | r = g (s i.castSucc) ∨ r ∈ uIoo (g (s i.castSucc)) (g (s i.succ))}.ncard := by
  classical
  have hU : {t | t ∈ Ico (s 0) (s (Fin.last k)) ∧ g t = r} =
      ⋃ i : Fin k, {t | t ∈ Ico (s i.castSucc) (s i.succ) ∧ g t = r} := by
    ext t
    simp only [mem_iUnion, mem_ofPred_eq, exists_and_right, mem_Ico_iff_exists_arc hs]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i : Fin k => {t | t ∈ Ico (s i.castSucc) (s i.succ) ∧ g t = r}) := by
    have hlt : ∀ i j : Fin k, i < j →
        Disjoint {t | t ∈ Ico (s i.castSucc) (s i.succ) ∧ g t = r}
          {t | t ∈ Ico (s j.castSucc) (s j.succ) ∧ g t = r} := by
      intro i j hij
      rw [disjoint_left]
      rintro t ⟨hi, -⟩ ⟨hj, -⟩
      exact absurd (hi.2.trans_le (hs.monotone (Fin.succ_le_castSucc_iff.2 hij)))
        (not_lt.2 hj.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hlt i j hij
    · exact (hlt j i hij).symm
  have henc : {t | t ∈ Ico (s 0) (s (Fin.last k)) ∧ g t = r}.encard =
      ({i : Fin k | r = g (s i.castSucc) ∨
        r ∈ uIoo (g (s i.castSucc)) (g (s i.succ))}.ncard : ℕ∞) := by
    rw [hU, encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype]
    rw [Finset.sum_congr rfl fun i _ => encard_level_arc hg (hs Fin.castSucc_lt_succ) (h i) r]
    rw [Finset.sum_boole, ncard_eq_toFinset_card']
    congr 3
    ext i
    simp
  rw [ncard, henc]
  rfl

/-- A differentiable function without critical points strictly between `a` and `b` takes different
values at `a` and `b`. -/
theorem apply_ne_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, deriv g t ≠ 0) : g a ≠ g b := by
  intro he
  obtain ⟨t, ht, ht0⟩ := exists_deriv_eq_zero hab hg.continuous.continuousOn he
  exact h t ht ht0

/-- **The arcs of a period.**  If all critical points of a periodic function are non-degenerate,
they cut a period that starts at one of them into finitely many arcs without critical points
inside. -/
theorem exists_arcs {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hM : ∀ t, deriv g t = 0 → deriv (deriv g) t ≠ 0) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic g T) :
    ∃ (k : ℕ) (s : Fin (k + 1) → ℝ), StrictMono s ∧ s (Fin.last k) = s 0 + T ∧
      (∀ i, deriv g (s i) = 0) ∧
      ∀ i : Fin k, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), deriv g t ≠ 0 := by
  obtain ⟨m, -, hm⟩ := NondegenerateCritical.exists_forall_le_of_periodic hg.continuous hT hp 0
  have hm0 : deriv g m = 0 := IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hm)
  have hmT : deriv g (m + T) = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun s => by rw [hp m]; exact hm s)
  have hfin := NondegenerateCritical.finite_critical hg hM m (m + T)
  have hmemm : m ∈ hfin.toFinset := by
    simpa using ⟨hT.le, hm0⟩
  have hmemT : m + T ∈ hfin.toFinset := by
    simpa using ⟨hT.le, hmT⟩
  obtain ⟨k, hk⟩ : ∃ k, hfin.toFinset.card = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hmemm)
  set s := hfin.toFinset.orderEmbOfFin hk with hs
  have hmem : ∀ i, s i ∈ hfin.toFinset := fun i => Finset.orderEmbOfFin_mem _ hk i
  have hsurj : ∀ t ∈ hfin.toFinset, ∃ i, s i = t := fun t ht => by
    have : t ∈ range s := by rw [hs, Finset.range_orderEmbOfFin]; exact ht
    exact this
  have hprop : ∀ i, s i ∈ Icc m (m + T) ∧ deriv g (s i) = 0 := fun i =>
    (Finite.mem_toFinset hfin).1 (hmem i)
  have h0 : s 0 = m := by
    obtain ⟨i, hi⟩ := hsurj m hmemm
    exact le_antisymm (hi ▸ s.monotone (Fin.zero_le i)) (hprop 0).1.1
  have hl : s (Fin.last k) = m + T := by
    obtain ⟨i, hi⟩ := hsurj (m + T) hmemT
    exact le_antisymm (hprop _).1.2 (hi ▸ s.monotone (Fin.le_last i))
  refine ⟨k, s, s.strictMono, by rw [h0, hl], fun i => (hprop i).2, fun i t ht ht0 => ?_⟩
  obtain ⟨j, rfl⟩ := hsurj t ((Finite.mem_toFinset hfin).2
    ⟨⟨(hprop _).1.1.trans ht.1.le, ht.2.le.trans (hprop _).1.2⟩, ht0⟩)
  have h1 : i.castSucc < j := s.lt_iff_lt.1 ht.1
  have h2 : j < i.succ := s.lt_iff_lt.1 ht.2
  exact absurd (Fin.castSucc_lt_iff_succ_le.1 h1) (not_le.2 h2)

/-- Let the levels `r i` separate the values `c 0 < c 1 < … < c n`.  Between two different values
there are as many of the levels as there are values from the first of the two, included, to the
second, excluded. -/
theorem ncard_gap {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : StrictMono c) {r : Fin n → ℝ}
    (hr : ∀ i, c i.castSucc < r i ∧ r i < c i.succ) {p q : Fin (n + 1)} (hpq : p ≠ q) :
    {l : Fin n | r l ∈ uIoo (c p) (c q)}.ncard =
      {m : Fin (n + 1) | c m = c p ∨ c m ∈ uIoo (c p) (c q)}.ncard := by
  have h1 : ∀ (l : Fin n) (m : Fin (n + 1)), r l < c m ↔ l.castSucc < m := fun l m => by
    refine ⟨fun h => hc.lt_iff_lt.1 ((hr l).1.trans h), fun h => ?_⟩
    exact (hr l).2.trans_le (hc.monotone (Fin.castSucc_lt_iff_succ_le.1 h))
  have h2 : ∀ (l : Fin n) (m : Fin (n + 1)), c m < r l ↔ m ≤ l.castSucc := fun l m => by
    refine ⟨fun h => ?_, fun h => (hc.monotone h).trans_lt (hr l).1⟩
    exact Fin.le_castSucc_iff.2 (hc.lt_iff_lt.1 (h.trans (hr l).2))
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · rw [uIoo_of_lt (hc hlt), ← (Fin.castSucc_injective n).injOn.ncard_image]
    congr 1
    ext m
    simp only [mem_image, mem_ofPred_eq, mem_Ioo, h1, h2, hc.injective.eq_iff, hc.lt_iff_lt]
    constructor
    · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
      exact (hl1.eq_or_lt.imp Eq.symm fun h => ⟨h, hl2⟩)
    · intro h
      have hm : m < q ∧ p ≤ m := by
        rcases h with rfl | h
        · exact ⟨hlt, le_rfl⟩
        · exact ⟨h.2, h.1.le⟩
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (hm.1.trans_le (Fin.le_last q)).ne
      exact ⟨l, ⟨hm.2, hm.1⟩, rfl⟩
  · rw [uIoo_comm, uIoo_of_lt (hc hlt), ← (Fin.succ_injective n).injOn.ncard_image]
    congr 1
    ext m
    simp only [mem_image, mem_ofPred_eq, mem_Ioo, h1, h2, hc.injective.eq_iff, hc.lt_iff_lt]
    constructor
    · rintro ⟨l, ⟨hl1, hl2⟩, rfl⟩
      exact (Fin.castSucc_lt_iff_succ_le.1 hl2).eq_or_lt.imp id
        fun h => ⟨Fin.le_castSucc_iff.1 hl1, h⟩
    · intro h
      have hm : q < m ∧ m ≤ p := by
        rcases h with rfl | h
        · exact ⟨hlt, le_rfl⟩
        · exact ⟨h.1, h.2.le⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le q).trans_lt hm.1).ne'
      exact ⟨l, ⟨Fin.le_castSucc_iff.2 hm.1, Fin.castSucc_lt_iff_succ_le.2 hm.2⟩, rfl⟩

end Published2.LevelCount
