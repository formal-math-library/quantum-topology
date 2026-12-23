import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Functions of one variable with a single critical point

A smooth function on the line with exactly one critical point, where its second derivative is
positive, decreases before this point and increases after it.  If its sublevel sets are compact, it
takes every larger value exactly twice.

## Main results

* `strictMonoOn_of_deriv_eq_zero_iff`, `strictAntiOn_of_deriv_eq_zero_iff`
* `encard_preimage_eq_two_of_isCompact`
-/

variable {h : ℝ → ℝ} {t₀ : ℝ}

/-- After its single critical point, if the second derivative there is positive, a function is
strictly increasing. -/
theorem strictMonoOn_of_deriv_eq_zero_iff (hh : ContDiff ℝ 2 h)
    (hc : ∀ t, deriv h t = 0 ↔ t = t₀) (h2 : 0 < iteratedDeriv 2 h t₀) :
    StrictMonoOn h (Set.Ici t₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici t₀) hh.continuous.continuousOn fun t ht => ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  by_contra hn
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (by rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2) ((hc t₀).2 rfl)
  obtain ⟨u, hu, hut⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT ht)).exists
  rw [sign_pos (sub_pos.2 hut.1), sign_eq_one_iff] at hu
  obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc' hut.2.le
    (hh.continuous_deriv (by norm_num)).continuousOn ⟨not_lt.1 hn, hu.le⟩
  exact (hut.1.trans_le hx.1).ne' ((hc x).1 hx₀)

/-- Before its single critical point, if the second derivative there is positive, a function is
strictly decreasing. -/
theorem strictAntiOn_of_deriv_eq_zero_iff (hh : ContDiff ℝ 2 h)
    (hc : ∀ t, deriv h t = 0 ↔ t = t₀) (h2 : 0 < iteratedDeriv 2 h t₀) :
    StrictAntiOn h (Set.Iic t₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic t₀) hh.continuous.continuousOn fun t ht => ?_
  rw [interior_Iic, Set.mem_Iio] at ht
  by_contra hn
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (by rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2) ((hc t₀).2 rfl)
  obtain ⟨u, hu, hut⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht)).exists
  rw [sign_neg (sub_neg.2 hut.2), sign_eq_neg_one_iff] at hu
  obtain ⟨x, hx, hx₀⟩ := intermediate_value_Icc' hut.1.le
    (hh.continuous_deriv (by norm_num)).continuousOn ⟨hu.le, not_lt.1 hn⟩
  exact (hx.2.trans_lt hut.2).ne ((hc x).1 hx₀)

/-- A continuous function that decreases up to `t₀` and increases after it takes the value
`u > h t₀` exactly twice, if the set where it is at most `u` is compact. -/
theorem encard_preimage_eq_two_of_isCompact (hh : Continuous h) (hm : StrictMonoOn h (Set.Ici t₀))
    (ha : StrictAntiOn h (Set.Iic t₀)) {u : ℝ} (hu : h t₀ < u) (hK : IsCompact {t | h t ≤ u}) :
    (h ⁻¹' {u}).encard = 2 := by
  obtain ⟨a, ha'⟩ := hK.bddBelow
  obtain ⟨b, hb'⟩ := hK.bddAbove
  have h₁ : u < h (b + 1) := not_le.1 fun h' => absurd (hb' h') (by simp)
  have h₂ : u < h (a - 1) := not_le.1 fun h' => absurd (ha' h') (by simp)
  have hb : t₀ ≤ b + 1 := (hb' hu.le).trans (by simp)
  have ha₁ : a - 1 ≤ t₀ := le_trans (by simp) (ha' hu.le)
  obtain ⟨x, hx, hxu⟩ := intermediate_value_Icc hb hh.continuousOn ⟨hu.le, h₁.le⟩
  obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc' ha₁ hh.continuousOn ⟨hu.le, h₂.le⟩
  have hx₀ : t₀ ≠ x := fun h' => by
    subst h'
    exact hu.ne hxu
  rw [Set.encard_eq_two]
  refine ⟨x, y, fun hxy => hx₀ (le_antisymm hx.1 (hxy ▸ hy.2)), Set.ext fun t => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ht => ?_, ?_⟩
  · rcases le_total t₀ t with h' | h'
    · exact Or.inl (hm.injOn h' hx.1 (ht.trans hxu.symm))
    · exact Or.inr (ha.injOn h' hy.2 (ht.trans hyu.symm))
  · rintro (rfl | rfl)
    exacts [hxu, hyu]
