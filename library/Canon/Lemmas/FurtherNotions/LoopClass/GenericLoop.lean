/-
Closed curves with finitely many double points, all of them transverse.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.Basic

/-!
# Generic closed curves

A closed curve on a surface is given here by a continuous map `c` of the line with a period
`T > 0`.  It is *generic* if it passes at most twice through each point, twice only through
finitely many points, and there transversally.

* `FurtherNotions.LoopClass.Congruent T s t`: the parameters `s` and `t` differ by a multiple of `T`.
* `FurtherNotions.LoopClass.IsGenericLoop c T`: the closed curve `c` of period `T` is generic.
* `FurtherNotions.LoopClass.IsGenericLoop.exists_injOn`: it is injective on short intervals.
-/

open Set Topology

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S]

/-- Two parameters of a closed curve of period `T` are *congruent* if they differ by a multiple
of the period. -/
def Congruent (T s t : ℝ) : Prop := ∃ n : ℤ, s = t + n * T

/-- The closed curve `c` of period `T` is *generic*: it passes twice only through finitely many
points, never three times through a point, and at a double point the two passages run along the
two axes of a planar chart. -/
structure IsGenericLoop (c : ℝ → S) (T : ℝ) : Prop where
  /-- The period is positive. -/
  pos : 0 < T
  /-- The curve is continuous. -/
  continuous : Continuous c
  /-- The curve has period `T`. -/
  periodic : Function.Periodic c T
  /-- Through a double point the curve passes exactly twice, along the axes of a chart. -/
  double : ∀ s t, c s = c t → ¬ Congruent T s t →
    (∀ u, c u = c s → Congruent T u s ∨ Congruent T u t) ∧
      ∃ e : OpenPartialHomeomorph S ℂ, c s ∈ e.source ∧ e (c s) = 0 ∧
        (∀ᶠ u in 𝓝 s, (e (c u)).im = 0) ∧ ∀ᶠ u in 𝓝 t, (e (c u)).re = 0
  /-- There are finitely many double points. -/
  finite : {p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t}.Finite

namespace Congruent

variable {T s t u : ℝ}

/-- Every parameter is congruent to itself. -/
theorem refl (T s : ℝ) : Congruent T s s := ⟨0, by simp⟩

/-- Congruence is symmetric. -/
theorem symm (h : Congruent T s t) : Congruent T t s := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨-n, by push_cast; ring⟩

/-- Congruence is transitive. -/
theorem trans (h : Congruent T s t) (h' : Congruent T t u) : Congruent T s u := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, rfl⟩ := h'
  exact ⟨m + n, by push_cast; ring⟩

/-- Congruent parameters that are closer than the period are equal. -/
theorem eq_of_abs_sub_lt (h : Congruent T s t) (hT : 0 < T) (hst : |s - t| < T) : s = t := by
  obtain ⟨n, rfl⟩ := h
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hT] at hst
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simp [h2]

/-- Every parameter is congruent to one in a given half-open interval of length `T`. -/
theorem exists_mem_Ico (hT : 0 < T) (a t : ℝ) : ∃ t' ∈ Ico a (a + T), Congruent T t' t := by
  refine ⟨toIcoMod hT a t, toIcoMod_mem_Ico hT a t, -toIcoDiv hT a t, ?_⟩
  have h := self_sub_toIcoDiv_zsmul hT a t
  rw [← h]
  push_cast
  rw [zsmul_eq_mul]
  ring

/-- A parameter that is not congruent to `s` has no congruent parameters near `s`. -/
theorem exists_pos_forall_lt_abs_sub (hT : 0 < T) (h : ¬ Congruent T t s) :
    ∃ δ > 0, ∀ u, Congruent T u t → δ < |u - s| := by
  obtain ⟨t', ⟨h1, h2⟩, h3⟩ := exists_mem_Ico hT s t
  have hne : s < t' := lt_of_le_of_ne h1 fun h4 => h (h4 ▸ h3.symm)
  refine ⟨min (t' - s) (s + T - t') / 2, half_pos (lt_min (by linarith) (by linarith)),
    fun u hu => ?_⟩
  obtain ⟨n, rfl⟩ := hu.trans h3.symm
  have hm1 := min_le_left (t' - s) (s + T - t')
  have hm2 := min_le_right (t' - s) (s + T - t')
  rcases le_or_gt 0 n with hn | hn
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    have h5 : 0 ≤ (n : ℝ) * T := mul_nonneg hn' hT.le
    rw [abs_of_pos (by linarith)]
    linarith
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    have h5 : (n : ℝ) * T ≤ -T := by nlinarith
    rw [abs_of_neg (by linarith)]
    linarith

end Congruent

namespace IsGenericLoop

variable {c : ℝ → S} {T : ℝ}

/-- A generic closed curve takes the same value at congruent parameters. -/
theorem apply_eq (h : IsGenericLoop c T) {s t : ℝ} (hst : Congruent T s t) : c s = c t := by
  obtain ⟨n, rfl⟩ := hst
  exact h.periodic.int_mul n t

/-- A generic closed curve returns to a point only after some time. -/
theorem exists_pos_forall_eq (h : IsGenericLoop c T) (s : ℝ) :
    ∃ δ > 0, ∀ u, |u - s| ≤ δ → c u = c s → u = s := by
  by_cases hs : ∃ t, c t = c s ∧ ¬ Congruent T t s
  · obtain ⟨t, hts, hn⟩ := hs
    obtain ⟨δ, hδ, hδt⟩ := Congruent.exists_pos_forall_lt_abs_sub h.pos hn
    refine ⟨min δ (T / 2), lt_min hδ (half_pos h.pos), fun u hu hus => ?_⟩
    rcases (h.double t s hts hn).1 u (hus.trans hts.symm) with h1 | h1
    · exact absurd (hδt u h1) (not_lt.2 (hu.trans (min_le_left _ _)))
    · exact h1.eq_of_abs_sub_lt h.pos (by linarith [hu.trans (min_le_right _ _), h.pos])
  · push Not at hs
    exact ⟨T / 2, half_pos h.pos, fun u hu hus =>
      (hs u hus).eq_of_abs_sub_lt h.pos (by linarith [h.pos])⟩

/-- A generic closed curve is injective on short intervals. -/
theorem exists_injOn [T1Space S] (h : IsGenericLoop c T) (s : ℝ) :
    ∃ δ > 0, 2 * δ < T ∧ InjOn c (Icc (s - δ) (s + δ)) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.exists_pos_forall_eq s
  have hfin : ({p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t} \ {c s}).Finite :=
    h.finite.subset sdiff_subset
  have hopen : IsOpen (c ⁻¹' ({p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t} \ {c s})ᶜ) :=
    hfin.isClosed.isOpen_compl.preimage h.continuous
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.1 hopen s fun hs => hs.2 rfl
  have hT := h.pos
  refine ⟨min δ₁ (min (δ₂ / 2) (T / 4)), lt_min hδ₁ (lt_min (half_pos hδ₂) (by linarith)), ?_, ?_⟩
  · have := (min_le_right δ₁ (min (δ₂ / 2) (T / 4))).trans (min_le_right _ _)
    linarith
  intro u hu v hv huv
  have hm1 := min_le_left δ₁ (min (δ₂ / 2) (T / 4))
  have hm2 := (min_le_right δ₁ (min (δ₂ / 2) (T / 4))).trans (min_le_left _ _)
  have hm3 := (min_le_right δ₁ (min (δ₂ / 2) (T / 4))).trans (min_le_right _ _)
  have hus : |u - s| ≤ min δ₁ (min (δ₂ / 2) (T / 4)) := abs_le.2 ⟨by linarith [hu.1], by
    linarith [hu.2]⟩
  have hvs : |v - s| ≤ min δ₁ (min (δ₂ / 2) (T / 4)) := abs_le.2 ⟨by linarith [hv.1], by
    linarith [hv.2]⟩
  by_contra hne
  have hncong : ¬ Congruent T u v := fun h3 => hne (h3.eq_of_abs_sub_lt hT (by
    have h4 := abs_le.1 hus
    have h5 := abs_le.1 hvs
    exact abs_lt.2 ⟨by linarith, by linarith⟩))
  have h3 : c u = c s := by
    by_contra h4
    exact h₂ (Metric.mem_ball.2 (by
      rw [Real.dist_eq]
      linarith [hus.trans hm2])) ⟨⟨u, v, rfl, huv.symm, hncong⟩, h4⟩
  exact hne ((h₁ u (hus.trans hm1) h3).trans (h₁ v (hvs.trans hm1) (huv ▸ h3)).symm)

end IsGenericLoop

end FurtherNotions.LoopClass
