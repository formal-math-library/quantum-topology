/-
Families of maps of the annulus that turn no less than their boundary maps.
-/
import Canon.Lemmas.Topology.CircleFamily

/-!
# Turning an annulus forward

Two increasing maps `a` and `b` of the line that commute with the period are joined by a family
that first rises from `a` to `max a b` and then falls to `b`.  An orbit of the lower half stays
ahead of an orbit of `a`, one of the upper half ahead of an orbit of `b`.  So every family over the
unit interval can be changed between its ends so that no point turns less than the nearest end.

## Main definition

* `FurtherTheorems.FibredClass.IsNearEnd r e`: the end `e` of the unit interval is nearest to `r`.

## Main result

* `FurtherTheorems.FibredClass.exists_turn`: the changed family.
-/

open Set Real Function

namespace FurtherTheorems.FibredClass

/-- The end `e` of the unit interval is nearest to `r`. -/
def IsNearEnd (r e : unitInterval) : Prop :=
  e = 0 ∧ (r : ℝ) ≤ 1 / 2 ∨ e = 1 ∧ 1 / 2 ≤ (r : ℝ)

theorem IsNearEnd.symm {r e : unitInterval} (h : IsNearEnd r e) :
    IsNearEnd (unitInterval.symm r) (unitInterval.symm e) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact .inr ⟨unitInterval.symm_zero, by rw [unitInterval.coe_symm_eq]; linarith⟩
  · exact .inl ⟨unitInterval.symm_one, by rw [unitInterval.coe_symm_eq]; linarith⟩

theorem notMem_Ioo_iff {r : unitInterval} : r ∉ Ioo (0 : unitInterval) 1 ↔ r = 0 ∨ r = 1 := by
  constructor
  · intro h
    by_contra! hc
    exact h ⟨unitInterval.pos_iff_ne_zero.2 hc.1, unitInterval.lt_one_iff_ne_one.2 hc.2⟩
  · rintro (rfl | rfl) h
    exacts [lt_irrefl _ h.1, lt_irrefl _ h.2]

/-- **Turning an annulus forward.**  A family `F` of increasing maps of the line that commute with
the period is changed between its ends so that no point falls behind the nearest end. -/
theorem exists_turn {F : unitInterval × ℝ → ℝ} (hF : Continuous F)
    (hper : ∀ r x, F (r, x + 2 * π) = F (r, x) + 2 * π)
    (hmono : ∀ r, StrictMono fun x => F (r, x)) :
    ∃ K : unitInterval × ℝ → ℝ, Continuous K ∧ (∀ r x, K (r, x + 2 * π) = K (r, x) + 2 * π) ∧
      (∀ r, StrictMono fun x => K (r, x)) ∧
      (∀ r ∉ Ioo (0 : unitInterval) 1, ∀ x, K (r, x) = F (r, x)) ∧
      ∀ r e x x', IsNearEnd r e → x' ≤ x → K (e, x') ≤ K (r, x) := by
  -- the two ends are at bounded distance
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |F (0, x) - F (1, x)| ≤ M := by
    have hp : Periodic (fun x => F (0, x) - F (1, x)) (2 * π) := fun x => by
      simp only [hper]
      ring
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (0 + 2 * π))
      (f := fun x => F (0, x) - F (1, x)) (by fun_prop)
    refine ⟨M, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ two_pi_pos x
    exact hxy ▸ hM y ⟨hy.1, by linarith [hy.2]⟩
  set K : unitInterval × ℝ → ℝ := fun q => max (F (0, q.2) - M * max (2 * (q.1 : ℝ) - 1) 0)
    (F (1, q.2) - M * max (1 - 2 * (q.1 : ℝ)) 0) with hK
  have h0 : ∀ x, K (0, x) = F (0, x) := fun x => by
    simp only [hK, Icc.coe_zero]
    norm_num
    linarith [(abs_le.1 (hM x)).1]
  have h1 : ∀ x, K (1, x) = F (1, x) := fun x => by
    simp only [hK, Icc.coe_one]
    norm_num
    linarith [(abs_le.1 (hM x)).2]
  refine ⟨K, by fun_prop, fun r x => ?_, fun r x y hxy => max_lt_max
    (sub_lt_sub_right (hmono 0 hxy) _) (sub_lt_sub_right (hmono 1 hxy) _), fun r hr x => ?_, ?_⟩
  · simp only [hK, hper, ← max_add_add_right]
    congr 1 <;> ring
  · rcases notMem_Ioo_iff.1 hr with rfl | rfl
    exacts [h0 x, h1 x]
  · rintro r e x x' (⟨rfl, h⟩ | ⟨rfl, h⟩) hx
    · rw [h0]
      refine ((hmono 0).monotone hx).trans (le_max_of_le_left ?_)
      simp only
      rw [max_eq_right (by linarith), mul_zero, sub_zero]
    · rw [h1]
      refine ((hmono 1).monotone hx).trans (le_max_of_le_right ?_)
      simp only
      rw [max_eq_right (by linarith), mul_zero, sub_zero]

end FurtherTheorems.FibredClass
