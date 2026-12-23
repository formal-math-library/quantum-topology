/-
Point measures from the values near a crossing.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart

/-!
# Point measures from the values near a crossing

The middle of a quarter can be joined off the curves to points as near the crossing as one likes.
So the point measure of a function that is constant on the regions is a mean of values near the
crossing; and a crossing chart can be cut down into any neighbourhood of the crossing.

## Main results

* `FloerAnalysis.abs_pointMeasureAt_sub_le`: bounds near the crossing bound the point measure.
* `FloerAnalysis.exists_isCrossingChart_of_germ`: a chart cut down serves families with the same
  germs.
-/

noncomputable section

open Set Filter Topology Metric Manifold3

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {f : S → ℤ}
  {p : S}

/-- Near the crossing there is a point of the region of the middle of each quarter. -/
theorem exists_apply_eq_quadrantPoint
    (hf : ∀ x ∈ offCurves a b, ∀ y ∈ connectedComponentIn (offCurves a b) x, f y = f x)
    {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c) {U : Set S} (hU : U ∈ 𝓝 p)
    (j : ZMod 4) : ∃ y ∈ U ∩ offCurves a b, f y = f (quadrantPoint c j) := by
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (((continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0))).preimage_mem_nhds
      (show U ∈ 𝓝 ((c.symm 0 : S)) from hc.2.1.symm ▸ hU))
  obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball j hr
  have := hc.cornerSet_subset j ⟨z, hz, rfl⟩
  exact ⟨_, ⟨hrU hzr, this.2⟩, CornerChart.apply_eq_quadrantPoint hf hc hz⟩

/-- If the values near a crossing are within `R` of `c`, so is the point measure. -/
theorem abs_pointMeasureAt_sub_le
    (hf : ∀ x ∈ offCurves a b, ∀ y ∈ connectedComponentIn (offCurves a b) x, f y = f x)
    (hp : IsCrossing a b p) {c R : ℚ}
    (h : ∀ᶠ y in 𝓝 p, y ∈ offCurves a b → |(f y : ℚ) - c| ≤ R) :
    |pointMeasureAt a b f p - c| ≤ R := by
  rw [pointMeasureAt, dif_pos hp]
  have hj : ∀ j, |(f (quadrantPoint (crossingChart hp) j) : ℚ) - c| ≤ R := fun j => by
    obtain ⟨y, ⟨hy, hyo⟩, he⟩ :=
      exists_apply_eq_quadrantPoint hf (Classical.choose_spec hp) h j
    exact he ▸ hy hyo
  have e : ∀ q : ZMod 4 → ℚ, ∑ j, q j = q 0 + q 1 + q 2 + q 3 := Fin.sum_univ_four
  rw [e, show ((f (quadrantPoint (crossingChart hp) 0) : ℚ) +
      f (quadrantPoint (crossingChart hp) 1) + f (quadrantPoint (crossingChart hp) 2) +
      f (quadrantPoint (crossingChart hp) 3)) / 4 - c =
    ((f (quadrantPoint (crossingChart hp) 0) - c : ℚ) + (f (quadrantPoint (crossingChart hp) 1) - c)
      + (f (quadrantPoint (crossingChart hp) 2) - c)
      + (f (quadrantPoint (crossingChart hp) 3) - c)) / 4 by ring, abs_div, abs_of_pos
    (show (0 : ℚ) < 4 by norm_num), div_le_iff₀ (show (0 : ℚ) < 4 by norm_num)]
  have h0 := abs_le.1 (hj 0)
  have h1 := abs_le.1 (hj 1)
  have h2 := abs_le.1 (hj 2)
  have h3 := abs_le.1 (hj 3)
  rw [abs_le]
  constructor <;> linarith

/-- A crossing chart cut down to a small disc is a crossing chart of two sets with the germs of
the first two. -/
theorem exists_isCrossingChart_of_germ {A B A' B' : Set S}
    {c : OpenPartialHomeomorph (univ : Set S) ℂ} (hc : IsCrossingChart univ A B p c)
    {U : Set S} (hU : U ∈ 𝓝 p) (hA : ∀ y ∈ U, (y ∈ A ↔ y ∈ A')) (hB : ∀ y ∈ U, (y ∈ B ↔ y ∈ B')) :
    ∃ c' : OpenPartialHomeomorph (univ : Set S) ℂ, IsCrossingChart univ A B p c' ∧
      IsCrossingChart univ A' B' p c' ∧ ∀ z ∈ ball (0 : ℂ) 1, (c'.symm z : S) ∈ U := by
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
    (((continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0))).preimage_mem_nhds
      (show U ∈ 𝓝 ((c.symm 0 : S)) from hc.2.1.symm ▸ hU))
  set r := min ε 1
  have hr : 0 < r := lt_min hε one_pos
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((r : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'))
  let c' := (c.restrOpen (c.source ∩ c ⁻¹' ball 0 r)
    (c.isOpen_inter_preimage isOpen_ball)).trans m.toOpenPartialHomeomorph
  have hsymm : ∀ z : ℂ, c'.symm z = c.symm (r * z) := fun z => by
    simp [c', m]
  have hball : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → (r : ℂ) * z ∈ ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hz
  have ht : c'.target = ball 0 1 := by
    have hr1 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
    ext z
    simp only [c', m, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.mulLeft₀_symm_apply, inv_inv]
    refine ⟨fun h => ?_, fun hz => ⟨hc.1 ▸ hr1 (hball z hz),
      c.map_target (hc.1 ▸ hr1 (hball z hz)), ?_⟩⟩
    · have h2 : c (c.symm ((r : ℂ) * z)) ∈ ball (0 : ℂ) r := h.2.2
      rw [c.right_inv h.1, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le] at h2
      exact mem_ball_zero_iff.2 (by nlinarith)
    · change c (c.symm ((r : ℂ) * z)) ∈ ball (0 : ℂ) r
      rw [c.right_inv (hc.1 ▸ hr1 (hball z hz))]
      exact hball z hz
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, (c'.symm z : S) ∈ U := fun z hz => by
    rw [hsymm]
    exact hεU (ball_subset_ball (min_le_left _ _) (hball z hz))
  have hax : ∀ z ∈ ball (0 : ℂ) 1,
      ((c'.symm z : S) ∈ A ↔ z.im = 0) ∧ ((c'.symm z : S) ∈ B ↔ z.re = 0) := fun z hz => by
    have h := hc.2.2 _ (ball_subset_ball (min_le_right _ _) (hball z hz))
    rw [hsymm]
    simpa [hr.ne'] using h
  have hp : (c'.symm 0 : S) = p := by rw [hsymm, mul_zero]; exact hc.2.1
  refine ⟨c', ⟨ht, hp, hax⟩, ⟨ht, hp, fun z hz => ?_⟩, hmem⟩
  rw [← hA _ (hmem z hz), ← hB _ (hmem z hz)]
  exact hax z hz

end FloerAnalysis
