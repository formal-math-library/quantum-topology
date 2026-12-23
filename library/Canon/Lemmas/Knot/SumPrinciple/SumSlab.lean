/-
The slab around the plane `x = 0` in which three curves in sum position are the unit circle.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.StandardCurves

/-!
# The slab of a sum position

Two periodic curves of a sum position agree with the unit circle of the plane `z = 0` near the
plane `x = 0`, and stay on their own side of that plane elsewhere.  By compactness of a period
this holds with one margin: there is a slab `|x| < η` outside which the first summand has
`x ≤ -η` once it has left the circle, and the second `x ≥ η`.

## Main statements

* `Knot.exists_forall_le_neg_of_periodic`: a continuous periodic function that is negative on a
  sublevel set of another continuous periodic function is bounded away from zero there.
* `Knot.IsSumPosition.exists_slab`: the slab of a sum position.
-/

open Set

namespace Knot

/-- A continuous periodic function `f` that is negative wherever a second continuous periodic
function `g` is at most `c` is at most `-δ` there, for some `δ > 0`. -/
theorem exists_forall_le_neg_of_periodic {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hg : Continuous g) (hpf : Function.Periodic f T) (hpg : Function.Periodic g T) {c : ℝ}
    (h : ∀ t, g t ≤ c → f t < 0) : ∃ δ > 0, ∀ t, g t ≤ c → f t ≤ -δ := by
  have hcomp : IsCompact (Icc 0 T ∩ g ⁻¹' Iic c) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hg)
  -- every parameter has a representative in one period
  have hred : ∀ t, ∃ s ∈ Icc 0 T, f s = f t ∧ g s = g t := by
    intro t
    have hmem := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at hmem
    refine ⟨toIcoMod hT 0 t, Ico_subset_Icc_self hmem, ?_, ?_⟩
    · rw [← self_sub_toIcoDiv_zsmul, hpf.sub_zsmul_eq]
    · rw [← self_sub_toIcoDiv_zsmul, hpg.sub_zsmul_eq]
  rcases (Icc 0 T ∩ g ⁻¹' Iic c).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    obtain ⟨s, hs, -, hgs⟩ := hred t
    exact absurd (show s ∈ Icc 0 T ∩ g ⁻¹' Iic c from ⟨hs, by simpa [hgs] using ht⟩)
      (by simp [hemp])
  · obtain ⟨s₀, hs₀, hmax⟩ := hcomp.exists_isMaxOn hne hf.continuousOn
    refine ⟨-f s₀, neg_pos.2 (h s₀ hs₀.2), fun t ht => ?_⟩
    obtain ⟨s, hs, hfs, hgs⟩ := hred t
    rw [neg_neg, ← hfs]
    exact hmax ⟨hs, by simpa [hgs] using ht⟩

/-- **The slab of a sum position.**  If `k₁`, `k₂` are continuous, `2π`-periodic curves and
`(k₁, k₂, k)` is in sum position, there is a margin `0 < η ≤ 1` such that `k₁` is the unit circle
where `cos t > -η` and has first coordinate at most `-η` elsewhere, while `k₂` is the unit circle
where `cos t < η` and has first coordinate at least `η` elsewhere. -/
theorem IsSumPosition.exists_slab {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)} (hk₁ : Continuous k₁)
    (hper₁ : Function.Periodic k₁ (2 * Real.pi)) (hk₂ : Continuous k₂)
    (hper₂ : Function.Periodic k₂ (2 * Real.pi)) (h : IsSumPosition k₁ k₂ k) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (∀ t, -η < Real.cos t → k₁ t = unknotCurve t) ∧
      (∀ t, Real.cos t ≤ -η → k₁ t 0 ≤ -η) ∧ (∀ t, Real.cos t < η → k₂ t = unknotCurve t) ∧
      ∀ t, η ≤ Real.cos t → η ≤ k₂ t 0 := by
  obtain ⟨⟨c₁, hc₁, hcirc₁, hneg₁⟩, ⟨c₂, hc₂, hcirc₂, hpos₂⟩, -, -⟩ := h
  have hcoord : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
  -- the first summand off the circle
  obtain ⟨δ₁, hδ₁, hle₁⟩ := exists_forall_le_neg_of_periodic (f := fun t => k₁ t 0)
    (g := Real.cos) (c := c₁) Real.two_pi_pos (hcoord.comp hk₁) Real.continuous_cos
    (fun t => by simp only [hper₁ t]) Real.cos_periodic
    (fun t ht => hneg₁ t (ht.trans_lt hc₁))
  -- the second summand off the circle
  obtain ⟨δ₂, hδ₂, hle₂⟩ := exists_forall_le_neg_of_periodic (f := fun t => -k₂ t 0)
    (g := fun t => -Real.cos t) (c := -c₂) Real.two_pi_pos (hcoord.comp hk₂).neg
    Real.continuous_cos.neg (fun t => by simp only [hper₂ t])
    (fun t => by simp only [Real.cos_periodic t])
    (fun t ht => neg_neg_of_pos (hpos₂ t (hc₂.trans_le (neg_le_neg_iff.1 ht))))
  refine ⟨min 1 (min (min (-c₁) c₂) (min δ₁ δ₂)), ?_, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · exact lt_min one_pos (lt_min (lt_min (neg_pos.2 hc₁) hc₂) (lt_min hδ₁ hδ₂))
  · intro t ht
    have hη : min 1 (min (min (-c₁) c₂) (min δ₁ δ₂)) ≤ -c₁ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    exact hcirc₁ t (by linarith)
  · intro t ht
    have hη : min 1 (min (min (-c₁) c₂) (min δ₁ δ₂)) ≤ δ₁ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rcases le_or_gt (Real.cos t) c₁ with hc | hc
    · exact (hle₁ t hc).trans (neg_le_neg hη)
    · rw [hcirc₁ t hc]
      simpa using ht
  · intro t ht
    have hη : min 1 (min (min (-c₁) c₂) (min δ₁ δ₂)) ≤ c₂ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact hcirc₂ t (ht.trans_le hη)
  · intro t ht
    have hη : min 1 (min (min (-c₁) c₂) (min δ₁ δ₂)) ≤ δ₂ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rcases le_or_gt c₂ (Real.cos t) with hc | hc
    · have := hle₂ t (neg_le_neg hc)
      linarith
    · rw [hcirc₂ t hc]
      simpa using ht

end Knot
