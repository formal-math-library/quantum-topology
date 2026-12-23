/-
Changes of parametrisation of tangles: increasing diffeomorphisms of the line and their extension
from a closed interval, a constructor for tangles out of component maps that agree, on the
parameter intervals, with a reparametrisation of a given tangle, and the fact that
`TangleB.IsReparam` is an equivalence relation.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Tangle.Reparam
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.RationalSurgery.TangleB

open _root_.TangleB

variable {a c : ℕ}

/-! ### Increasing diffeomorphisms of the line -/

/-- An increasing diffeomorphism of the line is smooth. -/
theorem IsIncrDiffeo.contDiff {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) : ContDiff ℝ ∞ φ :=
  h.1

/-- An increasing diffeomorphism of the line has positive derivative. -/
theorem IsIncrDiffeo.deriv_pos {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (t : ℝ) : 0 < deriv φ t :=
  h.2.1 t

/-- A function that is smooth with positive derivative on a neighbourhood of a closed interval
agrees on that interval with an increasing diffeomorphism of the line: a rescaling map given on a
box only is the restriction of one defined on the whole line. -/
theorem IsIncrDiffeo.exists_extension {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Icc a b ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ t ∈ Icc a b, 0 < deriv f t) :
    ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ EqOn g f (Icc a b) := by
  have hf' : ContDiffOn ℝ ∞ (deriv f) U := hf.deriv_of_isOpen hU le_rfl
  have hV : IsOpen (U ∩ deriv f ⁻¹' Ioi 0) := hf'.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have haV : a ∈ U ∩ deriv f ⁻¹' Ioi 0 := ⟨hIU (left_mem_Icc.2 hab), hd a (left_mem_Icc.2 hab)⟩
  have hbV : b ∈ U ∩ deriv f ⁻¹' Ioi 0 := ⟨hIU (right_mem_Icc.2 hab), hd b (right_mem_Icc.2 hab)⟩
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 hV a haV
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 hV b hbV
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε₁ ∧ δ < ε₂ :=
    ⟨min ε₁ ε₂ / 2, by positivity, by linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂],
      by linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂]⟩
  have hK : Icc (a - δ) (b + δ) ⊆ U ∩ deriv f ⁻¹' Ioi 0 := by
    intro t ht
    rcases lt_or_ge t a with hta | hta
    · exact h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
    rcases le_or_gt t b with htb | htb
    · exact ⟨hIU ⟨hta, htb⟩, hd t ⟨hta, htb⟩⟩
    · exact h2 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  -- a smooth cut-off, equal to `1` on `[a, b]` and to `0` outside `[a - δ, b + δ]`
  set χ : ℝ → ℝ := fun t =>
    MonotoneInterpolation.switch (a - δ) a t * (1 - MonotoneInterpolation.switch b (b + δ) t)
    with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t =>
    mul_nonneg (MonotoneInterpolation.switch_nonneg _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
  have hχ1 : ∀ t, χ t ≤ 1 := fun t =>
    mul_le_one₀ (MonotoneInterpolation.switch_le_one _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
      (sub_le_self _ (MonotoneInterpolation.switch_nonneg _ _ _))
  have hχin : ∀ t ∈ Icc a b, χ t = 1 := by
    intro t ht
    simp only [hχ]
    rw [MonotoneInterpolation.switch_of_ge (by linarith) ht.1,
      MonotoneInterpolation.switch_of_le (by linarith) ht.2]
    ring
  have hχout : ∀ t, t ∉ Icc (a - δ) (b + δ) → χ t = 0 := by
    intro t ht
    simp only [hχ]
    rcases lt_or_ge t (a - δ) with h | h
    · rw [MonotoneInterpolation.switch_of_le (by linarith) h.le, zero_mul]
    · have h' : b + δ ≤ t := by
        by_contra hcon
        exact ht ⟨h, (not_le.1 hcon).le⟩
      rw [MonotoneInterpolation.switch_of_ge (by linarith) h', sub_self, mul_zero]
  -- the derivative of the extension
  set ψ : ℝ → ℝ := fun t => χ t * deriv f t + (1 - χ t) with hψ
  have hψs : ContDiff ℝ ∞ ψ := by
    refine ContDiff.add ?_ (contDiff_const.sub hχs)
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Icc (a - δ) (b + δ)
    · exact hχs.contDiffAt.mul (hf'.contDiffAt (hU.mem_nhds (hK hx).1))
    · have hev : (fun t => χ t * deriv f t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
        rw [hχout t ht, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψc : Continuous ψ := hψs.continuous
  have hψpos : ∀ t, 0 < ψ t := by
    intro t
    by_cases ht : t ∈ Icc (a - δ) (b + δ)
    · have hdt : 0 < deriv f t := (hK ht).2
      simp only [hψ]
      rcases le_or_gt (χ t) (1 / 2) with hle | hgt
      · have := mul_nonneg (hχ0 t) hdt.le
        linarith
      · have := mul_pos (by linarith : 0 < χ t) hdt
        linarith [hχ1 t]
    · simp only [hψ]
      rw [hχout t ht]
      norm_num
  -- the extension
  set g : ℝ → ℝ := fun t => f a + ∫ s in a..t, ψ s with hg
  have hgd : ∀ t, HasDerivAt g (ψ t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable a t)
      (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt).const_add (f a)
  have hgderiv : deriv g = ψ := funext fun t => (hgd t).deriv
  have hgdiff : Differentiable ℝ g := fun t => (hgd t).differentiableAt
  have hgs : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.2 ⟨hgdiff, by rw [hgderiv]; exact hψs⟩
  -- a positive lower bound for the derivative
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : a - δ ≤ b + δ)) hψc.continuousOn
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ deriv g t := by
    refine ⟨min (ψ x₀) 1, lt_min (hψpos x₀) one_pos, fun t => ?_⟩
    rw [hgderiv]
    by_cases ht : t ∈ Icc (a - δ) (b + δ)
    · exact (min_le_left _ _).trans (hmin ht)
    · refine (min_le_right _ _).trans ?_
      simp only [hψ]
      rw [hχout t ht]
      norm_num
  have hmvt := mul_sub_le_image_sub_of_le_deriv hgdiff hmle
  have htop : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (g 0) (tendsto_id.const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have := hmvt hy
    simp only [id]
    linarith
  have hbot : Tendsto g atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left atBot (g 0) (tendsto_id.const_mul_atBot hm))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have := hmvt hy
    simp only [id]
    linarith
  refine ⟨g, ⟨hgs, fun t => by rw [hgderiv]; exact hψpos t, hgs.continuous.surjective htop hbot⟩,
    fun t ht => ?_⟩
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have e1 : ∫ s in a..t, ψ s = ∫ s in a..t, deriv f s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hψ]
    rw [hχin s (hsub hs)]
    ring
  have e2 : ∫ s in a..t, deriv f s = f t - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
    · exact ((hf.contDiffAt (hU.mem_nhds (hIU (hsub hx)))).differentiableAt (by simp)).hasDerivAt
    · exact (hf'.continuousOn.mono (hsub.trans hIU)).intervalIntegrable
  simp only [hg]
  rw [e1, e2]
  ring

end FurtherProofs.RationalSurgery.TangleB
