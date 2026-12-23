/-
Between two zeros of the height a curve of the double projects to an arc.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Double
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Profile

/-!
# The arcs of a closed curve between the zeros of its height

A periodic function with simple zeros is positive between a zero of positive slope and the next
zero.  A curve of the double of a system of arcs, read over such an interval and reparametrised
by the square of the height at the ends, is a regular arc which runs out of the system straight in
the coordinates of its ends.

## Main results

* `FurtherTheory.ColouredRelExists.exists_next_zero`, `exists_prev_zero`: the zeros.
* `FurtherTheory.ColouredRelExists.exists_heightArc`: the arc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

/-- A smooth function which is zero with positive slope is positive just after. -/
theorem exists_pos_right {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {t : ℝ}
    (ht : 0 < h t ∨ (h t = 0 ∧ 0 < deriv h t)) : ∃ η > 0, ∀ s ∈ Ioc t (t + η), 0 < h s := by
  rcases ht with ht | ⟨ht, ht'⟩
  · obtain ⟨r, hr, hsub⟩ :=
      Metric.mem_nhds_iff.1 ((hh.continuous.tendsto t).eventually (eventually_gt_nhds ht))
    refine ⟨r / 2, half_pos hr, fun s hs => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
      (((contDiff_infty_iff_deriv.1 hh).2.continuous.tendsto t).eventually (eventually_gt_nhds ht'))
    refine ⟨r / 2, half_pos hr, fun s hs => ?_⟩
    have hm : StrictMonoOn h (Icc t (t + r / 2)) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hh.continuous.continuousOn fun u hu => hsub (by
        rw [interior_Icc] at hu
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2])
    exact ht ▸ hm (left_mem_Icc.2 (by linarith)) (Ioc_subset_Icc_self hs) hs.1

/-- After a point at which a periodic function with simple zeros is positive, or zero with
positive slope, it stays positive up to a zero of negative slope. -/
theorem exists_next_zero {h : ℝ → ℝ} {T : ℝ} (hh : ContDiff ℝ ∞ h) (hT : 0 < T)
    (hper : Function.Periodic h T) (hs : ∀ t, h t = 0 → deriv h t ≠ 0) {z : ℝ} (hz : h z = 0)
    {t : ℝ} (ht : 0 < h t ∨ (h t = 0 ∧ 0 < deriv h t)) :
    ∃ b, t < b ∧ h b = 0 ∧ deriv h b < 0 ∧ ∀ s ∈ Ioo t b, 0 < h s := by
  obtain ⟨η, hη, hpos⟩ := exists_pos_right hh ht
  set B : Set ℝ := Ici (t + η) ∩ {s | h s ≤ 0} with hB
  have hBne : B.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t + η - z) / T)
    rw [div_lt_iff₀ hT] at hn
    refine ⟨z + n * T, by show t + η ≤ _; linarith, ?_⟩
    show h (z + n * T) ≤ 0
    rw [hper.nat_mul n z, hz]
  have hBc : IsClosed B := isClosed_Ici.inter (isClosed_le hh.continuous continuous_const)
  have hBb : BddBelow B := ⟨t + η, fun s hs => hs.1⟩
  obtain ⟨hb1, hb2⟩ : sInf B ∈ B := hBc.csInf_mem hBne hBb
  set b := sInf B
  have hb2' : h b ≤ 0 := hb2
  have hb1' : t + η ≤ b := hb1
  have hlt : ∀ s ∈ Ioo t b, 0 < h s := fun s hs' => by
    rcases le_or_gt s (t + η) with h1 | h1
    · exact hpos s ⟨hs'.1, h1⟩
    · exact not_le.1 fun h2 => (csInf_le hBb ⟨h1.le, h2⟩).not_gt hs'.2
  have hbη : t + η < b := lt_of_le_of_ne hb1'
    fun he => (hpos _ ⟨by linarith, le_rfl⟩).not_ge (he ▸ hb2')
  have hb0 : h b = 0 := by
    refine le_antisymm hb2' (not_lt.1 fun hneg => ?_)
    obtain ⟨s, hs1, hs2⟩ := intermediate_value_Ioo' hbη.le hh.continuous.continuousOn
      (show (0 : ℝ) ∈ Ioo (h b) (h (t + η)) from ⟨hneg, hpos _ ⟨by linarith, le_rfl⟩⟩)
    exact (hlt s ⟨by linarith [hs1.1], hs1.2⟩).ne' hs2
  refine ⟨b, by linarith, hb0, (lt_or_gt_of_ne (hs b hb0)).resolve_right fun hpos' => ?_, hlt⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (((contDiff_infty_iff_deriv.1 hh).2.continuous.tendsto b).eventually (eventually_gt_nhds hpos'))
  set s := max ((t + b) / 2) (b - r / 2)
  have hsb : s < b := max_lt (by linarith) (by linarith)
  have hs2 : b - r / 2 ≤ s := le_max_right _ _
  have hm : StrictMonoOn h (Icc s b) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hh.continuous.continuousOn fun u hu => hsub (by
      rw [interior_Icc] at hu
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2])
  linarith [hlt s ⟨by linarith [le_max_left ((t + b) / 2) (b - r / 2)], hsb⟩,
    hm (left_mem_Icc.2 hsb.le) (right_mem_Icc.2 hsb.le) hsb]

/-- Before a point at which a periodic function with simple zeros is positive, or zero with
negative slope, it is positive down to a zero of positive slope. -/
theorem exists_prev_zero {h : ℝ → ℝ} {T : ℝ} (hh : ContDiff ℝ ∞ h) (hT : 0 < T)
    (hper : Function.Periodic h T) (hs : ∀ t, h t = 0 → deriv h t ≠ 0) {z : ℝ} (hz : h z = 0)
    {t : ℝ} (ht : 0 < h t ∨ (h t = 0 ∧ deriv h t < 0)) :
    ∃ a, a < t ∧ h a = 0 ∧ 0 < deriv h a ∧ ∀ s ∈ Ioo a t, 0 < h s := by
  set k : ℝ → ℝ := fun s => h (-s)
  have hkd : ∀ s, deriv k s = -deriv h (-s) := fun s => deriv_comp_neg h s
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_next_zero (h := k) (T := T) (hh.comp contDiff_neg) hT
    (fun s => by simp only [k, neg_add, ← sub_eq_add_neg]; exact hper.sub_eq (-s))
    (fun s h0 hd => hs (-s) h0 (by rw [hkd] at hd; exact neg_eq_zero.1 hd)) (z := -z)
    (by simp [k, hz]) (t := -t) (by simpa [k, hkd] using ht)
  refine ⟨-b, by linarith, hb2, by rw [hkd] at hb3; linarith, fun s hs' => ?_⟩
  have := hb4 (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
  simpa [k] using this

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- **The arc over an interval of positive height.**  Let the curve `x` be regular on `(a, b)`
and be, near the two simple zeros `a` and `b` of `h`, the point `-h²` of the axis of the
coordinates `E₁` and `E₂`.  Then it is, through a change of parameter, a regular arc which runs
straight out of both ends. -/
theorem exists_heightArc {x : ℝ → F} {h : ℝ → ℝ} (hx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ x)
    (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hab : a < b) (ha : h a = 0) (hb : h b = 0)
    (ha' : 0 < deriv h a) (hb' : deriv h b < 0)
    (hreg : ∀ t ∈ Ioo a b, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) x t ≠ 0)
    {E₁ E₂ : OpenPartialHomeomorph F ℂ}
    (hE₁ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E₁ E₁.source)
    (hE₁' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E₁.symm E₁.target) (h₁0 : (0 : ℂ) ∈ E₁.target)
    (hE₂ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E₂ E₂.source)
    (hE₂' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E₂.symm E₂.target) (h₂0 : (0 : ℂ) ∈ E₂.target)
    (h₁ : ∀ᶠ t in 𝓝 a, x t = E₁.symm ((-(h t ^ 2) : ℝ) : ℂ))
    (h₂ : ∀ᶠ t in 𝓝 b, x t = E₂.symm ((-(h t ^ 2) : ℝ) : ℂ)) :
    ∃ (γ : ℝ → F) (θ : ℝ → ℝ) (η c : ℝ), 0 < η ∧ 0 < c ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Ioo (-η) (1 + η)) ∧
      (∀ s ∈ Ioo (-η) (1 + η), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0) ∧
      InjOn θ (Icc 0 1) ∧ θ '' Icc 0 1 = Icc a b ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s = x (θ s)) ∧
      (∀ s ∈ Icc (0 : ℝ) η, ((-(c * s) : ℝ) : ℂ) ∈ E₁.target ∧
        γ s = E₁.symm ((-(c * s) : ℝ) : ℂ)) ∧
      ∀ s ∈ Icc (0 : ℝ) η, ((-(c * s) : ℝ) : ℂ) ∈ E₂.target ∧
        γ (1 - s) = E₂.symm ((-(c * s) : ℝ) : ℂ) := by
  obtain ⟨ε₀, hε₀, hε₁, hε₂⟩ : ∃ ε₀ > 0,
      (∀ t, |t - a| ≤ ε₀ → x t = E₁.symm ((-(h t ^ 2) : ℝ) : ℂ)) ∧
      ∀ t, |t - b| ≤ ε₀ → x t = E₂.symm ((-(h t ^ 2) : ℝ) : ℂ) := by
    obtain ⟨r₁, hr₁, hs₁⟩ := Metric.mem_nhds_iff.1 h₁
    obtain ⟨r₂, hr₂, hs₂⟩ := Metric.mem_nhds_iff.1 h₂
    refine ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂), fun t ht => hs₁ ?_, fun t ht => hs₂ ?_⟩ <;>
      rw [Metric.mem_ball, Real.dist_eq] <;>
      linarith [min_le_left r₁ r₂, min_le_right r₁ r₂, lt_min hr₁ hr₂]
  obtain ⟨φ, c₀, ε, hc₀, hε, hεε, hεab, hφ, hφd, hφa, hφb⟩ :=
    exists_square_profile hh hab ha hb ha' hb' hε₀
  have hφ0 : φ a = 0 := by rw [hφa a ⟨le_rfl, by linarith⟩, ha]; ring
  have hφ1 : φ b = 1 := by rw [hφb b ⟨by linarith, le_rfl⟩, hb]; ring
  obtain ⟨ψ, hψs, hψ, hψ'⟩ := exists_contDiffOn_inverse hab hφ hφd hφ0 hφ1
  have hmono : StrictMonoOn φ (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hφ.continuous.continuousOn (by rwa [interior_Icc])
  set c := c₀⁻¹
  have hc : 0 < c := inv_pos.2 hc₀
  have haI : a + ε ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hbI : b - ε ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set s₁ := φ (a + ε)
  set s₂ := φ (b - ε)
  have hs₁ : s₁ ∈ Ioo (0 : ℝ) 1 := (hψ' _ haI).1
  have hs₂ : s₂ ∈ Ioo (0 : ℝ) 1 := (hψ' _ hbI).1
  have hs12 : s₁ < s₂ := hmono (Ioo_subset_Icc_self haI) (Ioo_subset_Icc_self hbI) hεab
  have hψx₁ : ∀ s ∈ Ioo (0 : ℝ) s₁, x (ψ s) = E₁.symm ((-(c * s) : ℝ) : ℂ) := fun s hs => by
    obtain ⟨hm, he⟩ := hψ s ⟨hs.1, hs.2.trans hs₁.2⟩
    have hlt : ψ s < a + ε := by
      by_contra hn
      exact absurd (hmono.monotoneOn (Ioo_subset_Icc_self haI) (Ioo_subset_Icc_self hm)
        (not_lt.1 hn)) (by rw [he]; exact not_le.2 hs.2)
    have h3 := hφa (ψ s) ⟨hm.1.le, hlt.le⟩
    rw [he] at h3
    rw [hε₁ _ (abs_le.2 ⟨by linarith [hm.1], by linarith⟩),
      show -(h (ψ s) ^ 2) = -(c * s) by simp only [c]; field_simp; linarith]
  have hψx₂ : ∀ s ∈ Ioo s₂ (1 : ℝ), x (ψ s) = E₂.symm ((-(c * (1 - s)) : ℝ) : ℂ) := fun s hs => by
    obtain ⟨hm, he⟩ := hψ s ⟨hs₂.1.trans hs.1, hs.2⟩
    have hlt : b - ε < ψ s := by
      by_contra hn
      exact absurd (hmono.monotoneOn (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hbI)
        (not_lt.1 hn)) (by rw [he]; exact not_le.2 hs.1)
    have h3 := hφb (ψ s) ⟨hlt.le, hm.2.le⟩
    rw [he] at h3
    rw [hε₂ _ (abs_le.2 ⟨by linarith, by linarith [hm.2]⟩),
      show -(h (ψ s) ^ 2) = -(c * (1 - s)) by simp only [c]; field_simp; linarith]
  set γ : ℝ → F := fun s => if s < s₁ then E₁.symm ((-(c * s) : ℝ) : ℂ)
    else if s ≤ s₂ then x (ψ s) else E₂.symm ((-(c * (1 - s)) : ℝ) : ℂ)
  have hγ₁ : ∀ s < s₁, γ s = E₁.symm ((-(c * s) : ℝ) : ℂ) := fun s hs => if_pos hs
  have hγ₂ : ∀ s > s₂, γ s = E₂.symm ((-(c * (1 - s)) : ℝ) : ℂ) := fun s hs => by
    simp only [γ, if_neg (not_lt.2 (hs12.trans hs).le), if_neg (not_le.2 hs)]
  have hγm : ∀ s ∈ Ioo (0 : ℝ) 1, γ s = x (ψ s) := fun s hs => by
    simp only [γ]
    split_ifs with h3 h4
    · exact (hψx₁ s ⟨hs.1, h3⟩).symm
    · rfl
    · exact (hψx₂ s ⟨not_le.1 h4, hs.2⟩).symm
  -- the straight pieces
  obtain ⟨η, hη, hη₁, hη₂, hηt⟩ : ∃ η > 0, η < s₁ ∧ η < 1 - s₂ ∧ ∀ s, |s| ≤ η →
      ((-(c * s) : ℝ) : ℂ) ∈ E₁.target ∧ ((-(c * s) : ℝ) : ℂ) ∈ E₂.target := by
    have hcont : Continuous fun s : ℝ => ((-(c * s) : ℝ) : ℂ) := by fun_prop
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
      (inter_mem ((hcont.tendsto' 0 0 (by simp)).eventually (E₁.open_target.mem_nhds h₁0))
        ((hcont.tendsto' 0 0 (by simp)).eventually (E₂.open_target.mem_nhds h₂0)))
    refine ⟨min (r / 2) (min (s₁ / 2) ((1 - s₂) / 2)),
      lt_min (half_pos hr) (lt_min (half_pos hs₁.1) (by linarith [hs₂.2])), ?_, ?_,
      fun s hs => hsub ?_⟩
    · linarith [min_le_right (r / 2) (min (s₁ / 2) ((1 - s₂) / 2)),
        min_le_left (s₁ / 2) ((1 - s₂) / 2), hs₁.1]
    · linarith [min_le_right (r / 2) (min (s₁ / 2) ((1 - s₂) / 2)),
        min_le_right (s₁ / 2) ((1 - s₂) / 2), hs₂.2]
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith [min_le_left (r / 2) (min (s₁ / 2) ((1 - s₂) / 2))]
  have hloc : ∀ s ∈ Ioo (-η) (1 + η),
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ s ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s ≠ 0 := by
    intro s hs
    by_cases hsm : s ∈ Ioo (0 : ℝ) 1
    · have hev : γ =ᶠ[𝓝 s] fun u => x (ψ u) := by
        filter_upwards [Ioo_mem_nhds hsm.1 hsm.2] with u hu using hγm u hu
      have hψd : ContDiffAt ℝ ∞ ψ s := hψs.contDiffAt (Ioo_mem_nhds hsm.1 hsm.2)
      refine ⟨((hx _).comp s hψd.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      have hψ1 : deriv ψ s ≠ 0 := fun h0 => by
        have h1 := (hφ.differentiable (by simp) (ψ s)).hasDerivAt.comp s
          (hψd.differentiableAt (by simp)).hasDerivAt
        have h2 : HasDerivAt (φ ∘ ψ) 1 s := (hasDerivAt_id s).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hsm.1 hsm.2] with u hu using (hψ u hu).2)
        rw [h0, mul_zero] at h1
        exact one_ne_zero (h2.unique h1)
      exact mfderiv_comp_ne_zero_of_hasDerivAt (hx.mdifferentiable (by simp) _)
        (hψd.differentiableAt (by simp)).hasDerivAt hψ1 (hreg _ (hψ s hsm).1)
    · rcases not_and_or.1 hsm with h3 | h3
      · rw [not_lt] at h3
        have hlin : HasDerivAt (fun u => -(c * u)) (-c) s := by
          simpa using ((hasDerivAt_id s).const_mul c).fun_neg
        have hmem : ((-(c * s) : ℝ) : ℂ) ∈ E₁.target :=
          (hηt s (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)).1
        have hev : γ =ᶠ[𝓝 s] (fun v : ℝ => E₁.symm (v : ℂ)) ∘ fun u => -(c * u) := by
          filter_upwards [Iio_mem_nhds (show s < s₁ by linarith [hs₁.1])] with u hu using hγ₁ u hu
        have hax : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun v : ℝ => E₁.symm (v : ℂ)) (-(c * s)) :=
          (hE₁'.contMDiffAt (E₁.open_target.mem_nhds hmem)).comp _
            Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt
        refine ⟨(hax.comp s (by fun_prop : ContDiff ℝ ∞ fun u => -(c * u)).contMDiff.contMDiffAt
          ).congr_of_eventuallyEq hev, ?_⟩
        rw [hev.mfderiv_eq]
        exact mfderiv_comp_ne_zero_of_hasDerivAt (hax.mdifferentiableAt (by simp)) hlin
          (neg_ne_zero.2 hc.ne') (mfderiv_axis_ne_zero hE₁ hE₁' hmem)
      · rw [not_lt] at h3
        have hlin : HasDerivAt (fun u => -(c * (1 - u))) c s := by
          simpa using (((hasDerivAt_id s).const_sub 1).const_mul c).fun_neg
        have hmem : ((-(c * (1 - s)) : ℝ) : ℂ) ∈ E₂.target :=
          (hηt (1 - s) (abs_le.2 ⟨by linarith [hs.2], by linarith⟩)).2
        have hev : γ =ᶠ[𝓝 s] (fun v : ℝ => E₂.symm (v : ℂ)) ∘ fun u => -(c * (1 - u)) := by
          filter_upwards [Ioi_mem_nhds (show s₂ < s by linarith [hs₂.2])] with u hu using hγ₂ u hu
        have hax : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun v : ℝ => E₂.symm (v : ℂ))
            (-(c * (1 - s))) :=
          (hE₂'.contMDiffAt (E₂.open_target.mem_nhds hmem)).comp _
            Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt
        refine ⟨(hax.comp s
          (by fun_prop : ContDiff ℝ ∞ fun u => -(c * (1 - u))).contMDiff.contMDiffAt
          ).congr_of_eventuallyEq hev, ?_⟩
        rw [hev.mfderiv_eq]
        exact mfderiv_comp_ne_zero_of_hasDerivAt (hax.mdifferentiableAt (by simp)) hlin hc.ne'
          (mfderiv_axis_ne_zero hE₂ hE₂' hmem)
  -- the parameter
  set θ : ℝ → ℝ := fun s => if s ≤ 0 then a else if 1 ≤ s then b else ψ s
  have hθ : ∀ s ∈ Ioo (0 : ℝ) 1, θ s = ψ s := fun s hs => by
    simp only [θ, if_neg (not_le.2 hs.1), if_neg (not_le.2 hs.2)]
  have hθ0 : θ 0 = a := by simp [θ]
  have hθ1 : θ 1 = b := by simp [θ]
  have hθm : ∀ s ∈ Icc (0 : ℝ) 1, θ s ∈ Icc a b ∧ φ (θ s) = s := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with rfl | h3
    · rw [hθ0]; exact ⟨left_mem_Icc.2 hab.le, hφ0⟩
    rcases eq_or_lt_of_le hs.2 with rfl | h4
    · rw [hθ1]; exact ⟨right_mem_Icc.2 hab.le, hφ1⟩
    · rw [hθ s ⟨h3, h4⟩]; exact ⟨Ioo_subset_Icc_self (hψ s ⟨h3, h4⟩).1, (hψ s ⟨h3, h4⟩).2⟩
  refine ⟨γ, θ, η, c, hη, hc, fun s hs => (hloc s hs).1.contMDiffWithinAt,
    fun s hs => (hloc s hs).2,
    fun s hs s' hs' he => by rw [← (hθm s hs).2, he, (hθm s' hs').2],
    Subset.antisymm (image_subset_iff.2 fun s hs => (hθm s hs).1) fun t ht => ?_,
    fun s hs => ?_, fun s hs => ⟨(hηt s (by rw [abs_of_nonneg hs.1]; exact hs.2)).1,
      hγ₁ s (by linarith [hs.2])⟩,
    fun s hs => ⟨(hηt s (by rw [abs_of_nonneg hs.1]; exact hs.2)).2, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | h3
    · exact ⟨0, left_mem_Icc.2 zero_le_one, hθ0⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h4
    · exact ⟨1, right_mem_Icc.2 zero_le_one, hθ1⟩
    · exact ⟨φ t, Ioo_subset_Icc_self (hψ' t ⟨h3, h4⟩).1,
        (hθ _ (hψ' t ⟨h3, h4⟩).1).trans (hψ' t ⟨h3, h4⟩).2⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | h3
    · rw [hγ₁ 0 hs₁.1, hθ0, hε₁ a (by simp [hε₀.le]), ha]
      simp
    rcases eq_or_lt_of_le hs.2 with rfl | h4
    · rw [hγ₂ 1 hs₂.2, hθ1, hε₂ b (by simp [hε₀.le]), hb]
      simp
    · rw [hθ s ⟨h3, h4⟩, hγm s ⟨h3, h4⟩]
  · rw [hγ₂ (1 - s) (by linarith [hs.2]), sub_sub_cancel]

end FurtherTheory.ColouredRelExists
