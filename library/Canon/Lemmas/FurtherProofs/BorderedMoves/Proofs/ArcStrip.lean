/-
Strips along the arcs of a system of α-curves.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Ends
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.ArcPaths
import Canon.Lemmas.FurtherProofs.BorderedMoves.Strips

/-!
# Strips along arcs of α-curves

Outside a small disc at the puncture an arc of a system has a strip which near its two ends is
the chart at the puncture in logarithmic coordinates.

## Main results

* `FurtherProofs.exists_arcStrip`: the strip.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function BorderedFloer BorderedFloer.Gluing HeegaardFloer FloerAnalysis
  FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Baer

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The chart at the puncture in logarithmic coordinates is a strip along a ray. -/
theorem isStripAt_endChart {γ : ℝ → H.Surface} {c : ℂ} (hc : c ≠ 0) {ε θ s : ℝ} (hε : 0 < ε)
    (hs : ‖(ε : ℂ) * Complex.exp (c * s + θ * Complex.I)‖ < 1)
    (hγ : ∀ᶠ t : ℝ in 𝓝 s, H.endChart.symm (ε * Complex.exp (c * t + θ * Complex.I)) = γ t) :
    IsStripAt γ (fun w => H.endChart.symm (ε * Complex.exp (c * w + θ * Complex.I))) s := by
  have hD := FloerTheory.BorderedSides.isDisc_endChart_symm H
  set h : ℂ → ℂ := fun w => ε * Complex.exp (c * w + θ * Complex.I)
  have hh : ∀ w : ℂ, HasDerivAt h (ε * (Complex.exp (c * w + θ * Complex.I) * c)) w := fun w => by
    have h1 : HasDerivAt (fun w : ℂ => c * w + θ * Complex.I) c w := by
      simpa using ((hasDerivAt_id w).const_mul c).add_const (θ * Complex.I)
    exact h1.cexp.const_mul (ε : ℂ)
  have hhs : ContDiff ℝ ∞ h := by fun_prop
  have hcs : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart.symm z := fun z hz =>
    hD.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hz)
  refine ⟨?_, ?_, hγ⟩
  · filter_upwards [hhs.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs))] with w hw
    exact (hcs _ hw).comp w hhs.contMDiff.contMDiffAt
  · have := det_mfderiv_comp (g := H.endChart.symm) (f := h) (x := (s : ℂ))
      ((hcs _ (mem_ball_zero_iff.2 hs)).mdifferentiableAt (by simp))
      (hhs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    refine lt_of_lt_of_eq (mul_pos (hD.det_pos _ (mem_ball_zero_iff.2 hs)) ?_) this.symm
    rw [mfderiv_eq_fderiv, ((hh s).hasFDerivAt.restrictScalars ℝ).fderiv]
    exact det_restrictScalars_pos _ (by simp [hc, hε.ne', Complex.exp_ne_zero])

/-- In the disc at the puncture the points of an arc of a system are on its rays. -/
theorem eq_linePoint_of_mem (A : AlphaSystem H) {q : Fin (4 * k)} {z : ℂ} (hz : ‖z‖ < A.1)
    (h : H.endChart.symm z ∈ range (A.2.arc (Z.matching q))) :
    H.endChart.symm z = linePoint H q ‖z‖ ∨
      H.endChart.symm z = linePoint H (Z.partner q) ‖z‖ := by
  have hA : 0 < (A.1 : ℝ) := A.1.2.1
  have hz' : z = ((A.1 : ℝ) : ℂ) * (((A.1 : ℝ) : ℂ)⁻¹ * z) := by
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hA.ne'), one_mul]
  have hn : ‖((A.1 : ℝ) : ℂ)⁻¹ * z‖ < 1 := by
    rwa [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le, inv_mul_lt_one₀ hA]
  rw [hz', A.2.arc_rays _ _ (mem_ball_zero_iff.2 hn)] at h
  rcases h with h | ⟨p, hp, h⟩
  · have : z = 0 := by rw [hz', h, mul_zero]
    simp [linePoint, this]
  · have hzp := (ray_iff_scaled hA _ _).1 h
    rw [← hz'] at hzp
    rcases Z.eq_or_eq_partner hp with rfl | rfl
    · exact .inl (congrArg H.endChart.symm hzp)
    · exact .inr (congrArg H.endChart.symm hzp)

/-- **A strip along an arc.**  It has given ends near the puncture. -/
theorem exists_arcStrip (A : AlphaSystem H) (q : Fin (4 * k)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (S : ℂ → H.Surface) (γ : ℝ → H.Surface),
      (∀ s ∈ Icc (-Real.log 2) (Real.log 2), IsStripAt γ S s ∧ γ s ∉ ⋃ i, range (A.2.alpha i)) ∧
      InjOn γ (Icc (-Real.log 2) (Real.log 2)) ∧
      γ '' Icc (-Real.log 2) (Real.log 2) =
        range (A.2.arc (Z.matching q)) \ endDisc H (ε / 2) ∧
      (∀ s ∈ Ioo (-Real.log 2) (Real.log 2), γ s ∉ H.endChart.symm '' closedBall 0 (ε / 2)) ∧
      (∀ᶠ w in 𝓝 ((-Real.log 2 : ℝ) : ℂ),
        S w = H.endChart.symm (ε * Complex.exp (w + H.angle q * Complex.I))) ∧
      ∀ᶠ w in 𝓝 ((Real.log 2 : ℝ) : ℂ),
        S w = H.endChart.symm (ε * Complex.exp (-w + H.angle (Z.partner q) * Complex.I)) := by
  obtain ⟨Γ, η, hη, hreg, hinj, him, h0, h1⟩ := exists_systemLoop A q one_pos
  obtain ⟨δ, hδ, h0⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨δ', hδ', h1⟩ := Metric.eventually_nhds_iff.1 h1
  have hA : 0 < (A.1 : ℝ) := A.1.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hδ hδ') (lt_min hA one_pos))] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < δ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε < δ' := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε < A.1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε4 : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hel : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  -- the parameter
  obtain ⟨τ, hτs, hτd, hτ0, hτ1⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun s => ε * Real.exp s) (κ₂ := fun s => 1 - ε * Real.exp (-s))
    (show -Real.log 2 < Real.log 2 by linarith)
    (Eventually.of_forall fun t => ⟨by fun_prop, by
      rw [((Real.hasDerivAt_exp t).const_mul ε).deriv]
      exact mul_pos hε0 (Real.exp_pos t)⟩)
    (Eventually.of_forall fun t => ⟨by fun_prop, by
      have := ((((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul ε).const_sub 1)
      rw [show deriv (fun s => 1 - ε * Real.exp (-s)) t = _ from this.deriv]
      linarith [mul_pos hε0 (Real.exp_pos (-t))]⟩)
    (by rw [hel]; linarith)
  have hτm : StrictMono τ := strictMono_of_deriv_pos hτd
  have hτa : τ (-Real.log 2) = ε / 2 := by
    rw [hτ0.self_of_nhds]
    simp only [hel]
    ring
  have hτb : τ (Real.log 2) = 1 - ε / 2 := by
    rw [hτ1.self_of_nhds]
    simp only [hel]
    ring
  have hτI : τ '' Icc (-Real.log 2) (Real.log 2) = Icc (ε / 2) (1 - ε / 2) := by
    rw [← hτb, ← hτa]
    refine Subset.antisymm ?_ (intermediate_value_Icc (by linarith) hτs.continuous.continuousOn)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hτm.monotone hs.1, hτm.monotone hs.2⟩
  have hτmem : ∀ s ∈ Icc (-Real.log 2) (Real.log 2), τ s ∈ Icc (ε / 2) (1 - ε / 2) := fun s hs =>
    hτI ▸ mem_image_of_mem τ hs
  set γ : ℝ → H.Surface := fun s => Γ (τ s)
  have hstrip : ∀ s ∈ Icc (-Real.log 2) (Real.log 2), ∃ E, IsStripAt γ E s := fun s hs => by
    have hI : Ioo (-η) (1 + η) ∈ 𝓝 (τ s) := Ioo_mem_nhds (by linarith [(hτmem s hs).1])
      (by linarith [(hτmem s hs).2])
    have hΓ := (hreg (τ s) (mem_of_mem_nhds hI))
    have hτd' : DifferentiableAt ℝ τ s := hτs.differentiable (by simp) s
    refine exists_isStripAt ?_ fun h => hΓ.2.1 ?_
    · filter_upwards [hτs.continuous.continuousAt.preimage_mem_nhds hI] with t ht
      exact (hreg (τ t) ht).1.comp t hτs.contMDiff.contMDiffAt
    · rw [show γ = Γ ∘ τ from rfl, mfderiv_comp s (hΓ.1.mdifferentiableAt (by simp))
        hτd'.mdifferentiableAt, mfderiv_eq_fderiv, hτd'.hasDerivAt.hasFDerivAt.fderiv] at h
      exact eq_zero_of_comp_toSpanSingleton (hτd s).ne' _ h
  -- the two ends
  have he0 : ∀ᶠ t : ℝ in 𝓝 (-Real.log 2),
      H.endChart.symm (ε * Complex.exp (1 * (t : ℂ) + H.angle q * Complex.I)) = γ t := by
    have hlt : ∀ᶠ t in 𝓝 (-Real.log 2), τ t < δ :=
      hτs.continuous.continuousAt.eventually (Iio_mem_nhds (by rw [hτa]; linarith))
    have hgt : ∀ᶠ t in 𝓝 (-Real.log 2), 0 < τ t :=
      hτs.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hτa]; linarith))
    filter_upwards [hτ0, hlt, hgt] with t ht hlt hgt
    show _ = Γ (τ t)
    rw [h0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hgt]), linePoint, ht, Complex.exp_add]
    push_cast
    ring_nf
  have he1 : ∀ᶠ t : ℝ in 𝓝 (Real.log 2),
      H.endChart.symm (ε * Complex.exp (-1 * (t : ℂ) + H.angle (Z.partner q) * Complex.I)) =
        γ t := by
    have hlt : ∀ᶠ t in 𝓝 (Real.log 2), 1 - δ' < τ t :=
      hτs.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hτb]; linarith))
    have hgt : ∀ᶠ t in 𝓝 (Real.log 2), τ t < 1 :=
      hτs.continuous.continuousAt.eventually (Iio_mem_nhds (by rw [hτb]; linarith))
    filter_upwards [hτ1, hlt, hgt] with t ht hlt hgt
    show _ = Γ (τ t)
    rw [h1 (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith), linePoint, ht,
      Complex.exp_add]
    push_cast
    ring_nf
  obtain ⟨S, hS, hS0, hS1⟩ := exists_strip (by linarith) hstrip
    (isStripAt_endChart one_ne_zero hε0 (by
      rw [Complex.exp_add, ← mul_assoc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul,
        norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hε0.le, Real.norm_of_nonneg (Real.exp_pos _).le, hel]
      linarith) he0)
    (isStripAt_endChart (neg_ne_zero.2 one_ne_zero) hε0 (by
      rw [Complex.exp_add, ← mul_assoc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        neg_one_mul, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hε0.le, Real.norm_of_nonneg (Real.exp_pos _).le, hel]
      linarith) he1)
  have hq : ∀ u ∈ Icc (0 : ℝ) (ε / 2), linePoint H q u = Γ u := fun u hu => by
    rw [h0 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2]), one_mul]
  have hq' : ∀ u ∈ Icc (0 : ℝ) (ε / 2), linePoint H (Z.partner q) u = Γ (1 - u) := fun u hu => by
    rw [h1 (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hu.1]
               linarith [hu.2]), one_mul, sub_sub_cancel]
  have key : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ ε / 2 → Γ t = H.endChart.symm z →
      t = ‖z‖ ∨ t = 1 - ‖z‖ := fun t ht z hz h => by
    have hz' : ‖z‖ ∈ Icc (0 : ℝ) (ε / 2) := ⟨norm_nonneg z, hz⟩
    have hmem : H.endChart.symm z ∈ range (A.2.arc (Z.matching q)) :=
      h ▸ him.subset (mem_image_of_mem Γ (Ico_subset_Icc_self ht))
    rcases eq_linePoint_of_mem A (by linarith) hmem with h' | h'
    · rw [← h, hq _ hz'] at h'
      exact .inl (hinj ht ⟨hz'.1, by linarith⟩ h')
    · rcases hz'.1.eq_or_lt with h0z | h0z
      · rw [← h, ← h0z, show linePoint H (Z.partner q) 0 = linePoint H q 0 by simp [linePoint],
          hq _ ⟨le_rfl, by linarith⟩] at h'
        exact .inl (h0z ▸ hinj ht ⟨le_rfl, one_pos⟩ h')
      · rw [← h, hq' _ hz'] at h'
        exact .inr (hinj ht ⟨by linarith, by linarith⟩ h')
  refine ⟨S, γ, fun s hs => ⟨hS s hs, ?_⟩, fun s hs t ht h => hτm.injective
    (hinj ⟨?_, ?_⟩ ⟨?_, ?_⟩ h), ?_, ?_, ?_, ?_⟩
  · exact (hreg _ ⟨by linarith [(hτmem s hs).1], by linarith [(hτmem s hs).2]⟩).2.2
  · linarith [(hτmem s hs).1]
  · linarith [(hτmem s hs).2]
  · linarith [(hτmem t ht).1]
  · linarith [(hτmem t ht).2]
  · rw [show γ = Γ ∘ τ from rfl, image_comp, hτI, ← him]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
      rintro ⟨z, hz, h⟩
      rw [mem_ball_zero_iff] at hz
      rcases key t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz.le h.symm with rfl | rfl
      exacts [by linarith [ht.1], by linarith [ht.2]]
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      have hdisc : ∀ (p : Fin (4 * k)) {u : ℝ}, u ∈ Ico (0 : ℝ) (ε / 2) →
          linePoint H p u ∈ endDisc H (ε / 2) := fun p u hu =>
        ⟨_, mem_ball_zero_iff.2 (by rw [norm_line, abs_of_nonneg hu.1]; exact hu.2), rfl⟩
      refine ⟨t, ⟨not_lt.1 fun h => hx ?_, not_lt.1 fun h => hx ?_⟩, rfl⟩
      · exact hq t ⟨ht.1, h.le⟩ ▸ hdisc q ⟨ht.1, h⟩
      · have hu : 1 - t ∈ Ico (0 : ℝ) (ε / 2) := ⟨by linarith [ht.2], by linarith⟩
        have := hq' _ (Ico_subset_Icc_self hu) ▸ hdisc (Z.partner q) hu
        rwa [sub_sub_cancel] at this
  · rintro s hs ⟨z, hz, h⟩
    rw [mem_closedBall_zero_iff] at hz
    have ht : τ s ∈ Ioo (ε / 2) (1 - ε / 2) := ⟨hτa ▸ hτm hs.1, hτb ▸ hτm hs.2⟩
    rcases key _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz h.symm with h | h
    exacts [by linarith [ht.1], by linarith [ht.2]]
  · filter_upwards [hS0] with w hw
    rw [hw, one_mul]
  · filter_upwards [hS1] with w hw
    rw [hw, neg_one_mul]

end FurtherProofs

end
