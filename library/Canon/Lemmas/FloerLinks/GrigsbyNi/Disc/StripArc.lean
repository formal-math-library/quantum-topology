/-
The arc of a regular level across a strip and a logarithm of the gradient along it.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StackFlow
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale.Trapped
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The arc of a level across a strip

A regular level of a function on a strip that meets each side once, horizontally on the right,
contains one arc from side to side.  Along it the gradient has a logarithm whose imaginary part is
near `π / 2` at both ends: the secants of the arc from either end point into the strip, so, as
in Hopf's theorem on turning tangents, the tangent does not turn.

## Main definitions and results

* `FloerLinks.GrigsbyNi.planeGrad`, `FloerLinks.GrigsbyNi.IsStripLevel`.
* `FloerLinks.GrigsbyNi.IsStripLevel.exists_arc`: the arc with the logarithm.
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- The gradient of a function of the plane. -/
def planeGrad (h : ℂ → ℝ) (w : ℂ) : ℂ :=
  (fderiv ℝ h w 1 : ℂ) + (fderiv ℝ h w Complex.I : ℂ) * Complex.I

/-- The differential is the inner product with the gradient. -/
theorem fderiv_eq_planeGrad (h : ℂ → ℝ) (w v : ℂ) :
    fderiv ℝ h w v = (conj (planeGrad h w) * v).re := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp]
  rw [map_add, map_smul, map_smul]
  simp [planeGrad, Complex.mul_re]
  ring

/-- A smooth function has a smooth gradient. -/
theorem contDiff_planeGrad {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (planeGrad h) := by
  have hd : ∀ v : ℂ, ContDiff ℝ ∞ fun w => (fderiv ℝ h w v : ℂ) := fun v =>
    Complex.ofRealCLM.contDiff.comp ((hh.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
  exact (hd 1).add ((hd Complex.I).mul contDiff_const)

/-- The gradient vanishes only with the differential. -/
theorem planeGrad_ne_zero {h : ℂ → ℝ} {w : ℂ} (hw : fderiv ℝ h w ≠ 0) : planeGrad h w ≠ 0 :=
  fun h0 => hw (ContinuousLinearMap.ext fun v => by simp [fderiv_eq_planeGrad, h0])

/-- The level `c` of `h` in the strip `0 ≤ re ≤ X`: regular, crossed once upwards by the left side,
horizontal near the right side and bounded. -/
structure IsStripLevel (h : ℂ → ℝ) (c X δ M a : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  pos : 0 < δ ∧ δ < X
  left : h ((a : ℂ) * Complex.I) = c
  left_unique : ∀ w : ℂ, w.re = 0 → h w = c → w = (a : ℂ) * Complex.I
  left_pos : 0 < fderiv ℝ h ((a : ℂ) * Complex.I) Complex.I
  right : ∀ w : ℂ, X - δ ≤ w.re → h w = w.im
  bound : ∀ w : ℂ, w.re ∈ Icc 0 X → h w = c → |w.im| ≤ M
  regular : ∀ w : ℂ, w.re ∈ Icc 0 X → h w = c → fderiv ℝ h w ≠ 0

/-- The zeros of the level in the strip. -/
def stripLevel (h : ℂ → ℝ) (c X : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 X ∧ h w = c}

namespace IsStripLevel

variable {h : ℂ → ℝ} {c X δ M a : ℝ} (hS : IsStripLevel h c X δ M a)

include hS in
/-- The level in the strip is compact. -/
theorem isCompact_stripLevel : IsCompact (stripLevel h c X) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := X)).reProdIm
    (isCompact_Icc (a := -M) (b := M))).of_isClosed_subset ?_ fun w hw =>
      ⟨hw.1, abs_le.1 (hS.bound w hw.1 hw.2)⟩
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_eq hS.contDiff.continuous continuous_const)

include hS in
/-- **The arc.**  The level contains a connected compact set `A` through both end points, open in
the level, on which the gradient has a continuous logarithm with imaginary part within `π / 2` of
`π / 2` at the end points. -/
theorem exists_arc : ∃ (A : Set ℂ) (θ : ℂ → ℂ), IsCompact A ∧ IsPreconnected A ∧
    A ⊆ stripLevel h c X ∧ (a : ℂ) * Complex.I ∈ A ∧ (X : ℂ) + (c : ℂ) * Complex.I ∈ A ∧
    (∃ V : Set ℂ, IsOpen V ∧ V ∩ stripLevel h c X = A) ∧ ContinuousOn θ A ∧
    (∀ w ∈ A, Complex.exp (θ w) = planeGrad h w) ∧
    ∀ w ∈ A, w.re = 0 ∨ w.re = X → |(θ w).im - Real.pi / 2| < Real.pi / 2 := by
  classical
  have hg := contDiff_planeGrad hS.contDiff
  have hX : 0 < X := hS.pos.1.trans hS.pos.2
  have hZc := hS.isCompact_stripLevel
  set R : ℝ := X + |M| + |c| + |a| + 1
  have hR : 0 < R := by positivity
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, by linarith⟩
  set W : ℂ → ℂ := fun w => χ w • (Complex.I * planeGrad h w)
  have hWs : ContDiff ℝ ∞ W := χ.contDiff.smul (contDiff_const.mul hg)
  have hWc : HasCompactSupport W := χ.hasCompactSupport.smul_right
  have hWbox : ∀ w ∈ stripLevel h c X, W w = Complex.I * planeGrad h w := fun w hw => by
    have h1 : ‖w‖ ≤ R := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      have h2 := hS.bound w hw.1 hw.2
      simp only [R]
      rw [abs_of_nonneg hw.1.1]
      linarith [hw.1.2, abs_nonneg c, abs_nonneg a, le_abs_self M]
    simp [W, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1)]
  obtain ⟨L₀, hL₀⟩ := hWs.lipschitzWith_of_hasCompactSupport hWc (by simp)
  obtain ⟨C₀, hC₀⟩ := hWc.exists_bound_of_continuous hWs.continuous
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hWs hL₀
    (C := (|C₀|).toNNReal) fun w => by
      rw [Real.coe_toNNReal _ (abs_nonneg _)]
      exact (hC₀ w).trans (le_abs_self _)
  set w₀ : ℂ := (X : ℂ) + (c : ℂ) * Complex.I
  set e : ℝ → ℂ := fun s => Θ s w₀
  have he : ∀ s, HasDerivAt e (W (e s)) s := fun s => hΘ s w₀
  have hec : Continuous e := continuous_iff_continuousAt.2 fun s => (he s).continuousAt
  -- the level is invariant
  have hkill : ∀ w, fderiv ℝ h w (W w) = 0 := fun w => by
    simp only [W, map_smul, fderiv_eq_planeGrad, smul_eq_mul]
    simp [Complex.mul_re, Complex.mul_im]
    ring_nf
    simp
  have hlev : ∀ s, h (e s) = c := by
    have hd : ∀ s, HasDerivAt (fun s => h (e s)) 0 s := fun s => by
      have := (hS.contDiff.differentiable (by simp) (e s)).hasFDerivAt.comp_hasDerivAt s (he s)
      rwa [hkill] at this
    intro s
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0]
    show h (Θ 0 w₀) = c
    rw [hΘ0, hS.right w₀ (by simp [w₀]; linarith [hS.pos.1])]
    simp [w₀]
  have hre : ∀ s, HasDerivAt (fun s => (e s).re) (W (e s)).re s := fun s =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (he s)
  have hright : ∀ w, w.re = X → h w = c → W w = -1 := fun w hw hwc => by
    have hmem : w ∈ stripLevel h c X := ⟨⟨hw ▸ hX.le, hw.le⟩, hwc⟩
    have hev : h =ᶠ[𝓝 w] fun y => y.im :=
      ((isOpen_lt continuous_const Complex.continuous_re).eventually_mem
        (show X - δ < w.re by rw [hw]; linarith [hS.pos.1])).mono fun y hy => hS.right y (le_of_lt hy)
    rw [hWbox w hmem, planeGrad, hev.fderiv_eq, show (fun y : ℂ => y.im) = Complex.imCLM from rfl,
      ContinuousLinearMap.fderiv]
    simp
  have hXcross : ∀ s, -(e s).re = -X → 0 < -(W (e s)).re := fun s hs => by
    rw [hright _ (neg_injective hs) (hlev s)]
    simp
  have hneg : ∀ s, HasDerivAt (fun s => -(e s).re) (-(W (e s)).re) s := fun s => (hre s).neg
  have he0 : e 0 = w₀ := hΘ0 w₀
  have hafter : ∀ s, 0 < s → (e s).re < X := fun s hs => by
    have := lt_of_upcrossing hneg hXcross (s₀ := 0) (by simp [he0, w₀]) hs
    linarith
  have hbefore : ∀ s, s < 0 → X < (e s).re := fun s hs => by
    by_contra hle
    have := lt_of_upcrossing hneg hXcross (s₀ := s) (by linarith [not_lt.1 hle]) hs
    simp [he0, w₀] at this
  have hleft : ∀ s, (e s).re = 0 → (W (e s)).re < 0 := fun s hs => by
    have hw := hS.left_unique (e s) hs (hlev s)
    rw [hw, hWbox _ ⟨by simp [hX.le], hS.left⟩]
    simp only [planeGrad]
    simpa using hS.left_pos
  -- near a point of the level the level is an orbit
  have hflow : ∀ q ∈ stripLevel h c X, ∀ ε > 0,
      ∀ᶠ w in 𝓝 q, w ∈ stripLevel h c X → ∃ u, |u| < ε ∧ w = Θ u q := by
    intro q hq ε hε
    have hgq := planeGrad_ne_zero (hS.regular q hq.1 hq.2)
    have hWq : W q = Complex.I * planeGrad h q := hWbox q hq
    set ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (W q)))
    have hℓ : ∀ v, ℓ v = (conj (W q) * v).re := fun v => rfl
    set Φ : ℂ → ℝ × ℝ := fun w => (h w, ℓ w)
    have hΦd : HasStrictFDerivAt Φ ((fderiv ℝ h q).prod ℓ) q :=
      (hS.contDiff.contDiffAt.hasStrictFDerivAt (by simp)).prodMk ℓ.hasStrictFDerivAt
    have hker : Injective ((fderiv ℝ h q).prod ℓ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      change fderiv ℝ h q v = 0 at h1
      change ℓ v = 0 at h2
      rw [fderiv_eq_planeGrad] at h1
      rw [hℓ, hWq] at h2
      have h3 : conj (planeGrad h q) * v = 0 := by
        refine Complex.ext h1 ?_
        rw [map_mul, Complex.conj_I, mul_assoc] at h2
        simpa using h2
      exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero _).2 hgq)
    have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
      simp [Complex.finrank_real_complex]
    let eqv : ℂ ≃L[ℝ] ℝ × ℝ :=
      (LinearEquiv.ofInjectiveOfFinrankEq ((fderiv ℝ h q).prod ℓ).toLinearMap hker hdim
        ).toContinuousLinearEquiv
    have hΦe : HasStrictFDerivAt Φ (eqv : ℂ →L[ℝ] ℝ × ℝ) q := hΦd.congr_fderiv (by ext <;> rfl)
    set P := hΦe.toOpenPartialHomeomorph Φ
    have hqP : q ∈ P.source := hΦe.mem_toOpenPartialHomeomorph_source
    have hPq : (P : ℂ → ℝ × ℝ) = Φ := rfl
    -- a short orbit covers an interval of the second coordinate
    set g : ℝ → ℝ := fun u => ℓ (Θ u q)
    have hgd : HasDerivAt g (ℓ (W q)) 0 := by
      have := ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hΘ 0 q)
      rwa [hΘ0] at this
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun u =>
      (ℓ.hasFDerivAt.comp_hasDerivAt u (hΘ u q)).continuousAt
    have hpos : 0 < ℓ (W q) := by
      have hW0 : W q ≠ 0 := by rw [hWq]; exact mul_ne_zero Complex.I_ne_zero hgq
      rw [hℓ, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hW0
    have horb : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < ε ∧ Θ u q ∈ P.source :=
      (((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (eventually_lt_nhds hε))).and
        ((continuous_iff_continuousAt.2 fun u => (hΘ u q).continuousAt).tendsto' 0 q (hΘ0 q)
          |>.eventually (P.open_source.eventually_mem hqP))
    obtain ⟨η, hη, hηo⟩ := Metric.eventually_nhds_iff.1 horb
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hgd).eventually (eventually_gt_nhds hpos)
    obtain ⟨u₁, ⟨hu₁, hu₁η⟩, hu₁0⟩ := (((hslope.filter_mono (nhdsWithin_mono 0 (s := Ioi 0)
      fun t (ht : (0 : ℝ) < t) => ne_of_gt ht)).and ((eventually_lt_nhds hη).filter_mono
        nhdsWithin_le_nhds)).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨u₂, ⟨hu₂, hu₂η⟩, hu₂0⟩ := (((hslope.filter_mono (nhdsWithin_mono 0 (s := Iio 0)
      fun t (ht : t < (0 : ℝ)) => ne_of_lt ht)).and ((eventually_gt_nhds (neg_neg_of_pos hη)
        ).filter_mono nhdsWithin_le_nhds)).and (eventually_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    rw [slope_def_field, sub_zero] at hu₁ hu₂
    rw [lt_div_iff₀ (show (0 : ℝ) < u₁ from hu₁0)] at hu₁
    rw [lt_div_iff_of_neg (show u₂ < 0 from hu₂0)] at hu₂
    have hg0 : g 0 = ℓ q := by simp [g, hΘ0]
    have hIoo : ℓ q ∈ Ioo (g u₂) (g u₁) := ⟨by linarith, by linarith⟩
    filter_upwards [P.open_source.eventually_mem hqP,
      ℓ.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hIoo)] with w hwP hwI hwZ
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ((hu₂0 : u₂ < 0).le.trans (hu₁0 : 0 < u₁).le)
      hgc.continuousOn (Ioo_subset_Icc_self hwI)
    have huη : dist u 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨hu₂η.trans_le hu.1, hu.2.trans_lt hu₁η⟩
    obtain ⟨hu1, hu2⟩ := hηo huη
    refine ⟨u, hu1, P.injOn hwP hu2 ?_⟩
    simp only [hPq, Φ, Prod.mk.injEq]
    refine ⟨?_, hue.symm⟩
    have hd : ∀ r, HasDerivAt (fun r => h (Θ r q)) 0 r := fun r => by
      have := (hS.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (hΘ r q)
      rwa [hkill] at this
    rw [hwZ.2, is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv)
      u 0, hΘ0, hq.2]
  -- two equal times make the orbit periodic
  have hperiod : ∀ s t, e s = e t → s < t → ∀ n : ℕ, ∀ r, e (r + n * (t - s)) = e r := by
    intro s t hst hlt n r
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show r + (n + 1 : ℕ) * (t - s) = (r + n * (t - s) - s) + t by push_cast; ring]
      show Θ _ w₀ = e r
      rw [hadd, show Θ t w₀ = Θ s w₀ from hst.symm, ← hadd, sub_add_cancel]
      exact ih
  -- so the orbit leaves the strip
  obtain ⟨T, hT, hT0⟩ : ∃ T, 0 < T ∧ (e T).re < 0 := by
    by_contra! hall
    have hin : ∀ s, 0 ≤ s → e s ∈ stripLevel h c X := fun s hs => by
      refine ⟨⟨?_, ?_⟩, hlev s⟩
      · rcases hs.lt_or_eq with h1 | h1
        · exact hall s h1
        · simp [← h1, he0, w₀, hX.le]
      · rcases hs.lt_or_eq with h1 | h1
        · exact (hafter s h1).le
        · simp [← h1, he0, w₀]
    obtain ⟨q, hq, φ, hφ, hlim⟩ := hZc.tendsto_subseq (x := fun n : ℕ => e n)
      fun n => hin n (Nat.cast_nonneg n)
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hlim.eventually (hflow q hq (1 / 4) (by norm_num)))
    obtain ⟨u, hu, hue⟩ := hk k le_rfl (hin _ (Nat.cast_nonneg _))
    obtain ⟨v, hv, hve⟩ := hk (k + 1) (Nat.le_succ k) (hin _ (Nat.cast_nonneg _))
    simp only [Function.comp_apply] at hue hve
    set A₁ : ℝ := ((φ k : ℕ) : ℝ) - u
    set A₂ : ℝ := ((φ (k + 1) : ℕ) : ℝ) - v
    have hA : e A₁ = e A₂ := by
      have e1 : e A₁ = q := by
        show Θ _ w₀ = q
        rw [show A₁ = -u + (φ k : ℕ) by simp [A₁]; ring, hadd,
          show Θ ((φ k : ℕ) : ℝ) w₀ = Θ u q from hue, ← hadd, neg_add_cancel, hΘ0]
      have e2 : e A₂ = q := by
        show Θ _ w₀ = q
        rw [show A₂ = -v + (φ (k + 1) : ℕ) by simp [A₂]; ring, hadd,
          show Θ ((φ (k + 1) : ℕ) : ℝ) w₀ = Θ v q from hve, ← hadd, neg_add_cancel, hΘ0]
      rw [e1, e2]
    have h12 : A₁ < A₂ := by
      have h1 : (φ k : ℝ) + 1 ≤ φ (k + 1) := by exact_mod_cast hφ (Nat.lt_succ_self k)
      rw [abs_lt] at hu hv
      simp only [A₁, A₂]
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (A₂ - A₁))
    have h1n : 1 < n * (A₂ - A₁) := by
      rw [div_lt_iff₀ (sub_pos.2 h12)] at hn
      linarith
    have h2 := hperiod A₁ A₂ hA h12 n (-1)
    have h3 := hbefore (-1) (by norm_num)
    rw [← h2] at h3
    linarith [hafter (-1 + n * (A₂ - A₁)) (by linarith)]
  obtain ⟨L, hL, hLe⟩ := intermediate_value_Icc' hT.le
    (Complex.continuous_re.comp hec).continuousOn
    (show (0 : ℝ) ∈ Icc (e T).re (e 0).re from ⟨hT0.le, by simp [he0, w₀, hX.le]⟩)
  have hL0 : 0 < L := by
    refine hL.1.lt_of_ne fun h0 => ?_
    rw [← h0, Function.comp_apply, he0] at hLe
    simp [w₀] at hLe
    linarith
  have hLneg : ∀ s, -(e s).re = 0 → 0 < -(W (e s)).re := fun s hs =>
    neg_pos.2 (hleft s (neg_eq_zero.1 hs))
  have hLlt : ∀ s, s < L → 0 < (e s).re := fun s hs => by
    by_contra hle
    have := lt_of_upcrossing hneg hLneg (s₀ := s) (by linarith [not_lt.1 hle]) hs
    simp only [Function.comp_apply] at hLe
    linarith
  have hLgt : ∀ s, L < s → (e s).re < 0 := fun s hs => by
    have := lt_of_upcrossing hneg hLneg (s₀ := L) (by simp only [Function.comp_apply] at hLe; linarith) hs
    linarith
  have harc : ∀ s ∈ Icc 0 L, e s ∈ stripLevel h c X := fun s hs => by
    refine ⟨⟨?_, ?_⟩, hlev s⟩
    · rcases hs.2.lt_or_eq with h1 | h1
      · exact (hLlt s h1).le
      · simp only [Function.comp_apply] at hLe
        rw [h1, hLe]
    · rcases hs.1.lt_or_eq with h1 | h1
      · exact (hafter s h1).le
      · simp [← h1, he0, w₀]
  have hinj : InjOn e (Icc 0 L) := by
    have key : ∀ s t, e s = e t → ¬ s < t := fun s t hst hlt => by
      obtain ⟨n, hn⟩ := exists_nat_gt ((L + 1) / (t - s))
      rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
      have h2 := hperiod s t hst hlt n (-1)
      have h3 := hbefore (-1) (by norm_num)
      have h4 := hLgt (-1 + n * (t - s) + 1) (by linarith)
      have h5 := hperiod s t hst hlt n 0
      rw [zero_add] at h5
      rw [show -1 + n * (t - s) + 1 = n * (t - s) by ring, h5, he0] at h4
      simp [w₀] at h4
      linarith
    intro s _ t _ hst
    exact le_antisymm (not_lt.1 (key t s hst.symm)) (not_lt.1 (key s t hst))
  -- the logarithm of the tangent
  have hd' : ∀ s ∈ Icc 0 L, HasDerivAt e (Complex.I * planeGrad h (e s)) s := fun s hs =>
    hWbox _ (harc s hs) ▸ he s
  set d : ℝ → ℂ := fun s => Complex.I * planeGrad h (e s)
  have hdc : Continuous d := continuous_const.mul (hg.continuous.comp hec)
  let cl : ℝ → ℝ := fun x => min (max x 0) L
  have hcl : ∀ x, cl x ∈ Icc 0 L := fun x =>
    ⟨le_min (le_max_right _ _) hL0.le, min_le_right _ _⟩
  have hclid : ∀ x ∈ Icc 0 L, cl x = x := fun x hx => by simp [cl, hx.1, hx.2]
  let S : ℝ × ℝ → ℂ := fun p =>
    ∫ r in (0 : ℝ)..1, d (cl p.1 + r * (max (cl p.2) (cl p.1) - cl p.1))
  have hSc : Continuous S := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    simp only [cl]
    fun_prop
  have hSval : ∀ s t, s ∈ Icc 0 L → t ∈ Icc 0 L → s ≤ t →
      (t - s) • S (s, t) = e t - e s := by
    intro s t hs ht hst
    simp only [S, hclid s hs, hclid t ht, max_eq_left hst]
    have h1 := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1) d (t - s) s
    have h2 : ∫ x in s..t, d x = e t - e s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => hd' x (uIcc_subset_Icc hs ht hx)) (hdc.intervalIntegrable _ _)
    rw [show (t - s) * 0 + s = s by ring, show (t - s) * 1 + s = t by ring, h2] at h1
    rw [← h1]
    exact congrArg _ (intervalIntegral.integral_congr fun r _ => congrArg d (by ring))
  have hSdiag : ∀ s ∈ Icc 0 L, S (s, s) = d s := fun s hs => by simp [S, hclid s hs]
  have hS0 : ∀ p, S p ≠ 0 := by
    intro p h0
    have hp : S p = S (cl p.1, max (cl p.2) (cl p.1)) := by
      simp only [S, hclid _ (hcl p.1)]
      rw [hclid _ ⟨(hcl p.1).1.trans (le_max_right _ _), max_le (hcl p.2).2 (hcl p.1).2⟩,
        max_eq_left (le_max_right (cl p.2) (cl p.1))]
    rw [hp] at h0
    set s := cl p.1
    set t := max (cl p.2) (cl p.1)
    have hs : s ∈ Icc 0 L := hcl p.1
    have ht : t ∈ Icc 0 L := ⟨hs.1.trans (le_max_right _ _), max_le (hcl p.2).2 hs.2⟩
    rcases (le_max_right (cl p.2) (cl p.1) : s ≤ t).lt_or_eq with hlt | heq
    · have h1 := hSval s t hs ht hlt.le
      rw [h0, smul_zero, eq_comm, sub_eq_zero] at h1
      exact hlt.ne' (hinj ht hs h1)
    · rw [show t = s from heq.symm, hSdiag s hs] at h0
      exact mul_ne_zero Complex.I_ne_zero
        (planeGrad_ne_zero (hS.regular _ (harc s hs).1 (harc s hs).2)) h0
  have hd0 : d 0 = -1 := by
    have h1 := hWbox _ (harc 0 (left_mem_Icc.2 hL0.le))
    rw [show d 0 = W (e 0) from h1.symm, hright _ (by simp [he0, w₀]) (hlev 0)]
  obtain ⟨Λ, hΛc, hΛ0, hΛe⟩ := BordismPresentation.PlaneSmale.exists_plane_log hSc hS0 (0, 0)
    (a := (Real.pi : ℂ) * Complex.I) (by
      rw [hSdiag 0 (left_mem_Icc.2 hL0.le), hd0, Complex.exp_pi_mul_I])
  -- along the two edges the secants point to the left
  have hneg' : ∀ s t, s ∈ Icc 0 L → t ∈ Icc 0 L → s ≤ t → (s = 0 ∨ t = L) → (S (s, t)).re < 0 := by
    intro s t hs ht hst hend
    rcases hst.lt_or_eq with hlt | heq
    · have h1 := congrArg Complex.re (hSval s t hs ht hst)
      simp only [Complex.smul_re, smul_eq_mul, Complex.sub_re] at h1
      have hneg1 : (e t).re - (e s).re < 0 := by
        rcases hend with rfl | rfl
        · simp only [he0, w₀]
          simpa using hafter t hlt
        · simp only [Function.comp_apply] at hLe
          linarith [hLlt s hlt]
      by_contra hle
      nlinarith [mul_nonneg (sub_nonneg.2 hst) (not_lt.1 hle)]
    · subst heq
      rw [hSdiag s hs]
      rcases hend with rfl | rfl
      · rw [hd0]; norm_num
      · rw [show d s = W (e s) from (hWbox _ (harc s hs)).symm]
        exact hleft s hLe
  have hstrip : ∀ p, (S p).re < 0 → (Λ p).im ≠ Real.pi / 2 ∧ (Λ p).im ≠ 3 * Real.pi / 2 := by
    intro p hp
    have h1 := congrArg Complex.re (hΛe p)
    rw [Complex.exp_re] at h1
    constructor <;> intro h2 <;> rw [h2] at h1
    · simp at h1
      linarith
    · rw [show (3 * Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add] at h1
      simp at h1
      linarith
  have hpi := Real.pi_pos
  have hstay : ∀ γ : ℝ → ℝ × ℝ, Continuous γ → (∀ x ∈ Icc 0 L, (S (γ x)).re < 0) →
      (Λ (γ 0)).im ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) →
      (Λ (γ L)).im ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
    intro γ hγ hneg2 h0
    have hc : ContinuousOn (fun x => (Λ (γ x)).im) (Icc 0 L) :=
      (Complex.continuous_im.comp (hΛc.comp hγ)).continuousOn
    exact ⟨(BordismPresentation.PlaneSmale.side_of_avoid hL0.le hc
        fun x hx => (hstrip _ (hneg2 x hx)).1).2 h0.1,
      (BordismPresentation.PlaneSmale.side_of_avoid hL0.le hc
        fun x hx => (hstrip _ (hneg2 x hx)).2).1 h0.2⟩
  have h00 : (Λ (0, 0)).im ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
    rw [hΛ0]
    constructor <;> simp <;> linarith
  have h0L : (Λ (0, L)).im ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
    hstay (fun x => (0, x)) (by fun_prop)
      (fun x hx => hneg' 0 x (left_mem_Icc.2 hL0.le) hx hx.1 (Or.inl rfl)) h00
  have hLL : (Λ (L, L)).im ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
    hstay (fun x => (x, L)) (by fun_prop)
      (fun x hx => hneg' x L hx (right_mem_Icc.2 hL0.le) hx.2 (Or.inr rfl)) h0L
  -- transport to the arc
  set τ : ℂ → ℝ := invFunOn e (Icc 0 L)
  have hτ : ∀ w ∈ e '' Icc 0 L, τ w ∈ Icc 0 L ∧ e (τ w) = w := fun w hw =>
    ⟨invFunOn_mem hw, invFunOn_eq hw⟩
  have hτc : ContinuousOn τ (e '' Icc 0 L) :=
    Jordan.continuousOn_invFunOn isCompact_Icc hec.continuousOn hinj
  refine ⟨e '' Icc 0 L, fun w => Λ (τ w, τ w) - (Real.pi / 2 : ℝ) * Complex.I,
    isCompact_Icc.image hec, isPreconnected_Icc.image _ hec.continuousOn,
    fun w ⟨s, hs, hsw⟩ => hsw ▸ harc s hs, ⟨L, right_mem_Icc.2 hL0.le,
      hS.left_unique _ hLe (hlev L)⟩, ⟨0, left_mem_Icc.2 hL0.le, he0⟩, ?_,
    ((hΛc.comp_continuousOn (hτc.prodMk hτc)).sub continuousOn_const), fun w hw => ?_,
    fun w hw hend => ?_⟩
  · have hcov : ∀ s ∈ Icc 0 L, ∀ᶠ w in 𝓝 (e s), w ∈ stripLevel h c X → w ∈ e '' Icc 0 L := by
      intro s hs
      filter_upwards [hflow (e s) (harc s hs) 1 one_pos] with w hw hwZ
      obtain ⟨u, -, hu⟩ := hw hwZ
      have hwe : w = e (u + s) := by
        rw [hu]
        exact (hadd u s w₀).symm
      refine ⟨u + s, ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩, hwe.symm⟩
      · linarith [hbefore _ h1, hwe ▸ hwZ.1.2]
      · linarith [hLgt _ h1, hwe ▸ hwZ.1.1]
    choose! V hVsub hVm using fun s hs => _root_.eventually_nhds_iff.1 (hcov s hs)
    refine ⟨⋃ s ∈ Icc 0 L, V s, isOpen_biUnion fun s hs => (hVm s hs).1,
      Subset.antisymm ?_ ?_⟩
    · rintro w ⟨hw, hwZ⟩
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
      exact hVsub s hs w hws hwZ
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨mem_iUnion₂.2 ⟨s, hs, (hVm s hs).2⟩, harc s hs⟩
  · obtain ⟨h1, h2⟩ := hτ w hw
    simp only [Complex.exp_sub, hΛe, hSdiag _ h1, d, h2]
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
    field_simp
  · obtain ⟨h1, h2⟩ := hτ w hw
    have hτe : τ w = 0 ∨ τ w = L := by
      rcases hend with h3 | h3
      · refine Or.inr (not_not.1 fun hne => ?_)
        have := hLlt (τ w) (lt_of_le_of_ne h1.2 hne)
        rw [h2] at this
        linarith
      · refine Or.inl (not_not.1 fun hne => ?_)
        have := hafter (τ w) (lt_of_le_of_ne h1.1 (Ne.symm hne))
        rw [h2] at this
        linarith
    have hmem : (Λ (τ w, τ w)).im ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
      rcases hτe with h3 | h3 <;> rw [h3]
      exacts [h00, hLL]
    rw [abs_lt]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero]
    constructor <;> linarith [hmem.1, hmem.2]

end IsStripLevel

end GrigsbyNi

end FloerLinks
