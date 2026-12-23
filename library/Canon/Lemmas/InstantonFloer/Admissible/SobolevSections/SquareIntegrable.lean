/-
Sections in the weighted Sobolev spaces over the cylinder are square integrable with their
derivatives.
-/
import Canon.Lemmas.Analysis.ShortArc
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Decay
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SquareLimits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Square integrability in the weighted Sobolev spaces

A section in `exp (-ε t) L²_k` over the cylinder on a closed 3-manifold is square integrable after
multiplication by `exp (ε t)`.  For `k ≥ 1` it is then a Lipschitz function of the time with values
in `L²`.

## Main results

* `InstantonFloer.Admissible.lintegral_lt_top_of_mem_sobolevSpace`: square integrability.
* `InstantonFloer.Admissible.exists_lintegral_sub_le_of_mem_sobolevSpace`: the Lipschitz
  condition.
* `InstantonFloer.Admissible.mk_notMem_sobolevSpace`: sections that are constant for infinitely
  many times, where the weight does not decay, are in none of the spaces.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The norm of order zero is the norm of the values. -/
theorem enorm_iteratedFDeriv_zero {f : ℝ × Coord 3 → F} (p : ℝ × Coord 3) :
    ‖iteratedFDeriv ℝ 0 f p‖ₑ = ‖f p‖ₑ := by
  rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]

/-- A smooth function differs at two times by the square root of the square integral of its
derivative at most. -/
theorem enorm_sub_sq_le {U : Set (Coord 3)} (hU : IsOpen U) {f : ℝ × Coord 3 → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {y : Coord 3} (hy : y ∈ U) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ‖f (t + h, y) - f (t, y)‖ₑ ^ 2 ≤
      ENNReal.ofReal h * ∫⁻ s, ‖iteratedFDeriv ℝ 1 f (s, y)‖ₑ ^ 2 := by
  have hs (s : ℝ) : ContDiffAt ℝ ∞ f (s, y) :=
    hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hy⟩)
  have hg : ContDiff ℝ ∞ fun s => f (s, y) :=
    contDiff_iff_contDiffAt.2 fun s => (hs s).comp s (contDiffAt_id.prodMk contDiffAt_const)
  have h1 (s : ℝ) : ‖deriv (fun s => f (s, y)) s‖ₑ ≤ ‖iteratedFDeriv ℝ 1 f (s, y)‖ₑ := by
    have h2 : HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (s, y) (1, 0)) s :=
      ((hs s).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    rw [h2.deriv, ← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)
    rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one]
  have h2 := (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
    (hg.contDiffOn.of_le (by exact_mod_cast le_top)) (le_add_of_nonneg_right hh : t ≤ t + h)).trans
      (lintegral_mono h1)
  have h3 : Continuous fun s => iteratedFDeriv ℝ 1 f (s, y) :=
    continuous_iff_continuousAt.2 fun s =>
      ((hs s).continuousAt_iteratedFDeriv (k := 1) (by exact_mod_cast le_top)).comp
        (f := fun s => (s, y)) (continuousAt_id.prodMk continuousAt_const)
  refine (pow_le_pow_left' h2 2).trans ((Analysis.ShortArc.sq_lintegral_le _
    h3.enorm.aemeasurable).trans ?_)
  rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- A smooth function moved by a short time `h` stays close to itself in `L²`. -/
theorem lintegral_sub_sq_le {U C : Set (Coord 3)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {f : ℝ × Coord 3 → F} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {h : ℝ} (hh : 0 ≤ h) :
    ∫⁻ p in Ioc (-h) 0 ×ˢ C, ‖f (p + (h, 0)) - f p‖ₑ ^ 2 ≤
      ENNReal.ofReal h ^ 2 * ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ 1 f p‖ₑ ^ 2 := by
  have hm : AEMeasurable (fun p => ‖iteratedFDeriv ℝ 1 f p‖ₑ ^ 2)
      (volume.restrict ((univ : Set ℝ) ×ˢ C)) :=
    ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hf (isOpen_univ.prod hU) (k := 1)
        (by exact_mod_cast le_top)).mono (prod_mono_right hCU)))).aemeasurable
          (MeasurableSet.univ.prod hC.measurableSet)
  have hm' : AEMeasurable (fun p : ℝ × Coord 3 => ‖f (p + (h, 0)) - f p‖ₑ ^ 2)
      (volume.restrict (Ioc (-h) 0 ×ˢ C)) := by
    refine ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
      ((hf.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun p hp =>
        ⟨mem_univ _, ?_⟩).sub (hf.continuousOn.mono (prod_mono (subset_univ _) hCU))))).aemeasurable
          (measurableSet_Ioc.prod hC.measurableSet)
    simpa using hCU hp.2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm hm' ⊢
  rw [← Measure.prod_restrict, lintegral_prod_symm _ hm, lintegral_prod_symm _ hm',
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine setLIntegral_mono' hC.measurableSet fun y hy => ?_
  refine (lintegral_mono fun t => ?_).trans_eq ((lintegral_const (ENNReal.ofReal h *
    ∫⁻ s, ‖iteratedFDeriv ℝ 1 f (s, y)‖ₑ ^ 2)).trans ?_)
  · have e : ((t, y) + (h, 0) : ℝ × Coord 3) = (t + h, y) := by simp
    rw [e]
    exact enorm_sub_sq_le hU hf (hCU hy) t hh
  · rw [Measure.restrict_apply_univ, Real.volume_Ioc, Measure.restrict_univ]
    ring_nf

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- Smooth sections with compact support have finite norms. -/
theorem lintegral_iteratedFDeriv_lt_top {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) (ε : ℝ)
    {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C) (hCA : C ⊆ A.domain i) (j : ℕ) :
    ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ j
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q) p‖ₑ ^ 2 < ⊤ := by
  obtain ⟨-, hs, R, hR⟩ := hφ
  have hK : IsCompact (Icc (-R) R ×ˢ C) := isCompact_Icc.prod hC
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q)
      (univ ×ˢ A.domain i) :=
    ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop) (hs i)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv hf (isOpen_univ.prod (A.isOpen_domain i)) (k := j)
      (by exact_mod_cast le_top)).mono (prod_mono (subset_univ _) hCA))
  have h : ∀ p ∈ (univ : Set ℝ) ×ˢ C, ‖iteratedFDeriv ℝ j
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q) p‖ₑ ^ 2 ≤
        (Icc (-R) R ×ˢ C).indicator (fun _ => ENNReal.ofReal B ^ 2) p := by
    intro p hp
    by_cases h : |p.1| ≤ R
    · have hp' : p ∈ Icc (-R) R ×ˢ C := ⟨abs_le.1 h, hp.2⟩
      rw [indicator_of_mem hp', ← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hB p hp')) 2
    · have h0 : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt φ i q) =ᶠ[𝓝 p]
          fun _ => 0 := by
        filter_upwards [(continuous_fst.abs.tendsto p).eventually_const_lt (not_le.1 h)] with q hq
        have h1 : valueAt φ i q = 0 := by
          rw [valueAt, hR q.1 hq]
          rfl
        rw [h1, smul_zero]
      rw [(h0.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero]
      simp
  refine (setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet) h).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator_const hK.measurableSet]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hK.measure_lt_top

/-- The square integral of the derivatives of one order is at most the norm. -/
theorem lintegral_iteratedFDeriv_le_normSq (ε : ℝ) {j k : ℕ} (hj : j ≤ k) (i : A.Index)
    (C : Set (Coord 3)) (u : ℝ → FramePair A) :
    ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ j
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2 ≤ normSq ε k i C u :=
  Finset.single_le_sum (f := fun j => ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ j
    (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

/-- **Sections in `exp (-ε t) L²_k`** are square integrable after multiplication by `exp (ε t)`. -/
theorem lintegral_lt_top_of_mem_sobolevSpace {u : ℝ → FramePair A} {ε : ℝ} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k) {i : A.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (hCA : C ⊆ A.domain i) :
    ∫⁻ p in univ ×ˢ C, ‖Real.exp (ε * p.1) • valueAt u i p‖ₑ ^ 2 < ⊤ := by
  obtain ⟨v, φ, hv, hφ, h⟩ := hu
  refine lintegral_sq_lt_top_of_tendsto hC
    (g := fun n p => Real.exp (ε * p.1) • valueAt (φ n) i p) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact (ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop)
      ((hφ n).2.1 i)).continuousOn.mono (prod_mono_right hCA)
  · obtain ⟨R, hR⟩ := (hφ n).2.2
    refine ⟨R, fun p hp => ?_⟩
    rw [valueAt, hR p.1 hp]
    exact smul_zero _
  · filter_upwards [h.1 i, (Submodule.Quotient.eq _).1 hv i] with p h h'
    rw [show valueAt u i p = valueAt v i p from (sub_eq_zero.1 h').symm]
    exact h.const_smul _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_normSq hC hCA)
      (fun _ => zero_le) fun n => le_trans (lintegral_mono fun p => ?_)
        (lintegral_iteratedFDeriv_le_normSq ε k.zero_le i C _)
    rw [enorm_iteratedFDeriv_zero]
    exact (congrArg (fun x => ‖x‖ₑ ^ 2) (smul_sub (Real.exp (ε * p.1)) (valueAt (φ n.1) i p)
      (valueAt (φ n.2) i p)).symm).le

/-- **Sections in `exp (-ε t) L²_k`, `k ≥ 1`,** are Lipschitz functions of the time in `L²`. -/
theorem exists_lintegral_sub_le_of_mem_sobolevSpace {u : ℝ → FramePair A} {ε : ℝ} {k : ℕ}
    (hu : (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε (k + 1)) {i : A.Index}
    {C : Set (Coord 3)} (hC : IsCompact C) (hCA : C ⊆ A.domain i) :
    ∃ K : ENNReal, K ≠ ⊤ ∧ ∀ h : ℝ, 0 ≤ h → ∫⁻ p in Ioc (-h) 0 ×ˢ C,
      ‖Real.exp (ε * (p.1 + h)) • valueAt u i (p + (h, 0)) -
        Real.exp (ε * p.1) • valueAt u i p‖ₑ ^ 2 ≤ ENNReal.ofReal h ^ 2 * K := by
  obtain ⟨v, φ, hv, hφ, h⟩ := hu
  let f (u : ℝ → FramePair A) (q : ℝ × Coord 3) := Real.exp (ε * q.1) • valueAt u i q
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (f (φ n)) (univ ×ˢ A.domain i) :=
    ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop) ((hφ n).2.1 i)
  have hlim : ∀ᵐ p, Tendsto (fun n => f (φ n) p) atTop (𝓝 (f u p)) := by
    filter_upwards [h.1 i, (Submodule.Quotient.eq _).1 hv i] with p h h'
    rw [show f u p = f v p from congrArg (Real.exp (ε * p.1) • ·) (sub_eq_zero.1 h').symm]
    exact h.const_smul _
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 ((h.tendsto_normSq hC hCA).eventually_lt_const
    zero_lt_one)
  set N := max N₁ N₂
  refine ⟨4 * (1 + ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ 1 (f (φ N)) p‖ₑ ^ 2), ENNReal.mul_ne_top
    (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      (lintegral_iteratedFDeriv_lt_top (hφ N) ε hC hCA 1).ne⟩), fun h hh => ?_⟩
  have hS : MeasurableSet (Ioc (-h) 0 ×ˢ C) := measurableSet_Ioc.prod hC.measurableSet
  have htr : ∀ᵐ p : ℝ × Coord 3, Tendsto (fun n => f (φ n) (p + (h, 0))) atTop
      (𝓝 (f u (p + (h, 0)))) :=
    (measurePreserving_add_right ((volume : Measure ℝ).prod (volume : Measure (Coord 3)))
      (h, 0)).quasiMeasurePreserving.ae hlim
  have h1 := lintegral_sq_le_of_tendsto hS (g := fun n p => f (φ n) (p + (h, 0)) - f (φ n) p)
    (f := fun p => f u (p + (h, 0)) - f u p) (N := N) (c := ENNReal.ofReal h ^ 2) (fun n => ?_) ?_
      fun n hn => ?_
  · refine h1.trans ((mul_le_mul_right (add_le_add_right (lintegral_sub_sq_le (A.isOpen_domain i) hC
      hCA (hf N) hh) _) 4).trans_eq ?_)
    ring
  · refine ((hf n).continuousOn.comp (continuous_id.add continuous_const).continuousOn fun p hp =>
      ⟨mem_univ _, ?_⟩).sub ((hf n).continuousOn.mono (prod_mono (subset_univ _) hCA))
    simpa using hCA hp.2
  · filter_upwards [hlim, htr] with p h1 h2 using h2.sub h1
  · have e (p : ℝ × Coord 3) : f (φ n) (p + (h, 0)) - f (φ n) p -
        (f (φ N) (p + (h, 0)) - f (φ N) p) = f (φ n - φ N) (p + (h, 0)) - f (φ n - φ N) p := by
      have e1 (q) : f (φ n - φ N) q = f (φ n) q - f (φ N) q :=
        smul_sub (Real.exp (ε * q.1)) (valueAt (φ n) i q) (valueAt (φ N) i q)
      rw [e1, e1]
      abel
    simp only [e]
    refine (lintegral_sub_sq_le (A.isOpen_domain i) hC hCA (f := f (φ n - φ N))
      (((hf n).sub (hf N)).congr fun p _ => smul_sub (Real.exp (ε * p.1)) (valueAt (φ n) i p)
        (valueAt (φ N) i p)) hh).trans ?_
    refine mul_le_of_le_one_right' ((lintegral_iteratedFDeriv_le_normSq ε (Nat.le_add_left 1 k) i C
      _).trans (hN (n, N) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩).le)

/-- A pair that is not zero is bounded away from zero over a small ball of a chart. -/
theorem exists_le_norm_of_ne_zero {w : FramePair A} (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2)
    (h0 : w ≠ 0) : ∃ i x, ∃ r > 0, Metric.closedBall x r ⊆ A.domain i ∧
      ∃ c > 0, ∀ y ∈ Metric.closedBall x r, c ≤ ‖(w.1 i y, w.2 i y)‖ := by
  obtain ⟨i, x, hx, hx'⟩ : ∃ i, ∃ x ∈ A.domain i, (w.1 i x, w.2 i x) ≠ 0 := by
    by_contra! h
    refine h0 (Prod.ext (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_))
    · by_cases hx : x ∈ A.domain i
      · exact congrArg Prod.fst (h i x hx)
      · exact hw.1.2.1 i x hx
    · by_cases hx : x ∈ A.domain i
      · exact congrArg Prod.snd (h i x hx)
      · exact hw.2.2.1 i x hx
  have hx0 := (A.isOpen_domain i).mem_nhds hx
  have hW : ContinuousAt (fun y => (w.1 i y, w.2 i y)) x := ContinuousAt.prodMk
    ((hw.1.1 i).continuousOn.continuousAt hx0)
    (continuousAt_pi.2 fun μ => (hw.2.1 i μ).continuousOn.continuousAt hx0)
  have hpos := norm_pos_iff.2 hx'
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hx0 (hW.norm.eventually_const_lt (half_lt_self hpos)))
  exact ⟨i, x, r, hr, fun y hy => (hr' hy).1, _, half_pos hpos, fun y hy => (hr' hy).2.le⟩

/-- A section that is constant for infinitely many times, where the weight does not decay, is not
square integrable. -/
theorem mk_notMem_sobolevSpace {w : FramePair A} (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2)
    (h0 : w ≠ 0) {u : ℝ → FramePair A} {T : Set ℝ} (hT : MeasurableSet T) (hT' : volume T = ⊤)
    (hu : ∀ t ∈ T, u t = w) {ε : ℝ} (hε : ∀ t ∈ T, 0 ≤ ε * t) (k : ℕ) :
    (Submodule.Quotient.mk u : SectionClass A) ∉ sobolevSpace P ε k := by
  intro hm
  obtain ⟨i, x, r, hr, hrA, c, hc, hcw⟩ := exists_le_norm_of_ne_zero hw h0
  refine absurd (lintegral_lt_top_of_mem_sobolevSpace hm (isCompact_closedBall x r) hrA)
    (not_lt_top_iff.2 (top_le_iff.1 ?_))
  calc (⊤ : ENNReal) = ENNReal.ofReal c ^ 2 * volume (T ×ˢ Metric.closedBall x r) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hT', ENNReal.top_mul
          (Metric.measure_closedBall_pos _ _ hr).ne', ENNReal.mul_top
            (pow_ne_zero _ (ENNReal.ofReal_pos.2 hc).ne')]
    _ = ∫⁻ _ in T ×ˢ Metric.closedBall x r, ENNReal.ofReal c ^ 2 := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in T ×ˢ Metric.closedBall x r, ‖Real.exp (ε * p.1) • valueAt u i p‖ₑ ^ 2 := by
        refine setLIntegral_mono' (hT.prod measurableSet_closedBall) fun p hp =>
          pow_le_pow_left' ?_ 2
        rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, Real.abs_exp, valueAt, hu p.1 hp.1]
        exact ENNReal.ofReal_le_ofReal ((hcw _ hp.2).trans
          (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (hε p.1 hp.1))))
    _ ≤ _ := lintegral_mono_set (prod_mono_left (subset_univ _))

end InstantonFloer.Admissible
