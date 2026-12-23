/-
The energy of monopole trajectories decays into their quiet segments.
-/
import Canon.Lemmas.Analysis.ExponentialMaximum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Convex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.System

/-!
# The energy in quiet segments

If a trajectory has little energy near all times of a segment, it is near zeros of the gradient
there.  So the square of its speed is convex, and the energy near a time of the segment is
exponentially small in the distance from the ends.

## Main result

* `FurtherProofs.MonopoleKnot.IsMorse.exists_localEnergy_le`: the bound for the energy.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FarTopology.InstantonClosed (le_add_exp_of_sq_mul_le_deriv2)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function which is less than a multiple of its second derivative is small, in the mean, far
from the ends of an interval. -/
private theorem integral_le_of_sq_mul_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ t, 0 ≤ f t)
    {δ a b : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo (a - 1) (b + 2), δ ^ 2 * f t ≤ iteratedDeriv 2 f t) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ s in (t - 2)..(t + 3), f s ≤ 6 * Real.exp (3 * δ) *
      ((∫ s in (a - 2)..(a + 3), f s) * Real.exp (-δ * (t - a)) +
        (∫ s in (b - 2)..(b + 3), f s) * Real.exp (-δ * (b - t))) := by
  have hc := hf.continuous
  have hi (c d : ℝ) : IntervalIntegrable f volume c d := hc.intervalIntegrable c d
  -- there are times near the ends where the function is at most its mean
  have hmin (c : ℝ) : ∃ s ∈ Icc c (c + 1), f s ≤ ∫ s in c..(c + 1), f s := by
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : c ≤ c + 1))
      hc.continuousOn
    refine ⟨s, hs, ?_⟩
    have := intervalIntegral.integral_mono_on (by linarith : c ≤ c + 1)
      (intervalIntegrable_const (c := f s)) (hi c (c + 1)) fun t ht => hmin ht
    simpa using this
  have hsub {c d c' d' : ℝ} (h1 : c' ≤ c) (h2 : c ≤ d) (h3 : d ≤ d') :
      ∫ s in c..d, f s ≤ ∫ s in c'..d', f s :=
    intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ hf0) (hi _ _)
  have h0 {c d : ℝ} (h : c ≤ d) : 0 ≤ ∫ s in c..d, f s :=
    intervalIntegral.integral_nonneg h fun s _ => hf0 s
  set A := ∫ s in (a - 2)..(a + 3), f s
  set B := ∫ s in (b - 2)..(b + 3), f s
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨a', ha', hfa⟩ := hmin (a - 1)
  obtain ⟨b', hb', hfb⟩ := hmin (b + 1)
  rw [sub_add_cancel] at ha' hfa
  have hfa' : f a' ≤ A := hfa.trans (hsub (by linarith) (by linarith) (by linarith))
  have hfb' : f b' ≤ B := hfb.trans (hsub (by linarith) (by linarith) (by linarith))
  have hA0 : 0 ≤ A := h0 (by linarith)
  have hB0 : 0 ≤ B := h0 (by linarith)
  have h1 (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have h2 (t : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  -- the bound at the times near `t` between the ends
  set A' := A * (Real.exp (3 * δ) * Real.exp (-δ * (t - a))) with hA'
  set B' := B * (Real.exp (3 * δ) * Real.exp (-δ * (b - t))) with hB'
  have hA'0 : 0 ≤ A' := by positivity
  have hB'0 : 0 ≤ B' := by positivity
  have hmid (s : ℝ) (hs : s ∈ Icc a (b + 1)) (hst : s ∈ Icc (t - 2) (t + 3)) : f s ≤ A' + B' := by
    refine (le_add_exp_of_sq_mul_le_deriv2 (a := a') (b := b') (μ := δ) (fun s _ => h1 s)
      (fun s _ => h2 s) (fun s hs => h s ⟨by linarith [hs.1, ha'.1], by linarith [hs.2, hb'.2]⟩)
      (hf0 _) (hf0 _) ⟨by linarith [hs.1, ha'.2], by linarith [hs.2, hb'.1]⟩).trans ?_
    rw [hA', hB', ← Real.exp_add, ← Real.exp_add]
    gcongr
    · nlinarith [ha'.2, hst.1]
    · nlinarith [hb'.1, hst.2]
  -- the times before `a`, those between `a` and `b + 1`, and the times after `b + 1`
  have hl : ∫ s in (t - 2)..(max (t - 2) a), f s ≤ A' := by
    rcases le_total a (t - 2) with h3 | h3
    · rw [max_eq_left h3, intervalIntegral.integral_same]
      exact hA'0
    · rw [max_eq_right h3]
      refine (hsub (by linarith [ht.1]) h3 (by linarith)).trans (le_mul_of_one_le_right hA0 ?_)
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
  have hr : ∫ s in (min (t + 3) (b + 1))..(t + 3), f s ≤ B' := by
    rcases le_total (t + 3) (b + 1) with h3 | h3
    · rw [min_eq_left h3, intervalIntegral.integral_same]
      exact hB'0
    · rw [min_eq_right h3]
      refine (hsub (by linarith) h3 (by linarith [ht.2])).trans (le_mul_of_one_le_right hB0 ?_)
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
  have hm : ∫ s in (max (t - 2) a)..(min (t + 3) (b + 1)), f s ≤ 5 * (A' + B') := by
    have h3 : max (t - 2) a ≤ t := max_le (by linarith) ht.1
    have h4 : t ≤ min (t + 3) (b + 1) := le_min (by linarith) (by linarith [ht.2])
    have h5 := intervalIntegral.integral_mono_on (h3.trans h4) (hi _ _)
      (intervalIntegrable_const (c := A' + B')) fun s hs =>
        hmid s ⟨(le_max_right _ _).trans hs.1, hs.2.trans (min_le_right _ _)⟩
          ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [le_max_left (t - 2) a, min_le_left (t + 3) (b + 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (min (t + 3) (b + 1))) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ (max (t - 2) a)) (hi _ _)]
  refine (add_le_add (add_le_add hl hm) hr).trans ?_
  rw [hA', hB']
  nlinarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}

/-- **The energy decays exponentially into quiet segments.** -/
theorem IsMorse.exists_localEnergy_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q) (hM : IsMorse he u q Ω) :
    ∃ η > 0, ∃ δ > 0, ∃ C : ℝ, ∀ (z : ℝ → MonopoleFloer.Field Y) (a b : ℝ),
      IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) z → (∀ t ∈ Icc a b, localEnergy e z t ≤ η) →
      ∀ t ∈ Icc a b, localEnergy e z t ≤ C * (localEnergy e z a * Real.exp (-δ * (t - a)) +
        localEnergy e z b * Real.exp (-δ * (b - t))) := by
  obtain ⟨S, hS⟩ := hM.exists_isStationarySystem hu hu0 hq
  -- one constant for all zeros in `S`
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ∀ (z : ℝ → MonopoleFloer.Field Y) (t : ℝ),
      IsSmoothFamily z → (∀ᶠ s in 𝓝 t, timeDeriv 1 z s = -gradient he u q (z s)) →
      fieldNorm e 3 (z t - x) ≤ δ →
        δ ^ 2 * fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) ≤
          iteratedDeriv 2 (fun s => fieldInner e (timeDeriv 1 z s) (timeDeriv 1 z s)) t := by
    refine (eventually_all_finite hS.finite).2 fun x hx => ?_
    obtain ⟨ε, hε, δ, hδ, h⟩ := (hM.isMorseAt x (hS.subset hx)
      (hS.isStationary x hx)).exists_convex_speed hu hu0 hq
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε hδ)] with μ hμ z t hz hz' hzx
    refine le_trans ?_ (h z t hz hz' (hzx.trans (hμ.2.trans (min_le_left _ _))))
    have h0 := fieldNorm_zero_sq_le_fieldInner he
      (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t)
    have hμδ := pow_le_pow_left₀ hμ.1.le (hμ.2.trans (min_le_right _ _)) 2
    refine mul_le_mul_of_nonneg_right hμδ ?_
    linarith [sq_nonneg (fieldNorm e 0 (timeDeriv 1 z t))]
  obtain ⟨δ, hδ, hδ0⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, hnear⟩ := hS.exists_near hu hu0 hq hM.toIsRegion 3 hδ0
  refine ⟨η, hη, δ, hδ0, 24 * Real.exp (3 * δ), fun z a b hz hE t ht => ?_⟩
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1.1 1
  have hvs := isSmoothField_slice hv
  set f : ℝ → ℝ := fun t => fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) with hf
  have hf1 (t : ℝ) : fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ 4 * f t :=
    fieldNorm_zero_sq_le_fieldInner he (hvs t)
  have hf2 (t : ℝ) : f t ≤ fieldNorm e 0 (timeDeriv 1 z t) ^ 2 := by
    rw [sq]
    exact (le_abs_self _).trans (abs_fieldInner_le he (hvs t) (hvs t))
  have hfs : ContDiff ℝ ∞ f := contDiff_fieldInner he hv hv
  -- the square of the speed is convex
  have hconv : ∀ s ∈ Ioo (a - 1) (b + 2), δ ^ 2 * f s ≤ iteratedDeriv 2 f s := fun s hs => by
    obtain ⟨r, hr, hrs⟩ : ∃ r ∈ Icc a b, s ∈ Icc (r - 1) (r + 2) := by
      refine ⟨max a (min b s), ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_left _ _)⟩,
        ?_, ?_⟩
      · rw [sub_le_iff_le_add]
        exact max_le (by linarith [hs.1]) ((min_le_right _ _).trans (by linarith))
      · rw [← sub_le_iff_le_add]
        exact (le_min (by linarith [hs.2]) (by linarith)).trans (le_max_right _ _)
    obtain ⟨x, hx, g, hg, hgx⟩ := hnear z r (hz.mono (Icc_subset_Icc (by linarith [hr.1])
      (by linarith [hr.2]))) (hE r hr)
    have h2 := (hz.gaugeField hM.toIsRegion hu hu0 hq hg).1
    have h3 := hδ x hx _ s h2.1 (eventually_of_mem (Icc_mem_nhds (by linarith [hs.1])
      (by linarith [hs.2])) h2.2) (hgx s hrs)
    simpa only [timeDeriv_gaugeField he g hz.1.1, fieldInner_turnField hu0 hg] using h3
  have hi (c d : ℝ) : IntervalIntegrable f volume c d := hfs.continuous.intervalIntegrable c d
  have hi' (c d : ℝ) := (continuous_fieldNorm_sq_family he hv 0).intervalIntegrable
    (μ := volume) c d
  have hle (t : ℝ) : ∫ s in (t - 2)..(t + 3), f s ≤ localEnergy e z t :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) (hi' _ _) fun s _ => hf2 s
  calc
    localEnergy e z t ≤ ∫ s in (t - 2)..(t + 3), 4 * f s :=
      intervalIntegral.integral_mono_on (by linarith) (hi' _ _) ((hi _ _).const_mul 4)
        fun s _ => hf1 s
    _ = 4 * ∫ s in (t - 2)..(t + 3), f s := intervalIntegral.integral_const_mul 4 f
    _ ≤ 4 * (6 * Real.exp (3 * δ) * (localEnergy e z a * Real.exp (-δ * (t - a)) +
        localEnergy e z b * Real.exp (-δ * (b - t)))) := by
      refine mul_le_mul_of_nonneg_left ((integral_le_of_sq_mul_le hfs (fun t => ?_) hδ0 hconv
        ht).trans ?_) (by simp)
      · linarith [hf1 t, sq_nonneg (fieldNorm e 0 (timeDeriv 1 z t))]
      · gcongr
        exacts [hle a, hle b]
    _ = 24 * Real.exp (3 * δ) * _ := by ring

end FurtherProofs.MonopoleKnot
