/-
Forms on a sheet whose exterior derivative is given by their periods.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Periods

/-!
# Forms whose derivative is given by their periods

The part along a parallel function of an infinitesimal change of a critical point is a form on the
sheet whose exterior derivative is given by its periods on the loops.  If the weights of the loops
are small and not zero, the periods vanish.

## Main definitions

* `FurtherProofs.PropertyP.loopPeriod β k x`: the integral of the form round the loop of the
  family `k` through `x`.
* `FurtherProofs.PropertyP.IsPeriodForm κ ε β`: the equation.

## Main results

* `FurtherProofs.PropertyP.IsPeriodForm.period_eq_zero`.
-/

open scoped ContDiff Topology
open Set MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {κ : Fin 2 → ℝ → ℝ → ℝ} {β : ℝ × ℂ → ℝ × ℂ →L[ℝ] V} {ε : ℝ} {x y : ℝ × ℂ} {k : Fin 2}

theorem add_one_add_one (k : Fin 2) : k + 1 + 1 = k := by
  fin_cases k <;> rfl

section Ode

variable [CompleteSpace V] {w : Fin 2 → ℝ → ℝ} {P : Fin 2 → ℝ → V} {a b : ℝ}

/-- On an interval on which one of the weights vanishes the first function is constant and the
second one changes by a multiple of it. -/
theorem eq_add_smul_of_hasDerivAt (hw : ∀ k, Continuous (w k))
    (hP : ∀ k t, HasDerivAt (P k) (w (k + 1) t • P (k + 1) t) t)
    (h : ∀ t ∈ Icc a b, w (k + 1) t = 0) (hab : a ≤ b) :
    P k b = P k a ∧ P (k + 1) b = P (k + 1) a + (∫ t in a..b, w k t) • P k a := by
  have h1 : ∀ t ∈ Icc a b, P k t = P k a := constant_of_has_deriv_right_zero
    (fun t _ => (hP k t).continuousAt.continuousWithinAt) fun t ht => by
      have h2 := (hP k t).hasDerivWithinAt (s := Ici t)
      rwa [h t (Ico_subset_Icc_self ht), zero_smul] at h2
  refine ⟨h1 b (right_mem_Icc.2 hab), ?_⟩
  rw [← intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P (k + 1)) (f' := fun t => w k t • P k a) (fun t ht => ?_)
    (((hw k).smul continuous_const).intervalIntegrable a b), add_sub_cancel]
  have h2 := hP (k + 1) t
  rwa [add_one_add_one, h1 t (by rwa [uIcc_of_le hab] at ht)] at h2

/-- Two functions which change by small multiples of each other, at different times, and are
periodic up to a sign vanish. -/
theorem eq_zero_of_hasDerivAt (hw : ∀ k, Continuous (w k))
    (hP : ∀ k t, HasDerivAt (P k) (w (k + 1) t • P (k + 1) t) t)
    (h0 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, w 0 t = 0) (h1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), w 1 t = 0)
    (hε : ε = 1 ∨ ε = -1) (hper : ∀ k t, P k (t + 1) = ε • P k t)
    (hs : ∀ k, 0 < |∫ t in (0 : ℝ)..1, w k t| ∧ |∫ t in (0 : ℝ)..1, w k t| < 2) (t : ℝ) :
    P k t = 0 := by
  have hi := fun k a b => (hw k).intervalIntegrable (μ := volume) a b
  have hW0 : ∫ t in (0 : ℝ)..1 / 2, w 0 t = ∫ t in (0 : ℝ)..1, w 0 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 0 (1 / 2)) (hi 0 (1 / 2) 1),
      intervalIntegral.integral_congr (g := 0) (a := 1 / 2) (b := 1) fun t ht => h0 t (by
        rwa [uIcc_of_le (by norm_num)] at ht)]
    simp
  have hW1 : ∫ t in (1 / 2 : ℝ)..1, w 1 t = ∫ t in (0 : ℝ)..1, w 1 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 1 0 (1 / 2)) (hi 1 (1 / 2) 1),
      intervalIntegral.integral_congr (g := 0) (a := 0) (b := 1 / 2) fun t ht => h1 t (by
        rwa [uIcc_of_le (by norm_num)] at ht)]
    simp
  have key0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), P 0 t = P 0 0 ∧
      P 1 t = P 1 0 + (∫ t in (0 : ℝ)..t, w 0 t) • P 0 0 := fun t ht =>
    eq_add_smul_of_hasDerivAt (k := 0) hw hP (fun s hs => h1 s ⟨hs.1, hs.2.trans ht.2⟩) ht.1
  have key1 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, P 1 t = P 1 (1 / 2) ∧
      P 0 t = P 0 (1 / 2) + (∫ t in (1 / 2 : ℝ)..t, w 1 t) • P 1 (1 / 2) := fun t ht =>
    eq_add_smul_of_hasDerivAt (k := 1) hw hP (fun s hs => h0 s ⟨hs.1, hs.2.trans ht.2⟩) ht.1
  have hhalf := key0 (1 / 2) (by norm_num)
  have hone := key1 1 (by norm_num)
  have hp := fun k => hper k 0
  simp only [zero_add] at hp
  rw [hW0] at hhalf
  rw [hW1, hp, hp] at hone
  have hz : P 0 0 = 0 ∧ P 1 0 = 0 := by
    obtain ⟨hs0, hs0'⟩ := hs 0
    obtain ⟨hs1, hs1'⟩ := hs 1
    have h2 := hone.2
    rw [← hone.1, hhalf.1] at h2
    have h3 := hone.1.trans hhalf.2
    generalize ∫ t in (0 : ℝ)..1, w 0 t = W₀ at hs0 hs0' h3
    generalize ∫ t in (0 : ℝ)..1, w 1 t = W₁ at hs1 hs1' h2
    rcases hε with rfl | rfl
    · simp only [one_smul, left_eq_add, smul_eq_zero] at h2 h3
      exact ⟨h3.resolve_left (abs_pos.1 hs0), h2.resolve_left (abs_pos.1 hs1)⟩
    · have h4 : (W₀ * W₁ + 4) • P 1 0 = 0 := by
        linear_combination (norm := module) W₀ • h2 - (2 : ℝ) • h3
      have h5 : W₀ * W₁ + 4 ≠ 0 := fun h5 => by
        have h6 : |W₀ * W₁| < 2 * 2 := by
          rw [abs_mul]
          exact mul_lt_mul'' hs0' hs1' (abs_nonneg _) (abs_nonneg _)
        linarith [neg_abs_le (W₀ * W₁)]
      have h6 := (smul_eq_zero.1 h4).resolve_left h5
      rw [h6, smul_zero, zero_add, eq_comm, smul_eq_zero] at h3
      exact ⟨h3.resolve_left (abs_pos.1 hs0), h6⟩
  have hz' : P 0 (1 / 2) = 0 ∧ P 1 (1 / 2) = 0 := by
    rw [hhalf.1, hhalf.2, hz.1, hz.2, smul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  have hpz : Function.Periodic (fun t => ∀ k, P k t = 0) 1 := fun t => by
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    simp only [hper, smul_eq_zero, hε0, false_or]
  revert k
  show (fun t => ∀ k, P k t = 0) t
  obtain ⟨s, hs, hst⟩ := hpz.exists_mem_Ico₀ one_pos t
  rw [hst]
  intro k
  rcases le_total s (1 / 2) with h | h
  · have h2 := key0 s ⟨hs.1, h⟩
    rw [hz.1, hz.2, smul_zero, add_zero] at h2
    fin_cases k
    exacts [h2.1, h2.2]
  · have h2 := key1 s ⟨h, hs.2.le⟩
    rw [hz'.1, hz'.2, smul_zero, add_zero] at h2
    fin_cases k
    exacts [h2.2, h2.1]

end Ode

/-- The part of the sheet which is filled by the closed loops of a family near the centre. -/
def loopStrip (k : Fin 2) : Set (ℝ × ℂ) := {x | loopPosition k x.2 ∈ Ioo (1 / 8 : ℝ) (7 / 8)}

theorem loopStrip_subset (k : Fin 2) : loopStrip k ⊆ sheet := by
  fin_cases k
  exacts [subset_union_right.trans cross_subset_sheet, subset_union_left.trans cross_subset_sheet]

theorem center_mem_loopStrip (t : ℝ) (k : Fin 2) : (t, sheetCenter) ∈ loopStrip k := by
  fin_cases k <;> norm_num [loopStrip, loopPosition, sheetCenter]

theorem add_mem_loopStrip (hx : x ∈ loopStrip k) (s : ℝ) :
    x + s • sheetBasis (loopDirection k) ∈ loopStrip k := by
  rwa [loopStrip, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
    loopPosition_sheetBasis, smul_zero, add_zero]

theorem sheetBasis_loopDirection (k : Fin 2) :
    sheetBasis (loopDirection k) = slice (sheetBasis (loopDirection k)).2 := by
  fin_cases k <;> rfl

/-- The integral of a form round the loop of the family `k` through the point `x`. -/
def loopPeriod (β : ℝ × ℂ → ℝ × ℂ →L[ℝ] V) (k : Fin 2) (x : ℝ × ℂ) : V :=
  segmentIntegral β (sheetBasis (loopDirection k)) x

/-- The exterior derivative of the form `β` on the sheet is given by its periods. -/
structure IsPeriodForm (κ : Fin 2 → ℝ → ℝ → ℝ) (ε : ℝ) (β : ℝ × ℂ → ℝ × ℂ →L[ℝ] V) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ β sheet
  add_time (x : ℝ × ℂ) : x ∈ sheet → β (x + (1, 0)) = ε • β x
  add_loop (k : Fin 2) (x : ℝ × ℂ) : x ∈ sheet → β (x + sheetBasis (loopDirection k)) = β x
  fderiv_slice (x : ℝ × ℂ) : x ∈ sheet →
    fderiv ℝ β x (slice 1) (slice Complex.I) = fderiv ℝ β x (slice Complex.I) (slice 1)
  fderiv_time (k : Fin 2) (x : ℝ × ℂ) : x ∈ sheet →
    fderiv ℝ β x (1, 0) (sheetBasis (loopDirection k)) -
      fderiv ℝ β x (sheetBasis (loopDirection k)) (1, 0) =
        profileWeight κ (k + 1) x • loopPeriod β (k + 1) x

namespace IsPeriodForm

variable (hβ : IsPeriodForm κ ε β)
include hβ

/-- The form is closed on the slices. -/
theorem fderiv_slice_comm (hx : x ∈ sheet) (s s' : ℂ) :
    fderiv ℝ β x (slice s) (slice s') = fderiv ℝ β x (slice s') (slice s) := by
  have h1 : ∀ s : ℂ, slice s = s.re • slice 1 + s.im • slice Complex.I := fun s => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [h1 s, h1 s']
  simp only [map_add, map_smul, add_apply, smul_apply, hβ.fderiv_slice x hx]
  module

variable [CompleteSpace V]

/-- The change of the periods. -/
theorem exists_hasFDerivAt_period (hx : x ∈ loopStrip k) :
    ∃ L : ℝ × ℂ →L[ℝ] V, HasFDerivAt (loopPeriod β k) L x ∧ ∀ w, L w = ∫ τ in (0 : ℝ)..1,
      (fderiv ℝ β (x + τ • sheetBasis (loopDirection k)) w (sheetBasis (loopDirection k)) -
        fderiv ℝ β (x + τ • sheetBasis (loopDirection k)) (sheetBasis (loopDirection k)) w) := by
  obtain ⟨L, hL, h⟩ := exists_hasFDerivAt_segmentIntegral isOpen_sheet hβ.contDiffOn
    fun τ _ => loopStrip_subset k (add_mem_loopStrip hx τ)
  exact ⟨L, hL, fun w => by rw [h, hβ.add_loop k x (loopStrip_subset k hx), sub_self, add_zero]⟩

/-- The periods are constant on the slices. -/
theorem period_eq (hx : x ∈ loopStrip k) (hy : y ∈ loopStrip k) (h : x.1 = y.1) :
    loopPeriod β k x = loopPeriod β k y := by
  obtain ⟨t, z⟩ := x
  obtain ⟨t', z'⟩ := y
  obtain rfl : t = t' := h
  have hd : ∀ z, loopPosition k z ∈ Ioo (1 / 8 : ℝ) (7 / 8) →
      HasFDerivAt (fun z => loopPeriod β k (t, z)) (0 : ℂ →L[ℝ] V) z := fun z hz => by
    obtain ⟨L, hL, h1⟩ := hβ.exists_hasFDerivAt_period (x := (t, z)) hz
    refine (hL.comp z (hasFDerivAt_prodMk_right t z)).congr_fderiv ?_
    ext1 s
    refine (h1 _).trans ((intervalIntegral.integral_congr fun τ _ => ?_).trans
      intervalIntegral.integral_zero)
    rw [sheetBasis_loopDirection]
    exact sub_eq_zero.2 (hβ.fderiv_slice_comm
      (loopStrip_subset k (by exact add_mem_loopStrip hz τ)) _ _)
  have ho : IsOpen (loopPosition k ⁻¹' Ioo (1 / 8 : ℝ) (7 / 8)) :=
    isOpen_Ioo.preimage (loopPosition k).continuous
  exact ho.is_const_of_fderiv_eq_zero
    ((convex_Ioo _ _).linear_preimage (loopPosition k).toLinearMap).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).fderiv)
    hx hy

/-- The change of the periods with the time. -/
theorem hasDerivAt_period (hκ : IsLoopProfile κ) (k : Fin 2) (t : ℝ) :
    HasDerivAt (fun t => loopPeriod β k (t, sheetCenter))
      (loopWeight κ (k + 1) t • loopPeriod β (k + 1) (t, sheetCenter)) t := by
  have hc := center_mem_loopStrip t
  obtain ⟨L, hL, h1⟩ := hβ.exists_hasFDerivAt_period (hc k)
  have hb : loopPosition (k + 1) (sheetBasis (loopDirection k)).2 = 1 := by
    fin_cases k <;> simp [loopPosition, loopDirection, sheetBasis]
  have hs : loopPosition (k + 1) sheetCenter = 1 / 5 := by
    fin_cases k <;> simp [loopPosition, sheetCenter]
  refine (hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
    (hasDerivAt_const t sheetCenter))).congr_deriv ((h1 _).trans ?_)
  rw [loopWeight, ← intervalIntegral.integral_smul_const]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  have hm := add_mem_loopStrip (hc k) τ
  refine (hβ.fderiv_time k _ (loopStrip_subset k hm)).trans ?_
  have h2 : loopPosition (k + 1) ((t, sheetCenter) + τ • sheetBasis (loopDirection k)).2 =
      1 / 5 + τ := by
    rw [Prod.snd_add, Prod.smul_snd, map_add, map_smul, hb, hs, smul_eq_mul, mul_one]
  have h3 : ((t, sheetCenter) + τ • sheetBasis (loopDirection k)).1 = t := by
    rw [sheetBasis_loopDirection]
    simp
  rw [profileWeight, h2, h3]
  rcases eq_or_ne (κ (k + 1) t (1 / 5 + τ)) 0 with h | h
  · simp only [h, zero_smul]
  · rw [hβ.period_eq (y := (t, sheetCenter)) (h2 ▸ hκ.mem_Ioo hτ h :) (hc (k + 1)) h3]

omit [CompleteSpace V] in
/-- The periods after a unit of time. -/
theorem period_add_one (k : Fin 2) (t : ℝ) :
    loopPeriod β k (t + 1, sheetCenter) = ε • loopPeriod β k (t, sheetCenter) := by
  rw [loopPeriod, loopPeriod, segmentIntegral, segmentIntegral, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have h1 : (t + 1, sheetCenter) + τ • sheetBasis (loopDirection k) =
      (t, sheetCenter) + τ • sheetBasis (loopDirection k) + (1, 0) := by
    rw [add_right_comm]
    simp
  simp only [h1, hβ.add_time _ (loopStrip_subset k (add_mem_loopStrip
    (center_mem_loopStrip t k) τ)), smul_apply]

/-- **The periods vanish.** -/
theorem period_eq_zero (hκ : IsLoopProfile κ) (hκ' : IsSmallProfile κ) (hε : ε = 1 ∨ ε = -1)
    (hx : x ∈ loopStrip k) : loopPeriod β k x = 0 := by
  rw [hβ.period_eq hx (center_mem_loopStrip x.1 k) rfl]
  exact eq_zero_of_hasDerivAt (P := fun k t => loopPeriod β k (t, sheetCenter))
    hκ.continuous_loopWeight (hβ.hasDerivAt_period hκ)
    (fun t ht => by simp [loopWeight, hκ.eq_zero_fst t _ ht])
    (fun t ht => by simp [loopWeight, hκ.eq_zero_snd t _ ht]) hε hβ.period_add_one hκ' x.1

section Half

variable (hκ : IsLoopProfile κ) (h0 : ∀ t r, κ (k + 1) t r = 0)
include hκ h0

/-- If the loops of one family have no weight, the periods of the other one are constant. -/
theorem period_eq_period (hx : x ∈ loopStrip k) (hy : y ∈ loopStrip k) :
    loopPeriod β k x = loopPeriod β k y := by
  rw [hβ.period_eq hx (center_mem_loopStrip x.1 k) rfl,
    hβ.period_eq hy (center_mem_loopStrip y.1 k) rfl]
  refine is_const_of_deriv_eq_zero (f := fun t => loopPeriod β k (t, sheetCenter))
    (fun t => (hβ.hasDerivAt_period hκ k t).differentiableAt) (fun t => ?_) x.1 y.1
  rw [(hβ.hasDerivAt_period hκ k t).deriv, loopWeight]
  simp [h0]

/-- The periods vanish if they change their sign with the time. -/
theorem period_eq_zero_of_neg (hε : ε = -1) (hx : x ∈ loopStrip k) : loopPeriod β k x = 0 := by
  rw [hβ.period_eq_period hκ h0 hx (center_mem_loopStrip 0 k)]
  have h1 := hβ.period_add_one k 0
  rw [hβ.period_eq_period hκ h0 (center_mem_loopStrip _ k) (center_mem_loopStrip 0 k), hε,
    neg_one_smul] at h1
  have := IsAddTorsionFree.of_isTorsionFree ℝ V
  exact self_eq_neg.1 h1

/-- The periods vanish if the loops have a total weight. -/
theorem period_eq_zero_of_integral_ne_zero (hε : ε = 1 ∨ ε = -1)
    (hW : ∫ t in (0 : ℝ)..1, loopWeight κ k t ≠ 0) (hx : x ∈ loopStrip k) :
    loopPeriod β k x = 0 := by
  rcases hε with hε | hε
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hβ.hasDerivAt_period hκ (k + 1) t) (Continuous.intervalIntegrable ?_ _ _)
    · have h2 := hβ.period_add_one (k + 1) 0
      rw [zero_add, hε, one_smul] at h2
      simp only [add_one_add_one, hβ.period_eq_period hκ h0 (center_mem_loopStrip _ k) hx] at h1
      rw [intervalIntegral.integral_smul_const, h2, sub_self] at h1
      exact (smul_eq_zero.1 h1).resolve_left hW
    · simp only [add_one_add_one, hβ.period_eq_period hκ h0 (center_mem_loopStrip _ k) hx]
      exact (hκ.continuous_loopWeight k).smul continuous_const
  · exact hβ.period_eq_zero_of_neg hκ h0 hε hx

end Half

end IsPeriodForm

end FurtherProofs.PropertyP
