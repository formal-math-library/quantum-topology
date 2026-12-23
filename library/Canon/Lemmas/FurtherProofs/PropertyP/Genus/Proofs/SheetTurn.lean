/-
A gauge transformation up to a sign on the coverings of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NearRoot
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.BandedCover
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SheetSlab
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SignedTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignModel
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SignedField

/-!
# The turn across a sheet

The piece `B.piece isPlaneFun_one k` is the covering with `k` sheets of a neck, which turns across a
band.  Over the core of the band and the time `0` there are `k` tori.  A sheet is bounded by two of
them.  The gauge transformation which turns from `1` to `-1` across a sheet is smooth up to sign off
these tori, and it changes its sign around them.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.sheetTurn`: the gauge transformation.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.isSignedField_sheetTurn`
* `FurtherProofs.PropertyP.BandedSurface.exists_isSignedTurn_sheetTurn`: the sign around a torus.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {k : ℕ} [NeZero k]

/-- A periodic function which is one at a quarter and zero at three quarters of the period is, up to
integers, on one half of the period a function which falls by one along each period, and this
function is an integer on the other half. -/
private theorem exists_stair {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Periodic g 1)
    (h1 : g =ᶠ[𝓝 (1 / 4)] 1) (h0 : g =ᶠ[𝓝 (3 / 4)] 0) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ (∀ t, l (t + 1) = l t - 1) ∧
      ∀ t, (Real.cos (2 * Real.pi * t) ≤ 0 → ∃ m : ℤ, l t = g t + m) ∧
        (0 ≤ Real.cos (2 * Real.pi * t) → ∃ m : ℤ, l t = m) := by
  let h : ℝ → ℝ := fun t => if t < 1 / 4 then 1 else if t < 3 / 4 then g t else 0
  have hh1 {t : ℝ} (ht : t < 1 / 4) : h t = 1 := if_pos ht
  have hh2 {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t < 3 / 4) : h t = g t :=
    (if_neg (not_lt.2 ht)).trans (if_pos ht')
  have hh3 {t : ℝ} (ht : 3 / 4 ≤ t) : h t = 0 :=
    (if_neg (not_lt.2 (by linarith))).trans (if_neg (not_lt.2 ht))
  have hh4 : h =ᶠ[𝓝 (3 / 4)] 0 := by
    filter_upwards [h0, Ioi_mem_nhds (show (1 / 4 : ℝ) < 3 / 4 by norm_num)] with s hs hs'
    rcases lt_or_ge s (3 / 4) with h2 | h2
    · rw [hh2 (le_of_lt hs') h2, hs]
    · exact hh3 h2
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_trichotomy t (1 / 4) with ht | rfl | ht
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs using hh1 hs
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h1, Iio_mem_nhds (show (1 / 4 : ℝ) < 3 / 4 by norm_num)] with s hs hs'
      rcases lt_or_ge s (1 / 4) with h2 | h2
      · exact hh1 h2
      · rw [hh2 h2 hs', hs]
        rfl
    · rcases lt_trichotomy t (3 / 4) with ht' | rfl | ht'
      · refine hg.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht ht'] with s hs using hh2 hs.1.le hs.2
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hh4
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht'] with s hs using hh3 (le_of_lt hs)
  let l : ℝ → ℝ := fun t => h (t - ⌊t + 1 / 4⌋) - ⌊t + 1 / 4⌋
  have hl {t : ℝ} {m : ℤ} (h2 : m ≤ t + 1 / 4) (h3 : t + 1 / 4 < m + 1) : l t = h (t - m) - m := by
    have h4 : ⌊t + 1 / 4⌋ = m := Int.floor_eq_iff.2 ⟨h2, h3⟩
    simp only [l, h4]
  refine ⟨l, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t => ?_⟩
  · set m := ⌊t + 1 / 4⌋ with hm
    have h2 := Int.floor_le (t + 1 / 4)
    have h3 := Int.lt_floor_add_one (t + 1 / 4)
    rw [← hm] at h2 h3
    rcases h2.lt_or_eq with h4 | h4
    · have h5 : ContDiff ℝ ∞ fun t => h (t - m) - m :=
        (hh.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
      refine h5.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show m - 1 / 4 < t by linarith)
        (show t < m + 3 / 4 by linarith)] with s hs
      exact hl (by linarith [hs.1]) (by linarith [hs.2])
    · refine (contDiffAt_const (c := 1 - (m : ℝ))).congr_of_eventuallyEq ?_
      have h5 : Tendsto (fun s : ℝ => s - ((m - 1 : ℤ) : ℝ)) (𝓝 t) (𝓝 (3 / 4)) := by
        have h6 : 3 / 4 = t - ((m - 1 : ℤ) : ℝ) := by
          push_cast
          linarith
        rw [h6]
        exact (continuous_id.sub continuous_const).tendsto t
      filter_upwards [h5.eventually hh4, Ioo_mem_nhds (show m - 1 / 2 < t by linarith)
        (show t < m by linarith)] with s hs hs'
      rcases lt_or_ge s (m - 1 / 4) with h6 | h6
      · rw [hl (m := m - 1) (by push_cast; linarith [hs'.1]) (by push_cast; linarith), hs]
        push_cast
        simp
      · rw [hl (m := m) (by linarith) (by linarith [hs'.2]), hh1 (by linarith [hs'.2])]
  · have h2 : ⌊t + 1 + 1 / 4⌋ = ⌊t + 1 / 4⌋ + 1 := by
      rw [← Int.floor_add_one]
      congr 1
      ring
    simp only [l, h2]
    push_cast
    rw [add_sub_add_right_eq_sub]
    ring
  · set m := ⌊t + 1 / 4⌋ with hm
    have h2 := Int.floor_le (t + 1 / 4)
    have h3 := Int.lt_floor_add_one (t + 1 / 4)
    rw [← hm] at h2 h3
    have h4 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t - m)) := by
      rw [← Real.cos_sub_int_mul_two_pi _ m]
      congr 1
      ring
    have h5 := Real.pi_pos
    have h6 : g (t - m) = g t := by
      have h7 := hp.sub_int_mul_eq m (x := t)
      rwa [mul_one] at h7
    rw [h4, hl h2 h3]
    rcases lt_or_ge (t - m) (1 / 4) with h7 | h7
    · refine ⟨fun h => ⟨1 - m, ?_⟩, fun _ => ⟨1 - m, by rw [hh1 h7]; push_cast; ring⟩⟩
      have h8 : t - m = -(1 / 4) := by
        by_contra h8
        have h9 : -(1 / 4) < t - m := lt_of_le_of_ne (by linarith) (Ne.symm h8)
        exact h.not_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
      have h9 := hp (t - m)
      rw [h8, show -(1 / 4) + 1 = (3 / 4 : ℝ) by norm_num, h0.self_of_nhds, ← h8, h6] at h9
      rw [hh1 h7, ← h9]
      push_cast
      simp
    · refine ⟨fun _ => ⟨-m, ?_⟩, fun h => ⟨1 - m, ?_⟩⟩
      · rw [hh2 h7 (by linarith), h6]
        push_cast
        ring
      · have h8 : t - m = 1 / 4 := by
          by_contra h8
          have h9 : 1 / 4 < t - m := lt_of_le_of_ne h7 (Ne.symm h8)
          exact h.not_gt (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))
        rw [hh2 h7 (by linarith), h8, h1.self_of_nhds]
        push_cast
        simp

section Turn

private theorem turnTowards_add_int_mul_pi (n : ℍ[ℝ]) (t : ℝ) (m : ℤ) :
    turnTowards n (t + m * Real.pi) = (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) • turnTowards n t := by
  rcases Int.even_or_odd m with h | h
  · simp [turnTowards, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, h.neg_one_zpow]
  · simp [turnTowards, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, h.neg_one_zpow]

private theorem turnTowards_eq_or (n : ℍ[ℝ]) {s t : ℝ} (h : ∃ m : ℤ, s = t + m) :
    turnTowards n (Real.pi * t) = turnTowards n (Real.pi * s) ∨
      turnTowards n (Real.pi * t) = -turnTowards n (Real.pi * s) := by
  obtain ⟨m, rfl⟩ := h
  rw [mul_add, mul_comm Real.pi m, turnTowards_add_int_mul_pi]
  rcases Int.units_eq_one_or ((-1) ^ m) with h | h <;> simp [h]

private theorem contMDiffAt_turnTowards {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : M → ℍ[ℝ]} {t : M → ℝ} {x : M} (hn : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ n x)
    (ht : ContMDiffAt I 𝓘(ℝ) ∞ t x) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => turnTowards (n x) (t x)) x :=
  ((Real.contDiff_cos.contDiffAt.comp_contMDiffAt ht).smul contMDiffAt_const).add
    ((Real.contDiff_sin.contDiffAt.comp_contMDiffAt ht).smul hn)

end Turn

namespace BandedSurface

open Canon.Band (step contDiff_step exists_step_eq)

variable (B : BandedSurface) (S : Set ℂ)

/-- Twisted imaginary functions of norm one on the piece. -/
theorem exists_direction : ∃ n : B.piece isPlaneFun_one k → ℍ[ℝ],
    ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧ IsTwisted pairTwist n ∧ ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1 := by
  have := IsLabelling.sigmaCompactSpace_opens (𝓘(ℝ, ℂ).prod (𝓡 2)) (B.region isPlaneFun_one k)
  have hA := B.isLabelling isPlaneFun_one k
  obtain ⟨n, hn, hn1, hn2⟩ := hA.rootData.exists_isTwisted (J := 𝓘(ℝ, ℂ).prod (𝓡 2)) fun i =>
    (hA.contMDiffOn i).comp_contMDiff contMDiff_subtype_val fun w => w.2
  let d := hA.rootData.toPiece SurfaceNeck.finrank_neck
    (IsLabelling.isLocalFrameOn_restrict (B.isLocalFrameOn isPlaneFun_one k) _)
  exact ⟨fun x => n (d.symm x), hn.comp d.symm.contMDiff, fun g x =>
    (congrArg n (RootData.toPiece_symm_smul g x)).trans (hn1 g _), fun x => hn2 _⟩

open Classical in
/-- The gauge transformation which turns from `1` to `-1` in the direction `n` across the sheets
with the given roots. -/
def sheetTurn (n : B.piece isPlaneFun_one k → ℍ[ℝ]) (x : B.piece isPlaneFun_one k) : ℍ[ℝ] :=
  if nearRoot k (B.base isPlaneFun_one k x).root ∈ S then
    turnTowards (n x) (Real.pi * step (B.time isPlaneFun_one k x)) else 1

variable {B S} {n : B.piece isPlaneFun_one k → ℍ[ℝ]}

theorem sheetTurn_eq_or {x : B.piece isPlaneFun_one k}
    (hx : 1 / 2 < |B.time isPlaneFun_one k x|) :
    B.sheetTurn S n x = 1 ∨ B.sheetTurn S n x = -1 := by
  rw [sheetTurn]
  split_ifs
  · obtain ⟨m, hm⟩ := exists_step_eq fun h => hx.not_ge (abs_le.2 h)
    have h := turnTowards_eq_or (n x) (s := 0) (t := m) ⟨-m, by simp⟩
    rwa [mul_zero, turnTowards_zero, ← hm] at h
  · exact Or.inl rfl

theorem norm_root_pow (x : B.piece isPlaneFun_one k) :
    ‖(B.base isPlaneFun_one k x).root ^ k‖ = 1 := by
  rw [RootSpace.root_pow, B.hole_one_apply]
  exact Circle.norm_coe _

theorem isSignedField_sheetTurn (hn : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hnq : IsTwisted pairTwist n) (hn1 : ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1) :
    IsSignedField (𝓡 4) pairTwist {x | (B.base isPlaneFun_one k x).root ^ k ≠ -1 ∨
      1 / 2 < |B.time isPlaneFun_one k x|} (B.sheetTurn S n) where
  norm_eq_one x := by
    rw [sheetTurn]
    split_ifs
    exacts [norm_turnTowards (hn1 x).1 (hn1 x).2 _, norm_one]
  smul g x := by
    left
    have hq : pairTwist g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
    have h1 : B.base isPlaneFun_one k (g • x) = B.base isPlaneFun_one k x :=
      IsLabelling.base_smul g x
    rw [sheetTurn, sheetTurn, h1, B.time_smul]
    split_ifs
    · rw [hnq g x, ← mul_turnTowards_mul hq]
    · rw [mul_one, mul_inv_cancel₀ hq]
  exists_contMDiffAt x hx := by
    rcases hx with hx | hx
    · have h1 : (B.base isPlaneFun_one k x).root ^ k ∈ Complex.slitPlane := by
        have h2 := Complex.normSq_eq_norm_sq ((B.base isPlaneFun_one k x).root ^ k)
        rw [norm_root_pow, Complex.normSq_apply] at h2
        rw [Complex.mem_slitPlane_iff]
        by_contra! h3
        rw [h3.2, mul_zero, add_zero, one_pow, mul_self_eq_one_iff] at h2
        exact hx (Complex.ext (by simpa using h2.resolve_left fun h => by linarith [h3.1])
          (by simp [h3.2]))
      have h2 := (RootSpace.continuous_root.comp
        (IsLabelling.contMDiff_base).continuous).continuousAt.eventually (eventually_nearRoot_eq h1)
      by_cases h3 : nearRoot k (B.base isPlaneFun_one k x).root ∈ S
      · refine ⟨fun x => turnTowards (n x)
          (Real.pi * step (B.time isPlaneFun_one k x)), ?_, ?_⟩
        · exact contMDiffAt_turnTowards (hn x)
            ((contDiff_const.mul contDiff_step).comp_contMDiff (B.contMDiff_time isPlaneFun_one) x)
        · filter_upwards [h2] with y hy
          exact Or.inl (if_pos (hy.symm ▸ h3))
      · refine ⟨1, contMDiffAt_const, ?_⟩
        filter_upwards [h2] with y hy
        exact Or.inl (if_neg (hy.symm ▸ h3))
    · refine ⟨1, contMDiffAt_const, ?_⟩
      filter_upwards [(isOpen_lt continuous_const
        (B.contMDiff_time isPlaneFun_one).continuous.abs).mem_nhds hx] with y hy
      exact sheetTurn_eq_or hy

/-- The part of the piece near the time `0` is compact. -/
theorem isCompact_abs_time_le {r : ℝ} (hr : r ≤ 4) : IsCompact {x : B.piece isPlaneFun_one k |
    |B.time isPlaneFun_one k x| ≤ r} := by
  have h1 (ζ : ℂ) (h : |planeTime ζ| ≤ r) : 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ ≤ 2 := by
    obtain ⟨h2, h3⟩ := abs_le.1 h
    unfold planeTime at h2 h3
    exact ⟨by nlinarith [norm_nonneg ζ], by nlinarith [norm_nonneg ζ]⟩
  have h2 : IsCompact (RootSpace.proj ⁻¹' ({ζ : ℂ | |planeTime ζ| ≤ r} ×ˢ univ) :
      Set (RootSpace k (B.hole isPlaneFun_one))) := by
    refine RootSpace.isCompact_preimage_proj (NeZero.ne k)
      (((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_le
        contDiff_planeTime.continuous.abs continuous_const) fun ζ hζ => ?_).prod isCompact_univ)
      fun p _ => ?_
    · simpa using (h1 ζ hζ).2
    · rw [B.hole_one_apply]
      exact Circle.coe_ne_zero _
  have h3 : {x : B.piece isPlaneFun_one k | |B.time isPlaneFun_one k x| ≤ r} =
      B.base isPlaneFun_one k ⁻¹' (RootSpace.proj ⁻¹' ({ζ : ℂ | |planeTime ζ| ≤ r} ×ˢ univ)) :=
    Set.ext fun x => (and_iff_left (mem_univ _)).symm
  rw [h3]
  refine IsLabelling.isCompact_preimage_base h2 fun p hp => ?_
  obtain ⟨h3, h4⟩ := h1 _ hp.1
  have h5 := Real.exp_one_gt_d9
  have h6 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos (by linarith)
  exact ⟨h6.trans h3, h4.trans_lt (by linarith)⟩

omit [NeZero k] in
/-- The step at a height. -/
theorem step_lt_half {s : ℝ} (hs : s < 0) : step s < 1 / 2 :=
  lt_of_le_of_ne ((Canon.Band.step_eq_half_iff.2 rfl).symm ▸
    Real.smoothTransition.monotone (by linarith)) fun h => hs.ne (Canon.Band.step_eq_half_iff.1 h)

/-- **The turn around a torus** in the piece: its sign is `-1` if exactly one of the two sheets
which meet there belongs to the set `S`. -/
theorem exists_isSignedTurn_sheetTurn (hn : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hnq : IsTwisted pairTwist n) (hn1 : ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1) {ξ : ℂ} (hξ : ξ ^ k = 1)
    {Ψ : (Fin 3 → ℝ) → B.piece isPlaneFun_one k}
    (hΨ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 4) ∞ Ψ)
    (hΨg : ∀ (g : Fin 2 → ℤˣ) x, Ψ (fun i => x i + halfShift g i) = g • Ψ x)
    (hΨ1 : ∀ x, Ψ (x + Pi.single 2 1) = Ψ x) {r : ℝ} (hr : 1 / 2 < r)
    (hroot : ∀ x, (B.base isPlaneFun_one k (Ψ x)).root = ξ * Complex.exp
      (2 * Real.pi * step (r * Real.cos (2 * Real.pi * x 2)) / k * Complex.I))
    (htime : ∀ x, B.time isPlaneFun_one k (Ψ x) = tubeTime (r * Real.sin (2 * Real.pi * x 2)))
    {σ : ℤˣ}
    (hσ : σ = 1 ↔ (ξ ∈ S ↔ ξ * Complex.exp (2 * Real.pi * Complex.I / k) ∈ S)) :
    ∃ u, IsSignedTurn σ u ∧
      ∀ x, B.sheetTurn S n (Ψ x) = u x ∨ B.sheetTurn S n (Ψ x) = -u x := by
  classical
  have hq1 (t : ℝ) (ht : 1 / 2 < t) : 1 / 2 < tubeTime t := by
    simpa only [tubeTime_eq_self (show |(1 / 2 : ℝ)| ≤ 3 by norm_num [abs_le])] using
      strictMono_tubeTime ht
  have hq0 (t : ℝ) (ht : t < -(1 / 2)) : tubeTime t < -(1 / 2) := by
    simpa only [tubeTime_eq_self (show |(-(1 / 2) : ℝ)| ≤ 3 by norm_num [abs_le])] using
      strictMono_tubeTime ht
  let g : ℝ → ℝ := fun t => step (tubeTime (r * Real.sin (2 * Real.pi * t)))
  have hs : Continuous fun t => r * Real.sin (2 * Real.pi * t) := by fun_prop
  have hg : ContDiff ℝ ∞ g := contDiff_step.comp (contDiff_tubeTime.comp (by fun_prop))
  have hgp : Periodic g 1 := fun t => by
    simp only [g]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hg1 : g =ᶠ[𝓝 (1 / 4)] 1 := by
    have h1 : r * Real.sin (2 * Real.pi * (1 / 4)) = r := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds (h1.symm ▸ hr))] with t ht
    exact Real.smoothTransition.one_of_one_le (by linarith [hq1 _ ht])
  have hg0 : g =ᶠ[𝓝 (3 / 4)] 0 := by
    have h1 : r * Real.sin (2 * Real.pi * (3 / 4)) = -r := by
      rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two, mul_neg, mul_one]
    have h2 : r * Real.sin (2 * Real.pi * (3 / 4)) < -(1 / 2) := by linarith
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds h2)] with t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hq0 _ ht])
  obtain ⟨l, hl, hl1, hl2⟩ := exists_stair hg hgp hg1 hg0
  set η := Complex.exp (2 * Real.pi * Complex.I / k)
  let a : ℤ := if ξ ∈ S then 1 else 0
  let b : ℤ := if ξ * η ∈ S then 1 else 0
  let v : ℝ → ℝ := fun t => a * l t + b * (g t - l t)
  have hv : ContDiff ℝ ∞ v :=
    (contDiff_const.mul hl).add (contDiff_const.mul (hg.sub hl))
  have hv1 (t : ℝ) : v (t + 1) = v t + (b - a : ℤ) := by
    simp only [v, hl1, hgp t]
    push_cast
    ring
  refine ⟨fun x => turnTowards (n (Ψ x)) (Real.pi * v (x 2)), ⟨?_, fun x => ?_, fun g x => ?_,
    fun x => ?_⟩, fun x => ?_⟩
  · exact contMDiff_iff_contDiff.1 fun x => contMDiffAt_turnTowards ((hn.comp hΨ) x)
      (contDiff_const.mul (hv.comp (contDiff_apply ℝ ℝ 2))).contMDiff.contMDiffAt
  · exact norm_turnTowards (hn1 _).1 (hn1 _).2 _
  · have hq : pairTwist g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
    have h2 : x 2 + halfShift g 2 = x 2 := add_zero _
    rw [hΨg, hnq g, ← mul_turnTowards_mul hq, inv_mul_cancel_right₀ hq]
    exact congrArg (fun t => pairTwist g * turnTowards (n (Ψ x)) (Real.pi * v t)) h2
  · have h2 : (x + Pi.single 2 1 : Fin 3 → ℝ) 2 = x 2 + 1 := by simp
    rw [hΨ1, h2, hv1, mul_add, mul_comm Real.pi ((b - a : ℤ) : ℝ), turnTowards_add_int_mul_pi]
    congr 2
    by_cases h3 : ξ ∈ S <;> by_cases h4 : ξ * η ∈ S <;> simp only [h3, h4] at hσ <;>
      simp only [a, b, h3, h4, if_true, if_false]
    · simpa using (hσ.2 trivial).symm
    · simpa using ((Int.units_eq_one_or σ).resolve_left fun h => by simpa using hσ.1 h).symm
    · simpa using ((Int.units_eq_one_or σ).resolve_left fun h => by simpa using hσ.1 h).symm
    · simpa using (hσ.2 trivial).symm
  · have h0 (t : ℝ) : 0 ≤ step t := Real.smoothTransition.nonneg _
    have h1 : step (B.time isPlaneFun_one k (Ψ x)) = g (x 2) :=
      congrArg step (htime x)
    rcases lt_trichotomy (Real.cos (2 * Real.pi * x 2)) 0 with h2 | h2 | h2
    · obtain ⟨m, hm⟩ := (hl2 (x 2)).1 h2.le
      have h3 := step_lt_half (mul_neg_of_pos_of_neg (by linarith : 0 < r) h2)
      rw [sheetTurn, h1, hroot, nearRoot_mul_exp hξ (abs_lt.2 ⟨by linarith [h0 (r *
        Real.cos (2 * Real.pi * x 2))], h3⟩)]
      split_ifs with h4
      · refine turnTowards_eq_or _ ⟨m - b * m, ?_⟩
        simp only [v, a, h4, if_true, hm]
        push_cast
        ring
      · rw [← turnTowards_zero (n (Ψ x)), ← mul_zero Real.pi]
        refine turnTowards_eq_or _ ⟨-(b * m), ?_⟩
        simp only [v, a, h4, if_false, hm]
        push_cast
        ring
    · have h3 : 1 / 2 < |B.time isPlaneFun_one k (Ψ x)| := by
        rw [htime]
        rcases Real.cos_eq_zero_iff_sin_eq.1 h2 with h4 | h4 <;> rw [h4]
        · exact (hq1 _ (by linarith)).trans_le (le_abs_self _)
        · exact (lt_neg.1 (hq0 _ (by linarith))).trans_le (neg_le_abs _)
      obtain ⟨m, hm⟩ := (hl2 (x 2)).1 h2.le
      obtain ⟨m', hm'⟩ := exists_step_eq fun h => h3.not_ge (abs_le.2 h)
      have h4 := turnTowards_eq_or (n (Ψ x)) (s := v (x 2)) (t := 0) ⟨a * (m' + m) - b * m, by
        simp only [v, hm, ← h1, hm']
        push_cast
        ring⟩
      rw [mul_zero, turnTowards_zero] at h4
      rcases sheetTurn_eq_or (S := S) (n := n) h3 with h5 | h5 <;> rw [h5]
      · exact h4
      · exact h4.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]
    · obtain ⟨m, hm⟩ := (hl2 (x 2)).2 h2.le
      have h3 := step_lt_half (neg_neg_of_pos (mul_pos (by linarith : 0 < r) h2))
      have h5 : (B.base isPlaneFun_one k (Ψ x)).root = ξ * η * Complex.exp (2 * Real.pi *
          (-step (-(r * Real.cos (2 * Real.pi * x 2))) : ℝ) / k * Complex.I) := by
        rw [hroot, mul_assoc ξ, show η = Complex.exp (2 * Real.pi * Complex.I / k) from rfl,
          ← Complex.exp_add, Canon.Band.step_neg]
        congr 2
        push_cast
        ring
      have h6 : (ξ * η) ^ k = 1 := by
        rw [mul_pow, hξ, one_mul, (Complex.isPrimitiveRoot_exp k (NeZero.ne k)).pow_eq_one]
      rw [sheetTurn, h1, h5, nearRoot_mul_exp h6 (abs_lt.2 ⟨by linarith, by linarith [h0 (-(r *
        Real.cos (2 * Real.pi * x 2)))]⟩)]
      split_ifs with h4
      · refine turnTowards_eq_or _ ⟨a * m - m, ?_⟩
        simp only [v, b, h4, if_true, hm]
        push_cast
        ring
      · rw [← turnTowards_zero (n (Ψ x)), ← mul_zero Real.pi]
        refine turnTowards_eq_or _ ⟨a * m, ?_⟩
        simp only [v, b, h4, if_false, hm]
        push_cast
        ring

end BandedSurface

end FurtherProofs.PropertyP
