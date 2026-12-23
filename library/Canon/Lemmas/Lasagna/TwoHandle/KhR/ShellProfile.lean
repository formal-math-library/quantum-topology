/-
The two-sphere made of a flat disc and a shell over the reversed cap.
-/
import Canon.Lasagna.Cable
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.TwoHandle.KhR.SphereChart
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The equation of the capped shell

The mirror image in the shell `1/2 ≤ ‖x‖ ≤ 1` of the cap seen backwards, together with the flat
disc of radius `1/2`, is the set of zeros in the closed ball of the hyperplane `x₂ = 0` of one
smooth function.  Seen from the point `eye`, this set is the boundary of a star-shaped domain.

## Main results

* `Lasagna.CapChart.image_shellPoint_eq`: the shell surface.
* `Lasagna.CapChart.fderiv_shellEq_pos`: the rays from `eye` cross the sphere outwards.
* `Lasagna.CapChart.eq_of_same_ray`, `Lasagna.CapChart.exists_on_ray`: each ray meets it once.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Knot

noncomputable section

namespace Lasagna.CapChart

/-- One less than the square of the radius of the level circle at the radius `r`. -/
def shellProfile (r : ℝ) : ℝ := capProfile (2 - 2 * r) - 1

/-- The equation of the capped shell in the hyperplane `x₂ = 0`. -/
def shellEq (y : E4) : ℝ := 2 * y 3 + (y 3 - ‖y‖) * shellProfile ‖y‖

/-- The capped shell: a two-sphere. -/
def cappedShell : Set E4 := {y | y 2 = 0 ∧ shellEq y = 0 ∧ ‖y‖ ≤ 1}

/-- The point from which the capped shell is star-shaped. -/
def eye : E4 := EuclideanSpace.single (3 : Fin 4) (-(3 / 10) : ℝ)

theorem shellProfile_of_le {r : ℝ} (hr : r ≤ 7 / 10) : shellProfile r = 0 := by
  rw [shellProfile, capProfile_of_ge (by linarith), sub_self]

theorem contDiff_shellProfile : ContDiff ℝ ∞ shellProfile :=
  (contDiff_capProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).sub
    contDiff_const

theorem monotone_capProfile : Monotone capProfile := by
  intro a b hab
  rcases le_or_gt (3 / 5) b with hb | hb
  · rw [capProfile_of_ge hb]
    rcases le_or_gt (3 / 5) a with ha | ha
    · rw [capProfile_of_ge ha]
    · have h0 := Real.smoothTransition.nonneg (20 * a - 11)
      have h1 := Real.smoothTransition.le_one (20 * a - 11)
      unfold capProfile
      nlinarith
  · have h1 := Real.smoothTransition.le_one (20 * a - 11)
    have hm := Real.smoothTransition.monotone (show 20 * a - 11 ≤ 20 * b - 11 by linarith)
    unfold capProfile
    nlinarith

theorem antitone_shellProfile : Antitone shellProfile := fun a b hab => by
  have := monotone_capProfile (show 2 - 2 * b ≤ 2 - 2 * a by linarith)
  unfold shellProfile
  linarith

theorem contDiffAt_shellEq (y : E4) : ContDiffAt ℝ ∞ shellEq y := by
  have h3 : ContDiff ℝ ∞ fun z : E4 => z 3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  rcases lt_or_ge ‖y‖ (7 / 10) with h | h
  · refine ((contDiff_const (c := (2 : ℝ))).mul h3).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with z hz
    simp [shellEq, shellProfile_of_le (le_of_lt hz)]
  · have hn : ContDiffAt ℝ ∞ (fun z : E4 => ‖z‖) y :=
      contDiffAt_norm ℝ (by intro h0; rw [h0, norm_zero] at h; linarith)
    exact (contDiff_const.mul h3).contDiffAt.add
      ((h3.contDiffAt.sub hn).mul (contDiff_shellProfile.contDiffAt.comp y hn))

theorem continuous_shellEq : Continuous shellEq :=
  continuous_iff_continuousAt.2 fun y => (contDiffAt_shellEq y).continuousAt

theorem abs_apply_le_norm (y : E4) (i : Fin 4) : |y i| ≤ ‖y‖ := by
  simpa using PiLp.norm_apply_le y i

/-- The equation is positive beyond the radius `3/4`. -/
theorem shellEq_pos {y : E4} (hy : 3 / 4 < ‖y‖) : 0 < shellEq y := by
  have h1 := abs_le.1 (abs_apply_le_norm y 3)
  have hq : shellProfile ‖y‖ < -1 := by
    have := capProfile_neg (show 2 - 2 * ‖y‖ < 1 / 2 by linarith)
    unfold shellProfile
    linarith
  unfold shellEq
  rcases eq_or_lt_of_le h1.1 with he | hlt
  · rw [← he]
    nlinarith [mul_pos (show (0 : ℝ) < ‖y‖ by linarith) (show 0 < -1 - shellProfile ‖y‖ by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (show 0 ≤ -1 - shellProfile ‖y‖ by linarith)]

theorem norm_le_of_mem {y : E4} (hy : y ∈ cappedShell) : ‖y‖ ≤ 3 / 4 := by
  by_contra h
  exact (shellEq_pos (not_le.1 h)).ne' hy.2.1

theorem shellEq_of_le {y : E4} (hy : ‖y‖ ≤ 7 / 10) : shellEq y = 2 * y 3 := by
  simp [shellEq, shellProfile_of_le hy]

/-- At radius at most `1/2` the capped shell is the flat disc. -/
theorem mem_cappedShell_of_le {y : E4} (hy : ‖y‖ ≤ 1 / 2) :
    y ∈ cappedShell ↔ y 2 = 0 ∧ y 3 = 0 := by
  rw [cappedShell, mem_ofPred_eq, shellEq_of_le (by linarith)]
  constructor
  · exact fun h => ⟨h.1, by linarith [h.2.1]⟩
  · exact fun h => ⟨h.1, by linarith [h.2], by linarith⟩

theorem isCompact_cappedShell : IsCompact cappedShell := by
  refine (isCompact_closedBall (0 : E4) 1).of_isClosed_subset ?_
    fun y hy => mem_closedBall_zero_iff.2 hy.2.2
  exact (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
    ((isClosed_eq continuous_shellEq continuous_const).inter
      (isClosed_le continuous_norm continuous_const))

/-- **The rays from the eye cross the capped shell outwards.** -/
theorem fderiv_shellEq_pos {y : E4} (hy : y ∈ cappedShell) :
    0 < fderiv ℝ shellEq y (y - eye) := by
  have hd : HasDerivAt (fun t : ℝ => shellEq (y + t • (y - eye)))
      (fderiv ℝ shellEq y (y - eye)) 0 := by
    have h := ((contDiffAt_shellEq y).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => y + t • (y - eye)) (y - eye) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - eye)).const_add y
    exact h.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hv3 : HasDerivAt (fun t : ℝ => (y + t • (y - eye)) 3) (y 3 + 3 / 10) 0 := by
    have h : (fun t : ℝ => (y + t • (y - eye)) 3) = fun t => y 3 + t * (y 3 + 3 / 10) := by
      funext t
      simp [eye]
    rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y 3 + 3 / 10)).const_add (y 3)
  rcases lt_or_ge ‖y‖ (7 / 10) with h | h
  · have h3 : y 3 = 0 := by
      have := hy.2.1
      rw [shellEq_of_le h.le] at this
      linarith
    have he : (fun t : ℝ => shellEq (y + t • (y - eye))) =ᶠ[𝓝 0]
        fun t => 2 * (y + t • (y - eye)) 3 := by
      have hc : Continuous fun t : ℝ => ‖y + t • (y - eye)‖ := by fun_prop
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show ‖y + (0 : ℝ) • (y - eye)‖ < 7 / 10 by simpa using h)] with t ht
      exact shellEq_of_le (le_of_lt ht)
    rw [hd.unique ((hv3.const_mul 2).congr_of_eventuallyEq he), h3]
    norm_num
  · set r := ‖y‖ with hr
    have hr0 : 0 < r := by linarith
    have hl : HasDerivAt (fun t : ℝ => y + t • (y - eye)) (y - eye) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - eye)).const_add y
    have hin : inner ℝ y (y - eye) = r ^ 2 + 3 / 10 * y 3 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hr]
      simp [eye, EuclideanSpace.inner_single_right]
    have hn : HasDerivAt (fun t : ℝ => ‖y + t • (y - eye)‖) ((r ^ 2 + 3 / 10 * y 3) / r) 0 := by
      have h2 := (hl.norm_sq).sqrt (by simpa using norm_pos_iff.1 hr0)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (Real.sqrt_sq (norm_nonneg _)).symm)
      simp only [zero_smul, add_zero]
      rw [hin, Real.sqrt_sq (norm_nonneg _), ← hr]
      field_simp
    have hq : HasDerivAt shellProfile (deriv shellProfile r) r :=
      (contDiff_shellProfile.differentiable (by simp) r).hasDerivAt
    have hG : HasDerivAt (fun t : ℝ => shellEq (y + t • (y - eye)))
        (2 * (y 3 + 3 / 10) + ((y 3 + 3 / 10 - (r ^ 2 + 3 / 10 * y 3) / r) * shellProfile r +
          (y 3 - r) * (deriv shellProfile r * ((r ^ 2 + 3 / 10 * y 3) / r)))) 0 := by
      have hp : HasDerivAt (fun t : ℝ => shellProfile ‖y + t • (y - eye)‖)
          (deriv shellProfile r * ((r ^ 2 + 3 / 10 * y 3) / r)) 0 :=
        hq.comp_of_eq (0 : ℝ) hn (by simp [← hr])
      simpa [shellEq, ← hr] using (hv3.const_mul 2).fun_add ((hv3.fun_sub hn).fun_mul hp)
    rw [hd.unique hG]
    have hzero : 2 * y 3 + (y 3 - r) * shellProfile r = 0 := hy.2.1
    have hle := abs_le.1 (abs_apply_le_norm y 3)
    rw [← hr] at hle
    have hr1 : r ≤ 3 / 4 := norm_le_of_mem hy
    have hq1 : -1 ≤ shellProfile r := by
      rcases eq_or_lt_of_le hr1 with he | hlt
      · rw [he, shellProfile, show 2 - 2 * (3 / 4 : ℝ) = 1 / 2 by norm_num,
          capProfile_of_le (by norm_num)]
        norm_num
      · have := capProfile_pos (show 1 / 2 < 2 - 2 * r by linarith)
        unfold shellProfile
        linarith
    have hrdot : 0 < (r ^ 2 + 3 / 10 * y 3) / r := div_pos (by nlinarith) hr0
    have hdq : deriv shellProfile r ≤ 0 := antitone_shellProfile.deriv_nonpos
    have e1 : 2 * (y 3 + 3 / 10) +
        (y 3 + 3 / 10 - (r ^ 2 + 3 / 10 * y 3) / r) * shellProfile r =
        3 / 10 * ((2 + shellProfile r) - shellProfile r * (y 3 / r)) := by
      have : (r ^ 2 + 3 / 10 * y 3) / r = r + 3 / 10 * (y 3 / r) := by field_simp
      rw [this]
      linear_combination hzero
    have hu : y 3 / r * (2 + shellProfile r) = shellProfile r := by
      field_simp
      linear_combination hzero
    have h2q : 0 < 2 + shellProfile r := by linarith
    have e2 : (2 + shellProfile r) - shellProfile r * (y 3 / r) =
        4 * (1 + shellProfile r) / (2 + shellProfile r) := by
      rw [eq_div_iff h2q.ne']
      linear_combination (-shellProfile r) * hu
    rcases eq_or_lt_of_le hq1 with hq' | hq'
    · have hneg : deriv shellProfile r < 0 := by
        have hr34 : r = 3 / 4 := by
          by_contra hne
          have := capProfile_pos (show 1 / 2 < 2 - 2 * r by
            linarith [lt_of_le_of_ne hr1 hne])
          unfold shellProfile at hq'
          linarith
        have he : shellProfile =ᶠ[𝓝 r] fun s => 4 * ((2 - 2 * s) - 1 / 2) - 1 := by
          filter_upwards [Ioi_mem_nhds (show (29 / 40 : ℝ) < r by rw [hr34]; norm_num)] with s hs
          have := Set.mem_Ioi.1 hs
          rw [shellProfile, capProfile_of_le (by linarith)]
        rw [he.deriv_eq]
        have : HasDerivAt (fun s : ℝ => 4 * ((2 - 2 * s) - 1 / 2) - 1) (4 * (-2)) r := by
          exact (((((hasDerivAt_id r).const_mul 2).const_sub 2).sub_const (1 / 2)
            |>.const_mul 4).sub_const 1).congr_deriv (by ring)
        rw [this.deriv]
        norm_num
      have h30 : y 3 = -r := by
        rw [← hq'] at hzero
        linarith
      have e3 : (2 + shellProfile r) - shellProfile r * (y 3 / r) = 0 := by
        rw [e2, ← hq']
        norm_num
      rw [← add_assoc, e1, e3, h30]
      rw [h30] at hrdot
      nlinarith [mul_pos (mul_pos hr0 hrdot) (neg_pos.2 hneg)]
    · have hpos : 0 < (2 + shellProfile r) - shellProfile r * (y 3 / r) := by
        rw [e2]
        exact div_pos (by linarith) h2q
      rw [← add_assoc, e1]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle.2) hrdot.le) (neg_nonneg.2 hdq)]

theorem eye_notMem : eye ∉ cappedShell := fun h => by
  have he : ‖eye‖ ≤ 1 / 2 := by
    rw [eye, PiLp.norm_single]
    norm_num
  have := ((mem_cappedShell_of_le he).1 h).2
  simp [eye] at this

/-- A function cannot vanish twice if it grows at each of its zeros. -/
theorem eq_of_zeros {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (ha : g a = 0) (hb : g b = 0)
    (hd : ∀ t ∈ Icc a b, g t = 0 → HasDerivAt g (g' t) t ∧ 0 < g' t) : a = b := by
  by_contra hne
  have hlt : a < b := lt_of_le_of_ne hab hne
  have right : ∀ᶠ t in 𝓝[>] a, 0 < g t := by
    obtain ⟨hda, hpos⟩ := hd a ⟨le_rfl, hab⟩ ha
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hda).mono_left (nhdsGT_le_nhdsNE a)).eventually
      (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht hat
    rw [slope_def_field, ha, sub_zero] at ht
    exact (div_pos_iff_of_pos_right (sub_pos.2 hat)).1 ht
  obtain ⟨a', hga', ha'⟩ := (right.and (Ioo_mem_nhdsGT hlt)).exists
  let Z : Set ℝ := Icc a' b ∩ g ⁻¹' Iic 0
  have hsub : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left ha'.1.le
  have hZc : IsClosed Z := (hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZne : Z.Nonempty := ⟨b, ⟨ha'.2.le, le_rfl⟩, hb.le⟩
  have hbd : BddBelow Z := ⟨a', fun t ht => ht.1.1⟩
  obtain ⟨⟨hz1, hz2⟩, hz0⟩ := hZc.csInf_mem hZne hbd
  set z := sInf Z
  have hgz : g z = 0 := by
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hz1
      (hg.mono (Icc_subset_Icc ha'.1.le hz2)) ⟨hz0, hga'.le⟩
    have e : z = w := le_antisymm (csInf_le hbd ⟨⟨hw.1, hw.2.trans hz2⟩, hw0.le⟩) hw.2
    rwa [e]
  have hzne : a' < z := lt_of_le_of_ne hz1 fun h => by
    rw [← h] at hgz
    linarith
  obtain ⟨hdz, hpos⟩ := hd z (hsub ⟨hz1, hz2⟩) hgz
  obtain ⟨t, ht, htI⟩ := ((((hasDerivAt_iff_tendsto_slope.1 hdz).mono_left
    (nhdsLT_le_nhdsNE z)).eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT hzne)).exists
  rw [slope_def_field, hgz, sub_zero] at ht
  have hgt : g t ≤ 0 := by
    by_contra hc
    nlinarith [div_neg_of_pos_of_neg (not_le.1 hc) (sub_neg.2 htI.2)]
  exact (not_le.2 htI.2) (csInf_le hbd ⟨⟨htI.1.le, htI.2.le.trans hz2⟩, hgt⟩)

/-- Two points of the capped shell on one ray from the eye are equal. -/
theorem eq_of_same_ray {y y' : E4} (hy : y ∈ cappedShell) (hy' : y' ∈ cappedShell) {l : ℝ}
    (hl : 0 < l) (h : y' - eye = l • (y - eye)) : y' = y := by
  suffices l = 1 by
    rw [this, one_smul] at h
    exact sub_left_inj.1 h
  let f : ℝ → E4 := fun t => eye + t • (y - eye)
  have hfl : f l = y' := by simp [f, ← h]
  have hf1 : f 1 = y := by simp [f]
  have hconv : ∀ t, t ∈ uIcc 1 l → 0 < t ∧ ‖f t‖ ≤ 1 ∧ f t 2 = 0 := by
    intro t ht
    refine ⟨(lt_min one_pos hl).trans_le ht.1, ?_, ?_⟩
    · obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := (segment_eq_uIcc (1 : ℝ) l).symm ▸ ht
      have he : f (α • (1 : ℝ) + β • l) = α • f 1 + β • f l := by
        obtain rfl : β = 1 - α := eq_sub_of_add_eq' hαβ
        simp only [f, smul_eq_mul]
        module
      rw [he, hf1, hfl]
      refine mem_closedBall_zero_iff.1 (convex_closedBall (0 : E4) 1 ?_ ?_ hα hβ hαβ)
      exacts [mem_closedBall_zero_iff.2 hy.2.2, mem_closedBall_zero_iff.2 hy'.2.2]
    · simp [f, eye, hy.1]
  have hmem : ∀ t, t ∈ uIcc 1 l → shellEq (f t) = 0 → f t ∈ cappedShell := fun t ht h0 =>
    ⟨(hconv t ht).2.2, h0, (hconv t ht).2.1⟩
  have hder : ∀ t ∈ uIcc 1 l, shellEq (f t) = 0 →
      HasDerivAt (shellEq ∘ f) (fderiv ℝ shellEq (f t) (y - eye)) t ∧
        0 < fderiv ℝ shellEq (f t) (y - eye) := by
    intro t ht h0
    constructor
    · have hlin : HasDerivAt f (y - eye) t :=
        (((hasDerivAt_id t).smul_const (y - eye)).const_add eye).congr_deriv (one_smul _ _)
      exact ((contDiffAt_shellEq _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hlin
    · have h := fderiv_shellEq_pos (hmem t ht h0)
      simp only [f, add_sub_cancel_left, map_smul, smul_eq_mul] at h
      exact (pos_iff_pos_of_mul_pos h).1 (hconv t ht).1
  have hc : Continuous (shellEq ∘ f) := continuous_shellEq.comp (by fun_prop)
  rcases le_total 1 l with h1 | h1
  · exact (eq_of_zeros h1 hc.continuousOn (by simp [hf1, hy.2.1]) (by simp [hfl, hy'.2.1])
      (g' := fun t => fderiv ℝ shellEq (f t) (y - eye))
      fun t ht => hder t (by rwa [uIcc_of_le h1])).symm
  · exact eq_of_zeros h1 hc.continuousOn (by simp [hfl, hy'.2.1]) (by simp [hf1, hy.2.1])
      (g' := fun t => fderiv ℝ shellEq (f t) (y - eye))
      fun t ht => hder t (by rwa [uIcc_of_ge h1])

/-- Every ray from the eye in the hyperplane meets the capped shell. -/
theorem exists_on_ray {d : E4} (hd : d ≠ 0) (hd2 : d 2 = 0) :
    ∃ l : ℝ, 0 < l ∧ eye + l • d ∈ cappedShell := by
  have he : ‖eye‖ = 3 / 10 := by
    rw [eye, PiLp.norm_single]
    norm_num
  let f : ℝ → E4 := fun t => eye + t • d
  have hfc : Continuous f := by fun_prop
  obtain ⟨T, hT, hTn⟩ : ∃ T ∈ Icc (0 : ℝ) (2 / ‖d‖), ‖f T‖ = 7 / 8 := by
    have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
    refine intermediate_value_Icc (by positivity) hfc.norm.continuousOn ⟨?_, ?_⟩
    · simp [f, he]
      norm_num
    · have h := norm_sub_norm_le ((2 / ‖d‖) • d) (-eye)
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hd0.ne', add_comm] at h
      simp only [f]
      linarith
  have h0 : shellEq (f 0) < 0 := by
    have : f 0 = eye := by simp [f]
    rw [this, shellEq_of_le (by rw [he]; norm_num)]
    simp [eye]
  have h1 : 0 < shellEq (f T) := shellEq_pos (by rw [hTn]; norm_num)
  obtain ⟨l, hl, hl0⟩ := intermediate_value_Icc hT.1 (continuous_shellEq.comp hfc).continuousOn
    ⟨h0.le, h1.le⟩
  have hlpos : 0 < l := lt_of_le_of_ne hl.1 fun h => by
    rw [← h] at hl0
    exact h0.ne hl0
  refine ⟨l, hlpos, by simp [eye, hd2], hl0, ?_⟩
  have hball := convex_closedBall (0 : E4) 1 (x := f 0) (y := f T)
    (mem_closedBall_zero_iff.2 (by simp [f, he]; norm_num))
    (mem_closedBall_zero_iff.2 (by rw [hTn]; norm_num))
  have hT0 : 0 < T := hlpos.trans_le hl.2
  refine mem_closedBall_zero_iff.1 ?_
  have := hball (a := 1 - l / T) (b := l / T) (by rw [sub_nonneg, div_le_one hT0]; exact hl.2)
    (by positivity) (by ring)
  convert this using 1
  simp only [f, zero_smul, add_zero, smul_add, smul_smul, div_mul_cancel₀ _ hT0.ne']
  rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul]

/-- At radius at least `1/2` the capped shell is the mirrored shell of the cap seen backwards. -/
theorem image_shellPoint_eq :
    shellPoint '' (timeFlip '' capCobordism.surface) =
      cappedShell ∩ {y | 1 / 2 ≤ ‖y‖} := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨x, t⟩, ⟨⟨hx2, hxp⟩, ht0, ht1⟩, rfl⟩, rfl⟩
    rw [timeFlip_apply]
    simp only at hx2 hxp ht0 ht1 ⊢
    set r := (1 + (1 - t)) / 2 with hr
    have hr0 : 0 ≤ r := by linarith
    have hn : ‖mirrorMap x‖ ^ 2 = capProfile t := by
      rw [norm_sq_eq_sum_three, mirrorMap_apply]
      simp [hx2, ← hxp]
    have hp : 0 ≤ capProfile t := by rw [← hxp]; positivity
    have hnorm : ‖shellPoint (x, 1 - t)‖ = r := by
      rw [shellPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
        mem_sphere_zero_iff_norm.1 (stereoInv _).2, mul_one]
    have h2 : shellPoint (x, 1 - t) 2 = 0 := by
      simp [shellPoint, stereoInv_apply, mirrorMap_apply, hx2]
    have h3 : shellPoint (x, 1 - t) 3 = r * ((capProfile t - 1) / (capProfile t + 1)) := by
      simp [shellPoint, stereoInv_apply, hn, hr]
    refine ⟨⟨h2, ?_, hnorm.le.trans (by linarith)⟩, ?_⟩
    · rw [shellEq, hnorm, h3, shellProfile, show 2 - 2 * r = t by linarith]
      field_simp
      ring
    · show 1 / 2 ≤ ‖_‖
      rw [hnorm]
      linarith
  · rintro ⟨hy, hy1⟩
    obtain ⟨h2, h0, h1⟩ := hy
    have hy1 : 1 / 2 ≤ ‖y‖ := hy1
    have hle : ‖y‖ ≤ 3 / 4 := norm_le_of_mem ⟨h2, h0, h1⟩
    set r := ‖y‖ with hr
    set q := capProfile (2 - 2 * r) with hq
    have hq0 : 0 ≤ q := by
      rcases eq_or_lt_of_le hle with he | hlt
      · rw [hq, he, capProfile_of_le (by norm_num)]
        norm_num
      · exact (capProfile_pos (by linarith)).le
    have hy3 : y 3 = r * ((q - 1) / (q + 1)) := by
      rw [shellEq, ← hr, shellProfile, ← hq] at h0
      field_simp
      linarith
    have hsum : y 0 ^ 2 + y 1 ^ 2 = r ^ 2 * (4 * q / (q + 1) ^ 2) := by
      have h := norm_sq_eq_sum_four y
      rw [← hr, h2, hy3] at h
      field_simp at h ⊢
      linarith
    have hr0 : 0 < r := by linarith
    let x : EuclideanSpace ℝ (Fin 3) := !₂[y 0 * (q + 1) / (2 * r), y 1 * (q + 1) / (2 * r), 0]
    have hx : x 0 ^ 2 + x 1 ^ 2 = q := by
      simp only [x]
      simp
      field_simp at hsum ⊢
      linarith
    refine ⟨(x, 2 * r - 1), ⟨(x, 2 - 2 * r), ⟨⟨by simp [x], hx⟩, by linarith, by linarith⟩,
      by rw [timeFlip_apply]; exact Prod.ext rfl (by ring)⟩, ?_⟩
    have hn : ‖mirrorMap x‖ ^ 2 = q := by
      rw [norm_sq_eq_sum_three, mirrorMap_apply, ← hx]
      simp [x]
    rw [shellPoint, stereoInv_apply, show (1 + (2 * r - 1)) / 2 = r by ring, hn]
    ext i
    fin_cases i <;> simp [mirrorMap_apply, x, h2, hy3] <;> field_simp

end Lasagna.CapChart

end
