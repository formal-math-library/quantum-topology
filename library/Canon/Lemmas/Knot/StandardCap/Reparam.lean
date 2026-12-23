/-
Changes of parameter of a knot along a straight segment.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Knot.Reparam
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Straightening the parameter of a knot along a segment

A knot that runs along a segment of the `y`-axis can be reparametrised so that, on the segment,
the parameter `s` is the angle with `y = tan (s / 2)`.  This is the first step in bringing a knot
to a position in which half of it is half of the unit circle.

The change of parameter is a lift of a diffeomorphism of the circle.  It is found as the inverse
of a primitive of a positive periodic density which equals the derivative of the angle on the
segment and a constant away from it, the constant being chosen so that the integral of the density
over a period is `2π`.

## Main results

* `Knot.StandardCap.exists_reparam`: a function that is increasing on an interval shorter than a
  period is inverted, on a smaller interval, by a lift of a diffeomorphism of the circle.
* `Knot.StandardCap.exists_isotopic_tanSegment`: the reparametrisation of a knot along a segment
  of the `y`-axis.
-/

open Set
open scoped ContDiff

namespace Knot

namespace StandardCap

/-- A smooth `2π`-periodic cutoff: it is `1` where `|t - m| ≤ w'` and `0` where
`w ≤ t - m ≤ 2π - w`, for `0 ≤ w' < w ≤ π`. -/
noncomputable def cutoff (m w w' t : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos (t - m) - Real.cos w) / (Real.cos w' - Real.cos w))

/-- The cutoff is smooth. -/
theorem contDiff_cutoff (m w w' : ℝ) : ContDiff ℝ ∞ (cutoff m w w') := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)

/-- The cutoff has period `2π`. -/
theorem periodic_cutoff (m w w' : ℝ) : Function.Periodic (cutoff m w w') (2 * Real.pi) := by
  intro t
  unfold cutoff
  rw [show t + 2 * Real.pi - m = t - m + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- The cutoff is non-negative. -/
theorem cutoff_nonneg (m w w' t : ℝ) : 0 ≤ cutoff m w w' t := Real.smoothTransition.nonneg _

/-- The cutoff is at most `1`. -/
theorem cutoff_le_one (m w w' t : ℝ) : cutoff m w w' t ≤ 1 := Real.smoothTransition.le_one _

/-- The cutoff is `1` within distance `w'` of `m`. -/
theorem cutoff_eq_one {m w w' t : ℝ} (hw' : 0 ≤ w') (hw : w' < w) (hwπ : w ≤ Real.pi)
    (ht : |t - m| ≤ w') : cutoff m w w' t = 1 := by
  have h1 : Real.cos w < Real.cos w' := Real.cos_lt_cos_of_nonneg_of_le_pi hw' hwπ hw
  have h2 : Real.cos w' ≤ Real.cos (t - m) := by
    rw [← Real.cos_abs (t - m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ht
  unfold cutoff
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The cutoff vanishes from `m + w` to `m + 2π - w`. -/
theorem cutoff_eq_zero {m w w' t : ℝ} (hw' : 0 ≤ w') (hw : w' < w) (hwπ : w ≤ Real.pi)
    (ht : w ≤ t - m) (ht' : t - m ≤ 2 * Real.pi - w) : cutoff m w w' t = 0 := by
  have h1 : Real.cos w < Real.cos w' := Real.cos_lt_cos_of_nonneg_of_le_pi hw' hwπ hw
  have h2 : Real.cos (t - m) ≤ Real.cos w := by
    rcases le_total (t - m) Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h ht
    · rw [← Real.cos_two_pi_sub (t - m)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  unfold cutoff
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)


/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro t
  have h : (fun s => f (s + c)) = f := funext hf
  rw [← deriv_comp_add_const, h]

/-- **Extension of a local change of parameter of the circle.**  Let `θ` be a smooth `2π`-periodic
function whose derivative is positive on an interval `[a, b]` shorter than `2π`, on which `θ`
increases by less than `2π`.  For `a < a' < b' < b` there is a lift `φ` of an
orientation-preserving diffeomorphism of the circle (smooth, with positive derivative,
commuting with the translation by `2π`) which inverts `θ` on `[θ a', θ b']`. -/
theorem exists_reparam {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hper : Function.Periodic θ (2 * Real.pi)) {a b a' b' : ℝ} (hab : b - a < 2 * Real.pi)
    (ha' : a < a') (hab' : a' < b') (hb' : b' < b) (hpos : ∀ t ∈ Icc a b, 0 < deriv θ t)
    (hrange : θ b - θ a < 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      ∀ s ∈ Icc (θ a') (θ b'), φ s ∈ Icc a' b' ∧ θ (φ s) = s := by
  have hπ := Real.pi_pos
  -- the cutoff
  set m : ℝ := (a + b) / 2 with hm
  set w : ℝ := (b - a) / 2 with hw
  set w' : ℝ := max (m - a') (b' - m) with hw'
  have hw'0 : 0 ≤ w' := by
    rcases le_total a' m with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hw'w : w' < w := max_lt (by rw [hm, hw]; linarith) (by rw [hm, hw]; linarith)
  have hwπ : w ≤ Real.pi := by rw [hw]; linarith
  set χ : ℝ → ℝ := cutoff m w w' with hχdef
  have hχ : ContDiff ℝ ∞ χ := contDiff_cutoff m w w'
  have hχper : Function.Periodic χ (2 * Real.pi) := periodic_cutoff m w w'
  have hχ0 : ∀ t, 0 ≤ χ t := cutoff_nonneg m w w'
  have hχ1 : ∀ t, χ t ≤ 1 := cutoff_le_one m w w'
  have hχone : ∀ t ∈ Icc a' b', χ t = 1 := by
    intro t ht
    refine cutoff_eq_one hw'0 hw'w hwπ (abs_le.2 ⟨?_, ?_⟩)
    · have := le_max_left (m - a') (b' - m)
      linarith [ht.1]
    · have := le_max_right (m - a') (b' - m)
      linarith [ht.2]
  have hχzero : ∀ t ∈ Icc b (a + 2 * Real.pi), χ t = 0 := by
    intro t ht
    refine cutoff_eq_zero hw'0 hw'w hwπ ?_ ?_
    · rw [hm, hw]; linarith [ht.1]
    · rw [hm, hw]; linarith [ht.2]
  -- the derivative of `θ`
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have hθ'per : Function.Periodic (deriv θ) (2 * Real.pi) := periodic_deriv hper
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcχ : Continuous χ := hχ.continuous
  have hcθ' : Continuous (deriv θ) := hθ'.continuous
  have hab0 : a ≤ b := by linarith
  have hb2 : b ≤ a + 2 * Real.pi := by linarith
  -- the two integrals over a period
  have hI₂ : 0 < ∫ x in a..a + 2 * Real.pi, (1 - χ x) := by
    have hc : Continuous fun x => 1 - χ x := continuous_const.sub hcχ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
      (hc.intervalIntegrable b (a + 2 * Real.pi))]
    have h1 : 0 ≤ ∫ x in a..b, (1 - χ x) :=
      intervalIntegral.integral_nonneg hab0 fun u _ => by linarith [hχ1 u]
    have h2 : ∫ x in b..a + 2 * Real.pi, (1 - χ x) = a + 2 * Real.pi - b := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro x hx
        rw [uIcc_of_le hb2] at hx
        simp [hχzero x hx]
    linarith
  have hI₁ : ∫ x in a..a + 2 * Real.pi, χ x * deriv θ x < 2 * Real.pi := by
    have hc : Continuous fun x => χ x * deriv θ x := hcχ.mul hcθ'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
      (hc.intervalIntegrable b (a + 2 * Real.pi))]
    have h1 : ∫ x in a..b, χ x * deriv θ x ≤ ∫ x in a..b, deriv θ x := by
      refine intervalIntegral.integral_mono_on hab0 (hc.intervalIntegrable a b)
        (hcθ'.intervalIntegrable a b) fun x hx => ?_
      have := hpos x hx
      nlinarith [hχ1 x]
    have h2 : ∫ x in a..b, deriv θ x = θ b - θ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hθd x)
        (hcθ'.intervalIntegrable a b)
    have h3 : ∫ x in b..a + 2 * Real.pi, χ x * deriv θ x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        rw [uIcc_of_le hb2] at hx
        simp [hχzero x hx]
    linarith
  set I₁ : ℝ := ∫ x in a..a + 2 * Real.pi, χ x * deriv θ x with hI₁def
  set I₂ : ℝ := ∫ x in a..a + 2 * Real.pi, (1 - χ x) with hI₂def
  -- the density of the change of parameter
  set c : ℝ := (2 * Real.pi - I₁) / I₂ with hc
  have hcpos : 0 < c := div_pos (by linarith) hI₂
  set g : ℝ → ℝ := fun t => χ t * deriv θ t + (1 - χ t) * c with hg
  have hgsmooth : ContDiff ℝ ∞ g := (hχ.mul hθ').add ((contDiff_const.sub hχ).mul contDiff_const)
  have hgcont : Continuous g := hgsmooth.continuous
  have hgper : Function.Periodic g (2 * Real.pi) := by
    intro t
    simp only [hg, hχper t, hθ'per t]
  have hgint : ∫ x in a..a + 2 * Real.pi, g x = 2 * Real.pi := by
    have h1 : ∫ x in a..a + 2 * Real.pi, g x = I₁ + I₂ * c := by
      rw [hI₁def, hI₂def, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add]
      · exact (hcχ.mul hcθ').intervalIntegrable _ _
      · exact ((continuous_const.sub hcχ).mul continuous_const).intervalIntegrable _ _
    rw [h1, hc, mul_div_cancel₀ _ hI₂.ne']
    ring
  have hgpos : ∀ t, 0 < g t := by
    intro t
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t a
    have hper' : g (t + n • (2 * Real.pi)) = g t := by
      rw [zsmul_eq_mul]
      exact (hgper.int_mul n) t
    rw [← hper']
    set s := t + n • (2 * Real.pi)
    rcases le_or_gt s b with hs | hs
    · have hp := hpos s ⟨hn.1, hs⟩
      have h0 := hχ0 s
      have h1 := hχ1 s
      simp only [hg]
      rcases le_or_gt (χ s) (1 / 2) with hh | hh
      · have r1 : 0 ≤ χ s * deriv θ s := mul_nonneg h0 hp.le
        have r2 : 0 < (1 - χ s) * c := mul_pos (by linarith) hcpos
        linarith
      · have r1 : 0 < χ s * deriv θ s := mul_pos (by linarith) hp
        have r2 : 0 ≤ (1 - χ s) * c := mul_nonneg (by linarith) hcpos.le
        linarith
    · simp only [hg, hχzero s ⟨hs.le, hn.2.le⟩]
      simpa using hcpos
  -- its primitive
  set Θ : ℝ → ℝ := fun t => θ a' + ∫ x in a'..t, g x with hΘ
  have hΘd : ∀ t, HasDerivAt Θ (g t) t := fun t =>
    ((hgcont.integral_hasStrictDerivAt a' t).hasDerivAt).const_add (θ a')
  have hΘderiv : deriv Θ = g := funext fun t => (hΘd t).deriv
  have hΘsmooth : ContDiff ℝ ∞ Θ := by
    rw [contDiff_infty_iff_deriv, hΘderiv]
    exact ⟨fun t => (hΘd t).differentiableAt, hgsmooth⟩
  have hΘpos : ∀ t, 0 < deriv Θ t := fun t => by rw [hΘderiv]; exact hgpos t
  have hΘper : ∀ t, Θ (t + 2 * Real.pi) = Θ t + 2 * Real.pi := by
    intro t
    have h1 : (∫ x in a'..t + 2 * Real.pi, g x) - ∫ x in a'..t, g x =
        ∫ x in t..t + 2 * Real.pi, g x :=
      intervalIntegral.integral_interval_sub_left (hgcont.intervalIntegrable _ _)
        (hgcont.intervalIntegrable _ _)
    have h2 : ∫ x in t..t + 2 * Real.pi, g x = 2 * Real.pi := by
      rw [hgper.intervalIntegral_add_eq t a, hgint]
    simp only [hΘ]
    linarith
  have hΘeq : ∀ t ∈ Icc a' b', Θ t = θ t := by
    intro t ht
    have h1 : ∫ x in a'..t, g x = ∫ x in a'..t, deriv θ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ht.1] at hx
      simp [hg, hχone x ⟨hx.1, hx.2.trans ht.2⟩]
    have h2 : ∫ x in a'..t, deriv θ x = θ t - θ a' :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hθd x)
        (hcθ'.intervalIntegrable _ _)
    simp only [hΘ]
    linarith
  have hΘmono : StrictMono Θ := strictMono_of_deriv_pos hΘpos
  have hΘint : ∀ (t : ℝ) (k : ℤ), Θ (t + k * (2 * Real.pi)) = Θ t + k * (2 * Real.pi) :=
    Link.add_int_mul_two_pi_of_add_two_pi hΘper
  have hsurj : Function.Surjective Θ := by
    refine hΘsmooth.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_atTop.2 fun y => ?_
      obtain ⟨k, hk⟩ := exists_int_gt ((y - Θ 0) / (2 * Real.pi))
      refine ⟨0 + k * (2 * Real.pi), fun x hx => ?_⟩
      have h1 := hΘint 0 k
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hk
      have h3 := hΘmono.monotone hx
      linarith
    · refine Filter.tendsto_atBot_atBot.2 fun y => ?_
      obtain ⟨k, hk⟩ := exists_int_lt ((y - Θ 0) / (2 * Real.pi))
      refine ⟨0 + k * (2 * Real.pi), fun x hx => ?_⟩
      have h1 := hΘint 0 k
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hk
      have h3 := hΘmono.monotone hx
      linarith
  -- the inverse
  have hinv : ∀ s, Θ (Function.invFun Θ s) = s := fun s =>
    MonotoneInterpolation.apply_invFun (hsurj s)
  refine ⟨Function.invFun Θ, ?_, fun s => ?_, fun s => ?_, fun s hs => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    exact fun s => MonotoneInterpolation.contDiffAt_invFun hΘsmooth hΘpos (hsurj s)
  · exact MonotoneInterpolation.deriv_invFun_pos hΘsmooth hΘpos (hsurj s)
  · apply hΘmono.injective
    rw [hΘper, hinv, hinv]
  · have h1 : a' ≤ Function.invFun Θ s := by
      by_contra h
      have := hΘmono (not_le.1 h)
      rw [hinv, hΘeq a' ⟨le_rfl, hab'.le⟩] at this
      linarith [hs.1]
    have h2 : Function.invFun Θ s ≤ b' := by
      by_contra h
      have := hΘmono (not_le.1 h)
      rw [hinv, hΘeq b' ⟨hab'.le, le_rfl⟩] at this
      linarith [hs.2]
    exact ⟨⟨h1, h2⟩, by rw [← hΘeq _ ⟨h1, h2⟩, hinv]⟩


open scoped Manifold

/-- **Straightening the parameter along a segment, with the same image.**  Let `k` be a knot in
`ℝ³` which, for the parameters in `[a, b]`, runs along the `y`-axis with increasing `y`, from
below `-1` to above `1`, and whose remaining part (parameters in `(b, a + 2π)`) lies outside the
closed unit ball.  Then a change of parameter turns `k` into an isotopic knot `k'` with the same
image, with `k' s = (0, tan (s / 2), 0)` for `|s| ≤ π / 2 + ε` and with `k' s` outside the closed
unit ball for `π / 2 < s < 3π / 2`. -/
theorem exists_isotopic_tanSegment_carrier
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hab0 : a < b) (hab : b - a < 2 * Real.pi)
    (hseg : ∀ t ∈ Icc a b, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0)
    (hmono : ∀ t ∈ Icc a b, 0 < deriv (fun s => (k 0 s) 1) t)
    (hya : (k 0 a) 1 < -1) (hyb : 1 < (k 0 b) 1)
    (hout : ∀ t ∈ Ioo b (a + 2 * Real.pi), 1 < ‖k 0 t‖) (hleft : ∀ t, (k 0 t) 0 ≤ 0) :
    ∃ (k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
      0 < ε ∧ ε < Real.pi / 2 ∧ k.IsotopicB k' ∧ k'.carrier = k.carrier ∧
      (∀ s, |s| ≤ Real.pi / 2 + ε → k' 0 s = !₂[0, Real.tan (s / 2), 0]) ∧
      (∀ s ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2), 1 < ‖k' 0 s‖) ∧ ∀ s, (k' 0 s) 0 ≤ 0 := by
  have hπ := Real.pi_pos
  set y : ℝ → ℝ := fun s => (k 0 s) 1 with hy
  have hysmooth : ContDiff ℝ ∞ y := contDiff_euclidean.1 (k.contDiff 0) 1
  have hyper : Function.Periodic y (2 * Real.pi) := fun t => by
    simp only [hy, k.periodic 0 t]
  have hyd : ∀ t, HasDerivAt y (deriv y t) t := fun t =>
    (hysmooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hymono : StrictMonoOn y (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hysmooth.continuous.continuousOn fun x hx =>
      hmono x (interior_subset hx)
  -- the angle
  set θ : ℝ → ℝ := fun s => 2 * Real.arctan (y s) with hθ
  have hθsmooth : ContDiff ℝ ∞ θ := contDiff_const.mul (Real.contDiff_arctan.comp hysmooth)
  have hθper : Function.Periodic θ (2 * Real.pi) := fun t => by simp only [hθ, hyper t]
  have hθpos : ∀ t ∈ Icc a b, 0 < deriv θ t := by
    intro t ht
    have h := ((hyd t).arctan).const_mul 2
    rw [h.deriv]
    have h1 : 0 < deriv y t := hmono t ht
    have h2 : 0 < 1 / (1 + y t ^ 2) := by positivity
    positivity
  have hθlt : ∀ t, θ t < Real.pi := fun t => by
    have := Real.arctan_lt_pi_div_two (y t)
    simp only [hθ]; linarith
  have hθgt : ∀ t, -Real.pi < θ t := fun t => by
    have := Real.neg_pi_div_two_lt_arctan (y t)
    simp only [hθ]; linarith
  have hθa : θ a < -(Real.pi / 2) := by
    have h1 : Real.arctan (y a) < Real.arctan (-1) := Real.arctan_strictMono hya
    rw [Real.arctan_neg, Real.arctan_one] at h1
    simp only [hθ]; linarith
  have hθb : Real.pi / 2 < θ b := by
    have h1 : Real.arctan 1 < Real.arctan (y b) := Real.arctan_strictMono hyb
    rw [Real.arctan_one] at h1
    simp only [hθ]; linarith
  -- a smaller interval on which the angle still passes `± π / 2`
  obtain ⟨a', ha'1, ha'2⟩ : ∃ a', θ a' < -(Real.pi / 2) ∧ a' ∈ Ioo a ((a + b) / 2) := by
    have h1 : ∀ᶠ t in nhdsWithin a (Ioi a), θ t < -(Real.pi / 2) :=
      (hθsmooth.continuous.continuousAt.eventually (gt_mem_nhds hθa)).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin a (Ioi a), t ∈ Ioo a ((a + b) / 2) :=
      Ioo_mem_nhdsGT (by linarith)
    exact (h1.and h2).exists
  obtain ⟨b', hb'1, hb'2⟩ : ∃ b', Real.pi / 2 < θ b' ∧ b' ∈ Ioo ((a + b) / 2) b := by
    have h1 : ∀ᶠ t in nhdsWithin b (Iio b), Real.pi / 2 < θ t :=
      (hθsmooth.continuous.continuousAt.eventually (lt_mem_nhds hθb)).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin b (Iio b), t ∈ Ioo ((a + b) / 2) b :=
      Ioo_mem_nhdsLT (by linarith)
    exact (h1.and h2).exists
  obtain ⟨φ, hφsmooth, hφpos, hφper, hφ⟩ := exists_reparam hθsmooth hθper hab ha'2.1
    (ha'2.2.trans hb'2.1) hb'2.2 hθpos (by linarith [hθlt b, hθgt a])
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφpos
  have hsubset : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'2.1.le hb'2.2.le
  -- on `[θ a', θ b']` the new parameter is the angle
  have hkey : ∀ s ∈ Icc (θ a') (θ b'), φ s ∈ Icc a b ∧ y (φ s) = Real.tan (s / 2) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hφ s hs
    refine ⟨hsubset h1, ?_⟩
    have h3 : Real.arctan (y (φ s)) = s / 2 := by
      simp only [hθ] at h2
      linarith
    rw [← h3, Real.tan_arctan]
  set ε : ℝ := min (θ b' - Real.pi / 2) (-(Real.pi / 2) - θ a') with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ θ b' - Real.pi / 2 := min_le_left _ _
  have hε2 : ε ≤ -(Real.pi / 2) - θ a' := min_le_right _ _
  refine ⟨k.reparam (fun _ => φ) (fun _ => hφsmooth) (fun _ => hφpos) (fun _ => hφper), ε, hεpos,
    by linarith [hθlt b'], Link.isotopic_reparam k _ _ _ _, Link.carrier_reparam k _ _ _ _,
    fun s hs => ?_, fun s hs => ?_, fun s => hleft _⟩
  · rw [abs_le] at hs
    obtain ⟨h1, h2⟩ := hkey s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h3, h4⟩ := hseg _ h1
    rw [Link.reparam_apply]
    ext i
    fin_cases i
    · simpa using h3
    · simpa using h2
    · simpa using h4
  · rw [Link.reparam_apply]
    -- the parameters of the points `(0, 1, 0)` and `(0, -1, 0)`
    have hp : Real.pi / 2 ∈ Icc (θ a') (θ b') := ⟨by linarith, by linarith⟩
    have hm : -(Real.pi / 2) ∈ Icc (θ a') (θ b') := ⟨by linarith, by linarith⟩
    obtain ⟨hp1, hp2⟩ := hkey _ hp
    obtain ⟨hm1, hm2⟩ := hkey _ hm
    have hp3 : y (φ (Real.pi / 2)) = 1 := by
      rw [hp2, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    have hm3 : y (φ (-(Real.pi / 2))) = -1 := by
      rw [hm2, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.tan_neg,
        Real.tan_pi_div_four]
    have hlo : φ (Real.pi / 2) < φ s := hφmono hs.1
    have hhi : φ s < φ (-(Real.pi / 2)) + 2 * Real.pi := by
      rw [← hφper]
      exact hφmono (by linarith [hs.2])
    have hnorm : ∀ t, |y t| ≤ ‖k 0 t‖ := fun t => by
      have := PiLp.norm_apply_le (k 0 t) 1
      simpa [hy] using this
    rcases le_or_gt (φ s) b with h1 | h1
    · have h2 : y (φ (Real.pi / 2)) < y (φ s) := hymono hp1 ⟨by linarith [hp1.1], h1⟩ hlo
      have h3 := hnorm (φ s)
      have h4 := le_abs_self (y (φ s))
      linarith
    rcases lt_or_ge (φ s) (a + 2 * Real.pi) with h2 | h2
    · exact hout _ ⟨h1, h2⟩
    · have h3 : y (φ s - 2 * Real.pi) < y (φ (-(Real.pi / 2))) :=
        hymono ⟨by linarith, by linarith [hm1.2]⟩ hm1 (by linarith)
      have h4 : k 0 (φ s - 2 * Real.pi) = k 0 (φ s) := (k.periodic 0).sub_eq _
      have h5 := hnorm (φ s - 2 * Real.pi)
      have h6 := neg_abs_le (y (φ s - 2 * Real.pi))
      rw [← h4]
      linarith

/-- **Straightening the parameter along a segment.**  Let `k` be a knot in `ℝ³` which, for the
parameters in `[a, b]`, runs along the `y`-axis with increasing `y`, from below `-1` to above
`1`, and whose remaining part (parameters in `(b, a + 2π)`) lies outside the closed unit ball.
Then `k` is isotopic, by a change of parameter, to a knot `k'` with
`k' s = (0, tan (s / 2), 0)` for `|s| ≤ π / 2 + ε` and with `k' s` outside the closed unit ball for
`π / 2 < s < 3π / 2`. -/
theorem exists_isotopic_tanSegment
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hab0 : a < b) (hab : b - a < 2 * Real.pi)
    (hseg : ∀ t ∈ Icc a b, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0)
    (hmono : ∀ t ∈ Icc a b, 0 < deriv (fun s => (k 0 s) 1) t)
    (hya : (k 0 a) 1 < -1) (hyb : 1 < (k 0 b) 1)
    (hout : ∀ t ∈ Ioo b (a + 2 * Real.pi), 1 < ‖k 0 t‖) (hleft : ∀ t, (k 0 t) 0 ≤ 0) :
    ∃ (k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
      0 < ε ∧ ε < Real.pi / 2 ∧ k.IsotopicB k' ∧
      (∀ s, |s| ≤ Real.pi / 2 + ε → k' 0 s = !₂[0, Real.tan (s / 2), 0]) ∧
      (∀ s ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2), 1 < ‖k' 0 s‖) ∧ ∀ s, (k' 0 s) 0 ≤ 0 := by
  obtain ⟨k', ε, h1, h2, h3, -, h4, h5, h6⟩ :=
    exists_isotopic_tanSegment_carrier k hab0 hab hseg hmono hya hyb hout hleft
  exact ⟨k', ε, h1, h2, h3, h4, h5, h6⟩

end StandardCap

end Knot
