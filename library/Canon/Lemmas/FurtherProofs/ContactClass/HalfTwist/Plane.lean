/-
Coordinates of the plane about two points, for the chart about an arc of a page.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Coordinates about two points of the plane

The logarithms of `1 + ζ` and `1 - ζ` give coordinates of the plane off the two rays from `1` and
`-1` to infinity: the difference `A + B i` and the imaginary part of the sum.  With a time `t` they
lead to a strip of a page turned through an angle; near `ζ = 1` the same map is smooth in another
form, `endMap`.

## Main definitions

* `HalfTwist.ratio ζ`: the difference of the logarithms.
* `HalfTwist.turn ζ`: the sum of the arguments of `1 + ζ` and `1 - ζ`.
* `HalfTwist.endMap a b k`: the map near `ζ = 1`.

## Main results

* `HalfTwist.exists_stretch`: the first coordinate of the strip as a function of `A`.
* `HalfTwist.isLocalDiffeomorphAt_stripMap`, `HalfTwist.isLocalDiffeomorphAt_endMap`: the two maps
  are local diffeomorphisms.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- A smooth map of `ℝ × ℂ` with injective differential at a point is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_injective {f : ℝ × ℂ → ℝ × ℂ} {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : ℝ × ℂ} (hp : p ∈ U) {D : ℝ × ℂ →L[ℝ] ℝ × ℂ}
    (hD : HasFDerivAt f D p) (hinj : ∀ v, D v = 0 → v = 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact (hf.contDiffAt (hU.mem_nhds hq)).contMDiffAt
  · rw [mfderiv_eq_fderiv, hD.fderiv]
    have h := (injective_iff_map_eq_zero D).2 hinj
    exact ⟨h, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 h⟩

/-- **The first coordinate of the strip.**  A smooth function on the line with positive derivative
and values in `(0, 1)` that is `κ eˣ` on the left and `1 - κ e⁻ˣ` on the right, with a second one
that is `-1` on the left and `1` on the right. -/
theorem exists_stretch {κ η : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ σ ν : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ ν ∧ (∀ x, ∃ d, 0 < d ∧ HasDerivAt σ d x) ∧
      (∀ x, σ x ∈ Ioo (0 : ℝ) 1) ∧ (∀ x, |ν x| ≤ 1) ∧
      (∀ x ≤ -η, σ x = κ * Real.exp x ∧ ν x = -1) ∧
      ∀ x, η ≤ x → σ x = 1 - κ * Real.exp (-x) ∧ ν x = 1 := by
  let τ : ℝ → ℝ := fun x => Real.smoothTransition ((x + η) / (2 * η))
  have hη2 : 0 < 2 * η := by linarith
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => Real.smoothTransition.nonneg _
  have hτ1 : ∀ x, τ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hτm : Monotone τ := fun a b h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hη2.le)
  have hl : ∀ x ≤ -η, τ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη2.le)
  have hr : ∀ x, η ≤ x → τ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη2).2 (by linarith))
  let σ : ℝ → ℝ := fun x => (1 - τ x) * (κ * Real.exp x) + τ x * (1 - κ * Real.exp (-x))
  have hσ : ContDiff ℝ ∞ σ :=
    ((contDiff_const.sub hτ).mul (contDiff_const.mul Real.contDiff_exp)).add
      (hτ.mul (contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))))
  have hd : ∀ x, ∃ d, 0 < d ∧ HasDerivAt σ d x := fun x => by
    have h1 : HasDerivAt τ (deriv τ x) x := (hτ.differentiable (by simp) x).hasDerivAt
    have h2 := ((h1.const_sub 1).mul ((Real.hasDerivAt_exp x).const_mul κ)).add
      (h1.mul (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul κ |>.const_sub 1))
    refine ⟨_, ?_, h2⟩
    have h3 : 0 ≤ deriv τ x * (1 - κ * Real.exp x - κ * Real.exp (-x)) := by
      rcases le_or_gt |x| (1 / 2) with hx | hx
      · have h4 : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h5 := Real.add_one_le_exp x
        have h6 := Real.add_one_le_exp (-x)
        have h7 := abs_le.1 hx
        refine mul_nonneg hτm.deriv_nonneg ?_
        have h8 : Real.exp x ≤ 2 := by nlinarith [Real.exp_pos x]
        have h9 : Real.exp (-x) ≤ 2 := by nlinarith [Real.exp_pos (-x)]
        nlinarith
      · have h4 : deriv τ x = 0 := by
          rcases lt_abs.1 hx with h | h
          · have : τ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
              filter_upwards [lt_mem_nhds h] with y hy
              exact hr y (by linarith)
            rw [this.deriv_eq, deriv_const]
          · have : τ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [gt_mem_nhds (show x < -(1 / 2) by linarith)] with y hy
              exact hl y (by linarith)
            rw [this.deriv_eq, deriv_const]
        rw [h4, zero_mul]
    have h4 : 0 < (1 - τ x) * (κ * Real.exp x) + τ x * (κ * Real.exp (-x)) := by
      have ha := mul_pos hκ (Real.exp_pos x)
      have hb := mul_pos hκ (Real.exp_pos (-x))
      rcases (hτ0 x).lt_or_eq with h | h
      · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 (hτ1 x)) ha.le]
      · rw [← h]
        linarith
    simp only [comp_apply]
    linarith
  have hmono : StrictMono σ := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd0, hd'⟩ := hd x
    rwa [hd'.deriv]
  have hσl : ∀ x ≤ -η, σ x = κ * Real.exp x := fun x hx => by simp [σ, hl x hx]
  have hσr : ∀ x, η ≤ x → σ x = 1 - κ * Real.exp (-x) := fun x hx => by simp [σ, hr x hx]
  refine ⟨σ, fun x => 2 * τ x - 1, hσ, (contDiff_const.mul hτ).sub contDiff_const, hd,
    fun x => ⟨?_, ?_⟩, fun x => abs_le.2 ⟨by linarith [hτ0 x], by linarith [hτ1 x]⟩,
    fun x hx => ⟨hσl x hx, by simp [hl x hx]⟩,
    fun x hx => ⟨hσr x hx, by simp [hr x hx]; norm_num⟩⟩
  · refine lt_trans ?_ (hmono (show min x (-1) - 1 < x by linarith [min_le_left x (-1)]))
    rw [hσl _ (by linarith [min_le_right x (-1)])]
    exact mul_pos hκ (Real.exp_pos _)
  · refine (hmono (show x < max x 1 + 1 by linarith [le_max_left x 1])).trans ?_
    rw [hσr _ (by linarith [le_max_right x 1])]
    linarith [mul_pos hκ (Real.exp_pos (-(max x 1 + 1)))]

/-- The difference of the logarithms of `1 + ζ` and `1 - ζ`. -/
def ratio (ζ : ℂ) : ℂ := Complex.log (1 + ζ) - Complex.log (1 - ζ)

/-- The sum of the arguments of `1 + ζ` and `1 - ζ`. -/
def turn (ζ : ℂ) : ℝ := (Complex.log (1 + ζ) + Complex.log (1 - ζ)).im

/-- The map to a strip and an angle: the angle is the time plus `turn ζ`, the first coordinate of
the strip is a function of the real part of `ratio ζ`. -/
def stripMap (σ ν : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + turn p.2, ((σ (ratio p.2).re : ℝ) : ℂ) +
    (((ν (ratio p.2).re * (p.1 + turn p.2) + (ratio p.2).im) / 16 : ℝ) : ℂ) * Complex.I)

/-- The map near `ζ = 1`, in the coordinates of a tube. -/
def endMap (a b k : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (a + b * ((p.1 + 2 * (1 + p.2).arg) / 16),
    k * ((p.2 - 1) / (p.2 + 1)) * Complex.exp ((p.1 + 2 * (1 + p.2).arg : ℝ) * Complex.I))

/-- The differential of the logarithm of a real-linear function. -/
theorem hasFDerivAt_log {l : ℝ × ℂ →L[ℝ] ℂ} {p : ℝ × ℂ} (hp : 1 + l p ∈ Complex.slitPlane) :
    HasFDerivAt (fun q => Complex.log (1 + l q)) ((1 + l p)⁻¹ • l) p := by
  have h := ((Complex.hasStrictDerivAt_log hp).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
    (l.hasFDerivAt.const_add 1)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [mul_comm]

/-- The map to the strip is a local diffeomorphism off the two rays. -/
theorem isLocalDiffeomorphAt_stripMap {σ ν : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hν : ContDiff ℝ ∞ ν)
    (hσ' : ∀ x, ∃ d, 0 < d ∧ HasDerivAt σ d x) {p : ℝ × ℂ} (hp : 1 + p.2 ∈ Complex.slitPlane)
    (hp' : 1 - p.2 ∈ Complex.slitPlane) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (stripMap σ ν) p := by
  let l : ℝ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  let m : ℝ × ℂ →L[ℝ] ℂ := -l
  have hm : ∀ q : ℝ × ℂ, 1 + m q = 1 - q.2 := fun q => (sub_eq_add_neg _ _).symm
  obtain ⟨d, hd0, hd⟩ := hσ' (ratio p.2).re
  set e := deriv ν (ratio p.2).re
  have he : HasDerivAt ν e (ratio p.2).re := (hν.differentiable (by simp) _).hasDerivAt
  -- the differentials of the two coordinates of the plane
  let A : ℝ × ℂ →L[ℝ] ℂ := (1 + p.2)⁻¹ • l - (1 - p.2)⁻¹ • m
  let B : ℝ × ℂ →L[ℝ] ℂ := (1 + p.2)⁻¹ • l + (1 - p.2)⁻¹ • m
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => Complex.log (1 + q.2)) ((1 + p.2)⁻¹ • l) p :=
    hasFDerivAt_log (l := l) hp
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => Complex.log (1 - q.2)) ((1 - p.2)⁻¹ • m) p := by
    have := hasFDerivAt_log (l := m) (p := p) (by rwa [hm])
    simpa only [hm] using this
  have hA : HasFDerivAt (fun q : ℝ × ℂ => ratio q.2) A p := h1.sub h2
  have hB : HasFDerivAt (fun q : ℝ × ℂ => turn q.2) (Complex.imCLM.comp B) p :=
    Complex.imCLM.hasFDerivAt.comp p (h1.add h2)
  have hre : HasFDerivAt (fun q : ℝ × ℂ => (ratio q.2).re) (Complex.reCLM.comp A) p :=
    Complex.reCLM.hasFDerivAt.comp p hA
  have him : HasFDerivAt (fun q : ℝ × ℂ => (ratio q.2).im) (Complex.imCLM.comp A) p :=
    Complex.imCLM.hasFDerivAt.comp p hA
  have hθ : HasFDerivAt (fun q : ℝ × ℂ => q.1 + turn q.2)
      (ContinuousLinearMap.fst ℝ ℝ ℂ + Complex.imCLM.comp B) p := hasFDerivAt_fst.add hB
  have hs := Complex.ofRealCLM.hasFDerivAt.comp p (hd.hasFDerivAt.comp p hre)
  have hu := (Complex.ofRealCLM.hasFDerivAt.comp p
    ((((he.hasFDerivAt.comp p hre).mul hθ).add him).mul_const (16 : ℝ)⁻¹)).mul_const Complex.I
  refine isLocalDiffeomorphAt_of_injective (f := stripMap σ ν)
    (U := {q | 1 + q.2 ∈ Complex.slitPlane ∧ 1 - q.2 ∈ Complex.slitPlane}) ?_ ?_ ⟨hp, hp'⟩
    (hθ.prodMk (hs.add hu)) fun v hv => ?_
  · exact (Complex.isOpen_slitPlane.preimage
      (by fun_prop : Continuous fun q : ℝ × ℂ => 1 + q.2)).inter
        (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun q : ℝ × ℂ => 1 - q.2))
  · intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Complex.log (1 + q.2)) q :=
      ((Complex.contDiffAt_log hq.1).restrict_scalars ℝ).comp q
        (contDiffAt_const.add contDiffAt_snd)
    have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Complex.log (1 - q.2)) q :=
      ((Complex.contDiffAt_log hq.2).restrict_scalars ℝ).comp q
        (contDiffAt_const.sub contDiffAt_snd)
    have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (ratio q.2).re) q :=
      Complex.reCLM.contDiff.contDiffAt.comp q (h3.sub h4)
    have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (ratio q.2).im) q :=
      Complex.imCLM.contDiff.contDiffAt.comp q (h3.sub h4)
    have h7 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 + turn q.2) q :=
      contDiffAt_fst.add (Complex.imCLM.contDiff.contDiffAt.comp q (h3.add h4))
    exact h7.prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (hσ.contDiffAt.comp q h5)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
        ((((hν.contDiffAt.comp q h5).mul h7).add h6).div_const 16)).mul contDiffAt_const))
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hv
    have h5 := congrArg Complex.re h4
    have h6 := congrArg Complex.im h4
    simp at h3 h5 h6
    have h7 : (A v).re = 0 := h5.resolve_right hd0.ne'
    have h8 : (A v).im = 0 := by
      rw [h7] at h6
      linear_combination 16 * h6 - ν (ratio p.2).re * h3
    have h9 : A v = ((1 + p.2)⁻¹ + (1 - p.2)⁻¹) * v.2 := by
      simp [A, l, m]
      ring
    have h10 : (1 + p.2)⁻¹ + (1 - p.2)⁻¹ ≠ 0 := by
      have ha := Complex.slitPlane_ne_zero hp
      have hb := Complex.slitPlane_ne_zero hp'
      rw [show (1 + p.2)⁻¹ + (1 - p.2)⁻¹ = 2 / ((1 + p.2) * (1 - p.2)) by
        field_simp
        ring]
      exact div_ne_zero two_ne_zero (mul_ne_zero ha hb)
    have h11 : v.2 = 0 :=
      (mul_eq_zero.1 (h9.symm.trans (Complex.ext h7 h8))).resolve_left h10
    have h12 : B v = 0 := by simp [B, l, m, h11]
    rw [h12, Complex.zero_im, add_zero] at h3
    exact Prod.ext h3 h11

/-- The differential of the map near `ζ = 1`. -/
theorem exists_hasFDerivAt_endMap (a b k : ℝ) {p : ℝ × ℂ} (hp : 1 + p.2 ∈ Complex.slitPlane) :
    ∃ D : ℝ × ℂ →L[ℝ] ℝ × ℂ, HasFDerivAt (endMap a b k) D p ∧
      ∀ v, D v = (b * ((v.1 + 2 * ((1 + p.2)⁻¹ * v.2).im) / 16),
        (k * (2 / (p.2 + 1) ^ 2 * v.2) + k * ((p.2 - 1) / (p.2 + 1)) *
          ((v.1 + 2 * ((1 + p.2)⁻¹ * v.2).im : ℝ) * Complex.I)) *
            Complex.exp ((p.1 + 2 * (1 + p.2).arg : ℝ) * Complex.I)) := by
  have hne : p.2 + 1 ≠ 0 := by
    rw [add_comm]
    exact Complex.slitPlane_ne_zero hp
  let l : ℝ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  let B : ℝ × ℂ →L[ℝ] ℂ := (1 + p.2)⁻¹ • l
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (Complex.log (1 + q.2)).im) (Complex.imCLM.comp B) p :=
    Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_log (l := l) hp)
  simp only [Complex.log_im] at h1
  let V : ℝ × ℂ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℂ + (2 : ℝ) • Complex.imCLM.comp B
  have hv : HasFDerivAt (fun q : ℝ × ℂ => q.1 + 2 * (1 + q.2).arg) V p :=
    hasFDerivAt_fst.add (h1.const_mul 2)
  have hm : HasFDerivAt (fun q : ℝ × ℂ => (q.2 - 1) / (q.2 + 1)) ((2 / (p.2 + 1) ^ 2) • l) p := by
    have h := (((hasDerivAt_id p.2).sub_const 1).div ((hasDerivAt_id p.2).add_const 1)
      hne).hasFDerivAt.restrictScalars ℝ |>.comp p (l.hasFDerivAt (x := p))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [l]
    ring
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp p hv).mul_const Complex.I).cexp
  refine ⟨_, ((hv.mul_const (16 : ℝ)⁻¹).const_mul b |>.const_add a).prodMk
    ((hm.const_mul (k : ℂ)).mul he), fun v => Prod.ext ?_ ?_⟩
  · simp [V, B, l]
    ring
  · simp [V, B, l]
    ring

/-- Near the point `ζ = 1` the other map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_endMap (a : ℝ) {b k : ℝ} (hb : b ≠ 0) (hk : k ≠ 0) {p : ℝ × ℂ}
    (hp : 1 + p.2 ∈ Complex.slitPlane) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (endMap a b k) p := by
  have hne : p.2 + 1 ≠ 0 := by
    rw [add_comm]
    exact Complex.slitPlane_ne_zero hp
  obtain ⟨D, hD, hDv⟩ := exists_hasFDerivAt_endMap a b k hp
  refine isLocalDiffeomorphAt_of_injective (f := endMap a b k)
    (U := {q | 1 + q.2 ∈ Complex.slitPlane}) ?_ ?_ hp hD fun v hv => ?_
  · exact Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun q : ℝ × ℂ => 1 + q.2)
  · intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (Complex.log (1 + q.2)).im) q :=
      Complex.imCLM.contDiff.contDiffAt.comp q (((Complex.contDiffAt_log hq).restrict_scalars
        ℝ).comp q (contDiffAt_const.add contDiffAt_snd))
    simp only [Complex.log_im] at h3
    have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 + 2 * (1 + q.2).arg) q :=
      contDiffAt_fst.add (contDiffAt_const.mul h3)
    have h5 : q.2 + 1 ≠ 0 := by
      rw [add_comm]
      exact Complex.slitPlane_ne_zero hq
    have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.2 - 1) / (q.2 + 1)) q := by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_snd.sub contDiffAt_const).mul
        ((contDiffAt_snd.add contDiffAt_const).inv h5)
    exact (contDiffAt_const.add (contDiffAt_const.mul (h4.div_const 16))).prodMk
      ((contDiffAt_const.mul h6).mul
        (((Complex.ofRealCLM.contDiff.contDiffAt.comp q h4).mul contDiffAt_const).cexp))
  · rw [hDv] at hv
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hv
    have h5 : v.1 + 2 * ((1 + p.2)⁻¹ * v.2).im = 0 := by simpa [hb] using h3
    rw [h5] at h4
    have h6 : v.2 = 0 := by simpa [hk, hne, Complex.exp_ne_zero] using h4
    refine Prod.ext ?_ h6
    simpa [h6] using h5

/-- The determinant of a triangular map of the product of the line and the plane. -/
theorem det_triangular_real_complex (l : ℂ →ₗ[ℝ] ℝ) {b c : ℝ} {D : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ}
    (hD : ∀ v, D v = (b * v.1 + l v.2, c * v.2)) : LinearMap.det D = b * c ^ 2 := by
  let e := (Module.Basis.singleton Unit ℝ).prod Complex.basisOneI
  rw [← LinearMap.det_toMatrix e, show LinearMap.toMatrix e e D = Matrix.fromBlocks
    (Matrix.of fun _ _ => b) (Matrix.of fun _ j => l (Complex.basisOneI j)) 0
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix_apply, e, hD]
    · simp [LinearMap.toMatrix_apply, e, hD]
    · simp [LinearMap.toMatrix_apply, e, hD]
    · fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, e, hD],
    Matrix.det_fromBlocks_zero₂₁]
  simp

/-- On the line `ζ = 1` the map has positive determinant. -/
theorem det_fderiv_endMap_pos (a : ℝ) {b k : ℝ} (hb : 0 < b) (hk : k ≠ 0) :
    0 < (fderiv ℝ (endMap a b k) (0, 1)).det := by
  obtain ⟨D, hD, hDv⟩ := exists_hasFDerivAt_endMap a b k (p := (0, 1)) (Or.inl (by norm_num))
  rw [hD.fderiv]
  have h := det_triangular_real_complex (D := (D : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) ((b / 16) • Complex.imLm)
    (b := b / 16) (c := k / 2) fun v => (hDv v).trans (Prod.ext ?_ ?_)
  · exact h.symm.subst (motive := fun x => 0 < x) (by positivity)
  · have h2 : ((1 : ℂ) + 1)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
    simp only [h2, Complex.im_ofReal_mul]
    simp
    ring
  · have h2 : Complex.arg (1 + 1) = 0 := by
      rw [one_add_one_eq_two]
      exact Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
    simp [h2]
    ring

end FurtherProofs.ContactClass.HalfTwist
