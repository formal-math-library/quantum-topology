/-
The coordinate pieces of a handle pushed into the trace of the unknot.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.DiscChanges
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.Profile
import Canon.Lemmas.Knot.SphereTube

/-!
# Pieces of a pushed handle

In the coordinates `(w, b)` of a handle chart the pushed handle has three pieces.  Far from the
centre it is the cone over the tube with the second coordinate shrunk (`faded`), in between it is
a thickened disc evaluated at `spun` and inverted, and near the centre it lies in the handle of
the unknot trace at `core`.  Here the three changes of coordinates are shown smooth with
bijective differentials, and the middle piece is computed over the centre of the disc.

## Main results

* `Kirby.ExoticTrace.inversion_toR4_spun`: over the centre the middle piece is the standard tube.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

/-- The coordinates in the thickened disc of a point of the handle. -/
def spun (s δ : ℝ) (n : ℤ) (q : ℂ × ℂ) : ℂ × ℂ :=
  let z := (s / depth s ‖q.1‖ / ‖q.1‖) • q.1
  (z, ((δ * ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ^ n * q.2)

/-- The shrinking factor of the second coordinate outside the thickened disc. -/
def fade (s δ a r : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((r - a) / (1 - a))) * (δ * (s / depth s r)) +
    Real.smoothTransition ((r - a) / (1 - a))

/-- The coordinates in the cone over the tube of a point of the handle. -/
def faded (s δ a : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((depth s ‖q.1‖ / ‖q.1‖) • q.1, (fade s δ a ‖q.1‖ : ℂ) * q.2)

/-- The coordinates in the handle of the unknot trace of a point of the handle. -/
def core (s δ : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (((2 - rounding (depth s ‖q.1‖) (δ • q.2)) / ‖q.1‖) • q.1, δ • q.2)

variable {s δ : ℝ}

/-- The length of a vector rescaled to a positive length. -/
theorem norm_div_norm_smul {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r / ‖w‖) • w‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- The argument of a vector rescaled to a positive length. -/
theorem arg_div_norm_smul {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    Complex.arg ((r / ‖w‖) • w) = Complex.arg w := by
  rw [Complex.real_smul, Complex.arg_real_mul _ (div_pos hr (norm_pos_iff.2 hw))]

/-- Two vectors with equal lengths and equal rescalings are equal. -/
theorem eq_of_div_norm_smul {w w' : ℂ} {r r' : ℝ} (hw : w ≠ 0) (hr : r ≠ 0) (hrr : r = r')
    (hn : ‖w‖ = ‖w'‖) (h : (r / ‖w‖) • w = (r' / ‖w'‖) • w') : w = w' := by
  rw [← hrr, ← hn] at h
  exact smul_right_injective ℂ (div_ne_zero hr (norm_ne_zero_iff.2 hw)) h

/-- The shrinking factor is smooth. -/
theorem contDiffAt_fade (hs : 0 < s) (hs1 : s < 1) (δ a : ℝ) {r : ℝ} (hr : r < 2) :
    ContDiffAt ℝ ∞ (fade s δ a) r := by
  have hσ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - a) / (1 - a)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (((contDiff_const.sub hσ).contDiffAt).mul (contDiffAt_const.mul
    (contDiffAt_const.div (contDiff_depth s).contDiffAt (depth_pos hs hs1 hr).ne'))).add
      hσ.contDiffAt

/-- The shrinking factor is positive. -/
theorem fade_pos (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) (a : ℝ) {r : ℝ} (hr : r < 2) :
    0 < fade s δ a r := by
  have h1 := Real.smoothTransition.nonneg ((r - a) / (1 - a))
  have h2 := Real.smoothTransition.le_one ((r - a) / (1 - a))
  have h3 : 0 < δ * (s / depth s r) := mul_pos hδ (div_pos hs (depth_pos hs hs1 hr))
  rw [fade]
  rcases h1.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h3.le) h
  · rw [← h]
    linarith

/-- The middle coordinates are smooth. -/
theorem contDiffAt_spun (hs : 0 < s) (hs1 : s < 1) (δ : ℝ) (n : ℤ) {q : ℂ × ℂ} (hq : q.1 ≠ 0)
    (hq2 : ‖q.1‖ < 2) : ContDiffAt ℝ ∞ (spun s δ n) q := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q := contDiffAt_fst.norm ℝ hq
  have hr : 0 < ‖q.1‖ := norm_pos_iff.2 hq
  have hL := depth_pos hs hs1 hq2
  have hz : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (s / depth s ‖p.1‖ / ‖p.1‖) • p.1) q :=
    ((contDiffAt_const.div ((contDiff_depth s).contDiffAt.comp q hn) hL.ne').div hn hr.ne').smul
      contDiffAt_fst
  have hz0 : (s / depth s ‖q.1‖ / ‖q.1‖) • q.1 ≠ 0 :=
    smul_ne_zero (by positivity) hq
  have hzn := hz.norm ℝ hz0
  have hu : ((s / depth s ‖q.1‖ / ‖q.1‖) • q.1) /
      (‖(s / depth s ‖q.1‖ / ‖q.1‖) • q.1‖ : ℂ) ≠ 0 :=
    div_ne_zero hz0 (by exact_mod_cast norm_ne_zero_iff.2 hz0)
  refine hz.prodMk (((Complex.ofRealCLM.contDiff.contDiffAt.comp q
    (contDiffAt_const.mul hzn)).mul ?_).mul contDiffAt_snd)
  refine ContDiffAt.comp (g := fun x : ℂ => x ^ n) q
    (((analyticAt_id (𝕜 := ℂ)).zpow hu).contDiffAt.restrict_scalars ℝ) ?_
  exact hz.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hzn).inv
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)))

/-- The middle coordinates have bijective differential. -/
theorem bijective_fderiv_spun (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) (n : ℤ) {q : ℂ × ℂ}
    (hq : q.1 ≠ 0) (hq2 : ‖q.1‖ < 2) : Bijective (fderiv ℝ (spun s δ n) q) := by
  set R : ℂ × ℂ → ℂ × ℂ := fun p => ((s / depth s ‖p.1‖ / ‖p.1‖) • p.1, p.2)
  set ν : ℂ → ℂ := fun z => ((δ * ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) ^ n
  have hL := depth_pos hs hs1 hq2
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_depth hs hs1 hq2
  have hR : Bijective (fderiv ℝ R q) :=
    bijective_fderiv_radial (h := fun p => s / depth s p.1) hq
      (DifferentiableAt.comp (g := fun t => s / depth s t) (f := Prod.fst) (‖q.1‖, q.2)
        ((differentiableAt_const s).div ((contDiff_depth s).differentiable (by simp) _) hL.ne')
        differentiableAt_fst)
      (div_pos hs hL).ne' ((hasDerivAt_const _ s).div hcd hL.ne')
      (by simp [hL.ne', hs.ne', hc.ne])
  have hR1 : (R q).1 ≠ 0 := smul_ne_zero (by positivity) hq
  have hu : (R q).1 / (‖(R q).1‖ : ℂ) ≠ 0 :=
    div_ne_zero hR1 (by exact_mod_cast norm_ne_zero_iff.2 hR1)
  have hν : DifferentiableAt ℝ ν (R q).1 := by
    have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) (R q).1 :=
      differentiableAt_id.norm ℝ hR1
    refine (Complex.ofRealCLM.differentiableAt.comp (R q).1 (hn.const_mul δ)).mul
      (DifferentiableAt.comp (g := fun x : ℂ => x ^ n) (R q).1
        (((analyticAt_id (𝕜 := ℂ)).zpow hu).differentiableAt.restrictScalars ℝ) ?_)
    exact differentiableAt_id.mul ((Complex.ofRealCLM.differentiableAt.comp (R q).1 hn).inv
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hR1)))
  have hν0 : ν (R q).1 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (mul_pos hδ (norm_pos_iff.2 hR1)).ne') (zpow_ne_zero _ hu)
  have hS : spun s δ n = (fun p : ℂ × ℂ => (p.1, ν p.1 * p.2)) ∘ R := rfl
  have hn : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.1‖) q := differentiableAt_fst.norm ℝ hq
  have hρ : DifferentiableAt ℝ (fun p : ℂ × ℂ => s / depth s ‖p.1‖ / ‖p.1‖) q := by
    show DifferentiableAt ℝ (fun p : ℂ × ℂ => s / depth s ‖p.1‖ * ‖p.1‖⁻¹) q
    exact (DifferentiableAt.comp (g := fun t => s / depth s t) (f := fun p : ℂ × ℂ => ‖p.1‖) q
      ((differentiableAt_const s).div ((contDiff_depth s).differentiable (by simp) _) hL.ne')
      hn).mul (hn.inv (norm_ne_zero_iff.2 hq))
  have hRd : DifferentiableAt ℝ R q :=
    (hρ.smul differentiableAt_fst).prodMk differentiableAt_snd
  have hGd : DifferentiableAt ℝ (fun p : ℂ × ℂ => (p.1, ν p.1 * p.2)) (R q) :=
    differentiableAt_fst.prodMk ((hν.comp (R q) differentiableAt_fst).mul differentiableAt_snd)
  rw [hS, fderiv_comp q hGd hRd]
  exact (bijective_fderiv_fibre hν hν0).comp hR

/-- The outer coordinates are smooth. -/
theorem contDiffAt_faded (hs : 0 < s) (hs1 : s < 1) (δ a : ℝ) {q : ℂ × ℂ} (hq : q.1 ≠ 0)
    (hq2 : ‖q.1‖ < 2) : ContDiffAt ℝ ∞ (faded s δ a) q := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q := contDiffAt_fst.norm ℝ hq
  exact ((((contDiff_depth s).contDiffAt.comp q hn).div hn (norm_ne_zero_iff.2 hq)).smul
    contDiffAt_fst).prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (ContDiffAt.comp (g := fade s δ a) (f := fun p : ℂ × ℂ => ‖p.1‖) q
        (contDiffAt_fade hs hs1 δ a hq2) hn)).mul contDiffAt_snd)

/-- The outer coordinates have bijective differential. -/
theorem bijective_fderiv_faded (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) (a : ℝ) {q : ℂ × ℂ}
    (hq : q.1 ≠ 0) (hq2 : ‖q.1‖ < 2) : Bijective (fderiv ℝ (faded s δ a) q) := by
  set V : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, (fade s δ a ‖p.1‖ : ℂ) * p.2)
  have hL := depth_pos hs hs1 hq2
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_depth hs hs1 hq2
  have hν : DifferentiableAt ℝ (fun z : ℂ => (fade s δ a ‖z‖ : ℂ)) q.1 :=
    Complex.ofRealCLM.differentiableAt.comp q.1
      (((contDiffAt_fade hs hs1 δ a hq2).differentiableAt (by simp)).comp q.1
        (differentiableAt_id.norm ℝ hq))
  have hV : Bijective (fderiv ℝ V q) :=
    bijective_fderiv_fibre hν (by exact_mod_cast (fade_pos hs hs1 hδ a hq2).ne')
  have hR : Bijective (fderiv ℝ (fun p : ℂ × ℂ => ((depth s ‖p.1‖ / ‖p.1‖) • p.1, p.2)) (V q)) :=
    bijective_fderiv_radial (h := fun p => depth s p.1) (q := V q) hq
      (DifferentiableAt.comp (g := depth s) (f := Prod.fst) (‖(V q).1‖, (V q).2)
        ((contDiff_depth s).differentiable (by simp) _) differentiableAt_fst) hL.ne' hcd
      hc.ne
  have hS : faded s δ a =
      (fun p : ℂ × ℂ => ((depth s ‖p.1‖ / ‖p.1‖) • p.1, p.2)) ∘ V := rfl
  have hn : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.1‖) (V q) :=
    differentiableAt_fst.norm ℝ hq
  have hVd : DifferentiableAt ℝ V q :=
    differentiableAt_fst.prodMk ((hν.comp q differentiableAt_fst).mul differentiableAt_snd)
  have hdn : DifferentiableAt ℝ (fun p : ℂ × ℂ => depth s ‖p.1‖ / ‖p.1‖) (V q) := by
    simp only [div_eq_mul_inv]
    exact (DifferentiableAt.comp (g := depth s) (f := fun p : ℂ × ℂ => ‖p.1‖) (V q)
      ((contDiff_depth s).differentiable (by simp) _) hn).mul (hn.inv (norm_ne_zero_iff.2 hq))
  have hGd : DifferentiableAt ℝ
      (fun p : ℂ × ℂ => ((depth s ‖p.1‖ / ‖p.1‖) • p.1, p.2)) (V q) :=
    (hdn.smul differentiableAt_fst).prodMk differentiableAt_snd
  rw [hS, fderiv_comp q hGd hVd]
  exact hR.comp hV

/-- Near the centre of the core the inner coordinates shrink the second one. -/
theorem core_of_le (s δ : ℝ) {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 1 / 2) : core s δ q = (q.1, δ • q.2) := by
  rw [core, depth_of_le s hq, rounding_of_ge _ (by linarith)]
  rcases eq_or_ne q.1 0 with h | h
  · simp [h]
  · rw [show (2 : ℝ) - (2 - ‖q.1‖) = ‖q.1‖ by ring, div_self (norm_ne_zero_iff.2 h), one_smul]

/-- The inner coordinates are smooth. -/
theorem contDiffAt_core (s δ : ℝ) (q : ℂ × ℂ) : ContDiffAt ℝ ∞ (core s δ) q := by
  rcases lt_or_ge ‖q.1‖ (1 / 2) with h | h
  · refine ((contDiffAt_fst (p := q)).prodMk (contDiffAt_snd.const_smul δ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const h] with p hp
    exact core_of_le s δ hp.le
  · have hq : q.1 ≠ 0 := fun h0 => by norm_num [h0] at h
    have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) q := contDiffAt_fst.norm ℝ hq
    have hJ : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => rounding (depth s ‖p.1‖) (δ • p.2)) q :=
      ContDiffAt.comp (g := fun p : ℝ × ℂ => rounding p.1 p.2) q contDiff_rounding.contDiffAt
        (((contDiff_depth s).contDiffAt.comp q hn).prodMk (contDiffAt_snd.const_smul δ))
    exact (((contDiffAt_const.sub hJ).div hn (norm_ne_zero_iff.2 hq)).smul
      contDiffAt_fst).prodMk (contDiffAt_snd.const_smul δ)

/-- The inner coordinates have bijective differential. -/
theorem bijective_fderiv_core (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) {q : ℂ × ℂ}
    (hq2 : ‖q.1‖ < 2) : Bijective (fderiv ℝ (core s δ) q) := by
  set S : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, δ • p.2)
  have hS : Bijective (fderiv ℝ S q) := by
    have hF : HasFDerivAt S ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (δ • ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul δ)
    rw [hF.fderiv]
    refine bijective_of_forall_eq_zero fun v hv => ?_
    simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.mk_eq_zero, smul_eq_zero] at hv
    exact Prod.ext hv.1 (hv.2.resolve_left hδ.ne')
  rcases lt_or_ge ‖q.1‖ (1 / 2) with h | h
  · have he : core s δ =ᶠ[𝓝 q] S := by
      filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const h]
        with p hp
      exact core_of_le s δ hp.le
    rwa [he.fderiv_eq]
  · have hq : q.1 ≠ 0 := fun h0 => by norm_num [h0] at h
    have hn : DifferentiableAt ℝ (fun p : ℂ × ℂ => ‖p.1‖) (S q) := differentiableAt_fst.norm ℝ hq
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_depth hs hs1 hq2
    obtain ⟨e, he, hed⟩ := exists_hasDerivAt_rounding (δ • q.2) (depth_pos hs hs1 hq2).le
    have hJ : DifferentiableAt ℝ (fun p : ℝ × ℂ => 2 - rounding (depth s p.1) p.2)
        (‖q.1‖, δ • q.2) :=
      (differentiableAt_const _).sub (DifferentiableAt.comp (g := fun p : ℝ × ℂ => rounding p.1 p.2)
        (‖q.1‖, δ • q.2) (contDiff_rounding.differentiable (by simp) _)
        ((((contDiff_depth s).differentiable (by simp) _).comp _ differentiableAt_fst).prodMk
          differentiableAt_snd))
    have hR : Bijective (fderiv ℝ (fun p : ℂ × ℂ =>
        (((2 - rounding (depth s ‖p.1‖) p.2) / ‖p.1‖) • p.1, p.2)) (S q)) :=
      bijective_fderiv_radial (h := fun p => 2 - rounding (depth s p.1) p.2) (q := S q) hq hJ
        (by
          have h1 := rounding_le (δ • q.2) (depth_pos hs hs1 hq2).le
          have h2 := strictAntiOn_depth hs hs1 (show (0 : ℝ) ∈ Iio (2 : ℝ) by simp) hq2
            (show (0 : ℝ) < ‖q.1‖ by linarith)
          rw [depth_of_le s (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at h2
          simp only [S] at *
          linarith)
        ((hed.comp ‖q.1‖ hcd).const_sub 2)
        (by simp [he.ne', hc.ne])
    have hd : core s δ = (fun p : ℂ × ℂ =>
        (((2 - rounding (depth s ‖p.1‖) p.2) / ‖p.1‖) • p.1, p.2)) ∘ S := rfl
    have hSd : DifferentiableAt ℝ S q :=
      differentiableAt_fst.prodMk (differentiableAt_snd.const_smul δ)
    have hJS : DifferentiableAt ℝ (fun p : ℂ × ℂ => 2 - rounding (depth s ‖p.1‖) p.2) (S q) :=
      DifferentiableAt.comp (g := fun p : ℝ × ℂ => 2 - rounding (depth s p.1) p.2)
        (f := fun p : ℂ × ℂ => (‖p.1‖, p.2)) (S q) hJ (hn.prodMk differentiableAt_snd)
    have hJn : DifferentiableAt ℝ
        (fun p : ℂ × ℂ => (2 - rounding (depth s ‖p.1‖) p.2) / ‖p.1‖) (S q) := by
      simp only [div_eq_mul_inv]
      exact hJS.mul (hn.inv (norm_ne_zero_iff.2 hq))
    have hGd : DifferentiableAt ℝ (fun p : ℂ × ℂ =>
        (((2 - rounding (depth s ‖p.1‖) p.2) / ‖p.1‖) • p.1, p.2)) (S q) :=
      (hJn.smul differentiableAt_fst).prodMk differentiableAt_snd
    rw [hd, fderiv_comp q hGd hSd]
    exact hR.comp hS

/-- A point of the standard tube, in the coordinates of `ℂ²`. -/
theorem coe_tube_eq_toR4 (n : ℤ) (t : ℝ) (x : ℂ) :
    (Knot.SphereTube.tube n 0 (t, x) : EuclideanSpace ℝ (Fin 4)) =
      (√(1 + ‖x‖ ^ 2))⁻¹ • toR4 (Complex.exp (t * Complex.I),
        Complex.exp (t * Complex.I) ^ n * x) := by
  show Knot.SphereTube.tubeFun n (t, x) = _
  rw [← Complex.exp_int_mul, ← mul_assoc]
  rw [toR4_apply]
  ext i
  fin_cases i <;> simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Over the centre of the disc the middle piece is the standard tube at the rounded depth. -/
theorem inversion_toR4_spun (hs : 0 < s) (hs1 : s < 1) (n : ℤ) {q : ℂ × ℂ} (hq : q.1 ≠ 0)
    (hq2 : ‖q.1‖ < 2) :
    inversion s (toR4 (spun s δ n q)) =
      (depth s ‖q.1‖ * (√(1 + ‖δ • q.2‖ ^ 2))⁻¹) •
        (Knot.SphereTube.tube n 0 (Complex.arg q.1, δ • q.2) : EuclideanSpace ℝ (Fin 4)) := by
  have hL := depth_pos hs hs1 hq2
  set ρ := s / depth s ‖q.1‖ with hρdef
  have hρ : 0 < ρ := div_pos hs hL
  set a := Complex.exp (Complex.arg q.1 * Complex.I) with hadef
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hw : (ρ / ‖q.1‖) • q.1 = (ρ : ℂ) * a := by
    rw [hadef, Complex.real_smul]
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I q.1]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq)]
  have hP : spun s δ n q = ρ • ((a, a ^ n * (δ • q.2)) : ℂ × ℂ) := by
    have hn : ‖(ρ : ℂ) * a‖ = ρ := by
      rw [norm_mul, ha, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    rw [spun, ← hρdef, hw, hn, mul_div_cancel_left₀ _ (by exact_mod_cast hρ.ne'), Prod.smul_mk,
      Complex.real_smul, Complex.real_smul, Complex.real_smul]
    refine Prod.ext rfl ?_
    push_cast
    ring_nf
  have hv := norm_toR4_sq (a, a ^ n * (δ • q.2))
  simp only [norm_mul, norm_zpow, ha, one_zpow, one_mul, one_pow] at hv
  rw [hP, map_smul, coe_tube_eq_toR4, ← hadef, smul_smul, inversion, norm_smul,
    Real.norm_of_nonneg hρ.le, mul_pow, hv, smul_smul]
  congr 1
  have hsq : (√(1 + ‖δ • q.2‖ ^ 2))⁻¹ * (√(1 + ‖δ • q.2‖ ^ 2))⁻¹ =
      (1 + ‖δ • q.2‖ ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [mul_assoc, hsq, hρdef]
  field_simp

end Kirby.ExoticTrace

end
