/-
A tube about the branch circle of the triple cover of the trefoil, and its squeeze.
-/
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Cover
import Canon.Lemmas.CassonGordon.Trefoil.Squeeze

/-!
# The tube about the branch circle of the triple cover

With `G` the root near one of `G² (G - 1) = -d⁶ c³ / u⁶` the triples `(d² c, i G u³, G u²)` solve
`X³ + z² + w³ = 0`.  Scaled onto the sphere they form a tube about the branch circle in which the
phase of the root is the phase of `c`; squeezing squares the radius of this tube inside the inner
radius.

## Main definitions

* `FurtherTheory.CassonGordonTau.Triple.liftPoint`: the parametrisation.

## Main results

* `FurtherTheory.CassonGordonTau.Triple.exists_liftPartialDiffeomorph`: the tube.
* `FurtherTheory.CassonGordonTau.Triple.exists_squeeze`: the squeeze.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Real
open Knot.CassonGordon.Hex (fstC sndC point fstC_point sndC_point weight weight_pos unitPoint
  unitPoint_mem scale scale_pos scale_eq contDiffAt_unitPoint contDiffAt_scale contDiff_fstC
  contDiff_sndC cusped definingFunction cutOut knot tubeRoot tubeRoot_zero tubeRoot_spec
  tubeRoot_ne_zero analyticOnNhd_tubeRoot rootRadius tubeScale tubeScale_pos tubeScale_spec
  rotation rotation_ne_zero norm_rotation contDiff_rotation tubeVal sliceScale sliceScale_pos
  sliceScale_equation sliceW_zero liftTurn innerRadius innerRadius_lt_one radialMap
  radialMap_zero radialMap_ne_zero radialMap_radialMap radialMap_eq_self contDiffAt_radialMap
  norm_radialMap_le_one)

noncomputable section

namespace FurtherTheory.CassonGordonTau.Triple

/-- The argument of the root at an angle and a disc coordinate. -/
def liftEta (q : ℂ × ℂ) : ℂ := -((tubeScale : ℂ) ^ 6 * q.2 ^ 3 / q.1 ^ 6)

/-- The first coordinate of the triple. -/
def liftZ (q : ℂ × ℂ) : ℂ := Complex.I * tubeRoot (liftEta q) * q.1 ^ 3

/-- The second coordinate of the triple. -/
def liftW (q : ℂ × ℂ) : ℂ := tubeRoot (liftEta q) * q.1 ^ 2

/-- The point of four-space and root at an angle and a disc coordinate. -/
def liftVal (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  (unitPoint (liftZ q) (liftW q),
    (rootWeight (unitPoint (liftZ q) (liftW q)) * scale (liftZ q) (liftW q) ^ 2 *
      tubeScale ^ 2 : ℝ) * q.2)

theorem norm_liftEta {q : ℂ × ℂ} (hu : ‖q.1‖ = 1) :
    ‖liftEta q‖ = tubeScale ^ 6 * ‖q.2‖ ^ 3 := by
  simp [liftEta, hu, abs_of_pos tubeScale_pos]

theorem liftEta_mem {q : ℂ × ℂ} (hu : ‖q.1‖ = 1) (hc : ‖q.2‖ < 3 / 2) :
    liftEta q ∈ ball (0 : ℂ) rootRadius := by
  rw [mem_ball_zero_iff, norm_liftEta hu]
  have h6 := pow_pos tubeScale_pos 6
  have : ‖q.2‖ ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hc.le 3
  norm_num at this
  nlinarith [tubeScale_spec.1]

theorem liftW_ne_zero {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    liftW q ≠ 0 :=
  mul_ne_zero (tubeRoot_ne_zero hη) (pow_ne_zero 2 hu)

/-- **The triple solves the equation.** -/
theorem lift_equation {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    ((tubeScale : ℂ) ^ 2 * q.2) ^ 3 + liftZ q ^ 2 + liftW q ^ 3 = 0 := by
  have h := (tubeRoot_spec hη).1
  have h2 : liftEta q * q.1 ^ 6 = -((tubeScale : ℂ) ^ 6 * q.2 ^ 3) := by
    rw [liftEta, neg_mul, div_mul_cancel₀ _ (pow_ne_zero 6 hu)]
  simp only [liftZ, liftW]
  linear_combination q.1 ^ 6 * h + h2 + (tubeRoot (liftEta q) ^ 2 * q.1 ^ 6) * Complex.I_sq

theorem liftVal_mem {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    liftVal q ∈ cutOut.rootCover 3 := by
  refine (cutOut.mem_rootCover 3).2 ⟨unitPoint_mem (.inr (liftW_ne_zero hu hη)), ?_⟩
  show (liftVal q).2 ^ 3 = definingFunction _
  have hs := rootWeight_pow_three (unitPoint (liftZ q) (liftW q))
  rw [definingFunction]
  simp only [cusped, liftVal, unitPoint, fstC_point, sndC_point] at hs ⊢
  push_cast
  linear_combination ((scale (liftZ q) (liftW q) : ℂ) ^ 6 * (tubeScale : ℂ) ^ 6 * q.2 ^ 3) * hs +
    ((weight (point ((scale (liftZ q) (liftW q) : ℂ) ^ 3 * liftZ q)
      ((scale (liftZ q) (liftW q) : ℂ) ^ 2 * liftW q)) : ℂ) *
        (scale (liftZ q) (liftW q) : ℂ) ^ 6) * lift_equation hu hη

open Classical in
/-- The tube, with a point of the branch circle as junk value outside the domain. -/
def liftPoint (q : Circle × ℂ) : Cover :=
  if h : liftEta ((q.1 : ℂ), q.2) ∈ ball (0 : ℂ) rootRadius then
    ⟨liftVal ((q.1 : ℂ), q.2), liftVal_mem (Circle.coe_ne_zero _) h⟩
  else coverLift 0

theorem coe_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    (liftPoint q : EuclideanSpace ℝ (Fin 4) × ℂ) = liftVal ((q.1 : ℂ), q.2) := by
  rw [liftPoint, dif_pos (liftEta_mem (Circle.norm_coe _) hq)]

/-- The disc coordinate back from a point of the tube. -/
def liftDisc (v : EuclideanSpace ℝ (Fin 4) × ℂ) : ℂ :=
  v.2 / ((rootWeight v.1 * tubeScale ^ 2 * ‖liftTurn v‖ ^ 2 : ℝ) : ℂ)

theorem liftTurn_liftVal {q : ℂ × ℂ} (hu : q.1 ≠ 0)
    (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    liftTurn (liftVal q) = (scale (liftZ q) (liftW q) : ℂ) * q.1 := by
  have hμ : (scale (liftZ q) (liftW q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (scale_pos (.inr (liftW_ne_zero hu hη))).ne'
  have hG := tubeRoot_ne_zero hη
  simp only [liftTurn, liftVal, unitPoint, fstC_point, sndC_point]
  simp only [liftZ, liftW] at hμ ⊢
  field_simp

theorem liftDisc_liftVal {q : ℂ × ℂ} (hu : ‖q.1‖ = 1)
    (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) : liftDisc (liftVal q) = q.2 := by
  have hu0 : q.1 ≠ 0 := fun h => by simp [h] at hu
  have hμ := scale_pos (.inr (liftW_ne_zero hu0 hη) : liftZ q ≠ 0 ∨ liftW q ≠ 0)
  rw [liftDisc, liftTurn_liftVal hu0 hη, norm_mul, hu, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hμ.le]
  simp only [liftVal]
  have hpos : 0 < rootWeight (unitPoint (liftZ q) (liftW q)) * tubeScale ^ 2 *
      scale (liftZ q) (liftW q) ^ 2 :=
    mul_pos (mul_pos (rootWeight_pos _) (pow_pos tubeScale_pos 2)) (pow_pos hμ 2)
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 hpos.ne')]
  push_cast
  ring

/-- **The tube is injective.** -/
theorem injOn_liftPoint : InjOn liftPoint ((univ : Set Circle) ×ˢ ball (0 : ℂ) (3 / 2)) := by
  rintro ⟨u, c⟩ ⟨-, hc⟩ ⟨u', c'⟩ ⟨-, hc'⟩ he
  rw [mem_ball_zero_iff] at hc hc'
  have he' := congrArg Subtype.val he
  rw [coe_liftPoint hc, coe_liftPoint hc'] at he'
  have hη : liftEta ((u : ℂ), c) ∈ ball (0 : ℂ) rootRadius := liftEta_mem (Circle.norm_coe _) hc
  have hη' : liftEta ((u' : ℂ), c') ∈ ball (0 : ℂ) rootRadius := liftEta_mem (Circle.norm_coe _) hc'
  have h1 := congrArg liftTurn he'
  rw [liftTurn_liftVal (Circle.coe_ne_zero _) hη, liftTurn_liftVal (Circle.coe_ne_zero _) hη'] at h1
  have hμ := scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero _) hη) :
    liftZ ((u : ℂ), c) ≠ 0 ∨ liftW ((u : ℂ), c) ≠ 0)
  have hμ' := scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero _) hη') :
    liftZ ((u' : ℂ), c') ≠ 0 ∨ liftW ((u' : ℂ), c') ≠ 0)
  have hn := congrArg norm h1
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg hμ'.le] at hn
  rw [← hn] at h1
  refine Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hμ.ne') h1)) ?_
  have h2 := congrArg liftDisc he'
  rwa [liftDisc_liftVal (Circle.norm_coe _) hη, liftDisc_liftVal (Circle.norm_coe _) hη'] at h2

theorem contDiffAt_liftVal {q : ℂ × ℂ} (hu : q.1 ≠ 0)
    (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) : ContDiffAt ℝ ∞ liftVal q := by
  have h6 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.1 ^ 6)⁻¹) q :=
    (contDiffAt_fst.pow 6).inv (pow_ne_zero 6 hu)
  have he : ContDiffAt ℝ ∞ liftEta q := by
    unfold liftEta
    simp only [div_eq_mul_inv]
    exact ((contDiffAt_const.mul (contDiffAt_snd.pow 3)).mul h6).neg
  have hG : ContDiffAt ℝ ∞ (fun p => tubeRoot (liftEta p)) q :=
    ((analyticOnNhd_tubeRoot _ hη).contDiffAt.restrict_scalars ℝ).comp q he
  have hz : ContDiffAt ℝ ∞ liftZ q := (contDiffAt_const.mul hG).mul (contDiffAt_fst.pow 3)
  have hw : ContDiffAt ℝ ∞ liftW q := hG.mul (contDiffAt_fst.pow 2)
  have hne : liftZ q ≠ 0 ∨ liftW q ≠ 0 := .inr (liftW_ne_zero hu hη)
  have hU : ContDiffAt ℝ ∞ (fun p => unitPoint (liftZ p) (liftW p)) q :=
    (contDiffAt_unitPoint hne).comp (f := fun p => (liftZ p, liftW p)) q (hz.prodMk hw)
  have hs : ContDiffAt ℝ ∞ (fun p => scale (liftZ p) (liftW p)) q :=
    (contDiffAt_scale hne).comp (f := fun p => (liftZ p, liftW p)) q (hz.prodMk hw)
  exact hU.prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
    ((((contDiff_rootWeight.contDiffAt).comp q hU).mul (hs.pow 2)).mul
      contDiffAt_const)).mul contDiffAt_snd)

/-- The tube in the angle. -/
def liftCurve (q : ℝ × ℂ) : Cover := liftPoint (Circle.exp q.1, q.2)

theorem coe_liftCurve {q : ℝ × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    (liftCurve q : EuclideanSpace ℝ (Fin 4) × ℂ) = liftVal (rotation q.1, q.2) := by
  rw [liftCurve, coe_liftPoint hq, Circle.coe_exp]
  rfl

theorem contDiffAt_liftVal_curve {q : ℝ × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)) q :=
  (contDiffAt_liftVal (rotation_ne_zero q.1) (liftEta_mem (norm_rotation q.1) hq)).comp
    (f := fun p : ℝ × ℂ => (rotation p.1, p.2)) q
    ((contDiff_rotation.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

theorem contMDiffAt_liftCurve {q : ℝ × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ liftCurve q := by
  have hev : ∀ᶠ p in 𝓝 q,
      (liftCurve p : EuclideanSpace ℝ (Fin 4) × ℂ) = liftVal (rotation p.1, p.2) := by
    filter_upwards [(continuous_snd.norm).continuousAt.eventually (gt_mem_nhds hq)] with p hp
    exact coe_liftCurve hp
  have h := contDiffAt_liftVal_curve hq
  refine Manifold.IsSubmersiveLevelSet.contMDiffAt_of_val (cutOut.isSubmersiveLevelSet_rootCover 3)
    Knot.CutOut.finrank_rootEq ?_ (h.contMDiffAt.congr_of_eventuallyEq hev)
  exact tendsto_subtype_rng.2 ((h.continuousAt.congr (hev.mono fun p hp => hp.symm)).tendsto)

theorem injective_fderiv_liftVal_curve {q : ℝ × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)) q) := by
  obtain ⟨t₀, c₀⟩ := q
  simp only at hq
  set F := fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)
  have hF : DifferentiableAt ℝ F (t₀, c₀) :=
    (contDiffAt_liftVal_curve (q := (t₀, c₀)) hq).differentiableAt (by simp)
  have hη : liftEta (rotation t₀, c₀) ∈ ball (0 : ℂ) rootRadius :=
    liftEta_mem (norm_rotation t₀) hq
  have hμ := scale_pos (.inr (liftW_ne_zero (rotation_ne_zero t₀) hη) :
    liftZ (rotation t₀, c₀) ≠ 0 ∨ liftW (rotation t₀, c₀) ≠ 0)
  have hw : Complex.I * sndC (F (t₀, c₀)).1 ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    simp only [F, liftVal, unitPoint, sndC_point]
    exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hμ.ne'))
      (liftW_ne_zero (rotation_ne_zero t₀) hη)
  have hturn : ContDiffAt ℝ ∞ liftTurn (F (t₀, c₀)) := by
    unfold liftTurn
    simp only [div_eq_mul_inv]
    exact (contDiff_fstC.contDiffAt.comp _ contDiffAt_fst).mul
      ((contDiffAt_const.mul (contDiff_sndC.contDiffAt.comp _ contDiffAt_fst)).inv hw)
  have hne : liftTurn (F (t₀, c₀)) ≠ 0 := by
    rw [liftTurn_liftVal (rotation_ne_zero t₀) hη]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hμ.ne') (rotation_ne_zero t₀)
  let back : EuclideanSpace ℝ (Fin 4) × ℂ → ℝ × ℂ := fun v =>
    (t₀ + (Complex.log (liftTurn v / rotation t₀)).im, liftDisc v)
  have hback : DifferentiableAt ℝ back (F (t₀, c₀)) := by
    refine DifferentiableAt.prodMk ?_ ?_
    · have hq' : DifferentiableAt ℝ (fun v => liftTurn v / rotation t₀) (F (t₀, c₀)) :=
        (hturn.differentiableAt (by simp)).mul_const _
      have hl : DifferentiableAt ℝ Complex.log (liftTurn (F (t₀, c₀)) / rotation t₀) := by
        refine (Complex.differentiableAt_log ?_).restrictScalars ℝ
        rw [liftTurn_liftVal (rotation_ne_zero t₀) hη, mul_div_assoc,
          div_self (rotation_ne_zero t₀), mul_one]
        exact Complex.ofReal_mem_slitPlane.2 hμ
      exact (DifferentiableAt.comp (g := Complex.imCLM) (F (t₀, c₀))
        Complex.imCLM.differentiableAt
          (DifferentiableAt.comp (g := Complex.log) (F (t₀, c₀)) hl hq')).const_add t₀
    · have hden : ContDiffAt ℝ ∞
          (fun v => ((rootWeight v.1 * tubeScale ^ 2 * ‖liftTurn v‖ ^ 2 : ℝ) : ℂ))
          (F (t₀, c₀)) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (((contDiff_rootWeight.contDiffAt).comp _ contDiffAt_fst).mul
            contDiffAt_const |>.mul ((hturn.norm ℝ hne).pow 2))
      have hd0 : ((rootWeight (F (t₀, c₀)).1 * tubeScale ^ 2 *
          ‖liftTurn (F (t₀, c₀))‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_pos (mul_pos (rootWeight_pos _)
          (pow_pos tubeScale_pos 2)) (pow_pos (norm_pos_iff.2 hne) 2)).ne'
      have : ContDiffAt ℝ ∞ liftDisc (F (t₀, c₀)) := by
        unfold liftDisc
        simp only [div_eq_mul_inv]
        exact contDiffAt_snd.mul (hden.inv hd0)
      exact this.differentiableAt (by simp)
  have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, c₀), back (F p) = p := by
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, c₀), ‖p.2‖ < 3 / 2 :=
      (continuous_snd.norm).continuousAt.eventually (gt_mem_nhds hq)
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, c₀), |p.1 - t₀| < π :=
      ((continuous_fst.sub continuous_const).abs).continuousAt.eventually
        (gt_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [h1, h2] with p hp hp'
    have hηp : liftEta (rotation p.1, p.2) ∈ ball (0 : ℂ) rootRadius :=
      liftEta_mem (norm_rotation p.1) hp
    refine Prod.ext ?_ (liftDisc_liftVal (norm_rotation p.1) hηp)
    show t₀ + _ = p.1
    rw [liftTurn_liftVal (rotation_ne_zero p.1) hηp, Complex.log_im, mul_div_assoc,
      show rotation p.1 / rotation t₀ = Complex.exp ((p.1 - t₀ : ℝ) * Complex.I) by
        rw [Knot.CassonGordon.Hex.rotation, Knot.CassonGordon.Hex.rotation, ← Complex.exp_sub]
        congr 1
        push_cast
        ring,
      Complex.arg_real_mul _ (scale_pos (.inr (liftW_ne_zero (rotation_ne_zero p.1) hηp))),
      Complex.arg_exp_mul_I, toIocMod_eq_self _ |>.2 ⟨by linarith [(abs_lt.1 hp').1],
        by linarith [(abs_lt.1 hp').2]⟩]
    ring
  have h := (hback.hasFDerivAt.comp (t₀, c₀) hF.hasFDerivAt).unique
    ((hasFDerivAt_id (t₀, c₀)).congr_of_eventuallyEq hev)
  intro v v' hv
  have h1 := DFunLike.congr_fun h v
  have h2 := DFunLike.congr_fun h v'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hv]

theorem isLocalDiffeomorphAt_liftCurve {q : ℝ × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ liftCurve q := by
  have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 q, ‖p.2‖ < 3 / 2 :=
    (continuous_snd.norm).continuousAt.eventually (gt_mem_nhds hq)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' q) (hev.mono fun p hp => contMDiffAt_liftCurve hp) ?_
  have hcomp := mfderiv_comp q ((cutOut.contMDiff_val 3).mdifferentiableAt (by simp)
    (x := liftCurve q)) ((contMDiffAt_liftCurve hq).mdifferentiableAt (by simp))
  have he : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      ((Subtype.val : Cover → _) ∘ liftCurve) q =
      fderiv ℝ (fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)) q := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (Subtype.val : Cover → _) ∘ liftCurve)
      (f := fun p : ℝ × ℂ => liftVal (rotation p.1, p.2))
      (hev.mono fun p hp => coe_liftCurve hp), mfderiv_eq_fderiv]
  set A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) liftCurve q
  have hA : Function.Injective A := fun v v' h => by
    refine injective_fderiv_liftVal_curve hq ?_
    rw [← he, hcomp]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      (Subtype.val : Cover → _) (liftCurve q)) h
  exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hA⟩

theorem isLocalDiffeomorphAt_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ liftPoint q := by
  obtain ⟨u, c⟩ := q
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map Circle.exp id)
    (ψ := liftPoint) (w := (t, c))
    ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (t, c)) ?_
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact isLocalDiffeomorphAt_liftCurve (q := (t, c)) hq

/-- **The tube.** -/
theorem exists_liftPartialDiffeomorph :
    ∃ ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) Cover ∞,
      ν.source = (univ : Set Circle) ×ˢ ball (0 : ℂ) (3 / 2) ∧
        ν.target = liftPoint '' ((univ : Set Circle) ×ˢ ball (0 : ℂ) (3 / 2)) ∧
          (ν : Circle × ℂ → Cover) = liftPoint :=
  Manifold.exists_partialDiffeomorph_of_injOn
    (fun _ hq => isLocalDiffeomorphAt_liftPoint (mem_ball_zero_iff.1 hq.2)) injOn_liftPoint
    (isOpen_univ.prod isOpen_ball)

/-- The root vanishes exactly on the core. -/
theorem liftPoint_snd_eq_zero_iff {q : Circle × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    (liftPoint q : EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0 ↔ q.2 = 0 := by
  rw [coe_liftPoint hq]
  have hμ := scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero q.1)
    (liftEta_mem (q := ((q.1 : ℂ), q.2)) (Circle.norm_coe _) hq)) :
      liftZ ((q.1 : ℂ), q.2) ≠ 0 ∨ liftW ((q.1 : ℂ), q.2) ≠ 0)
  simp [liftVal, hμ.ne', tubeScale_pos.ne', (rootWeight_pos _).ne']

/-- **The core lifts the knot.** -/
theorem liftPoint_zero (t : ℝ) :
    (liftPoint (Circle.exp t, 0) : EuclideanSpace ℝ (Fin 4) × ℂ) = (tubeVal (t, 0), 0) := by
  have hz : liftVal (rotation t, 0) = (tubeVal (t, 0), 0) := by
    have hs : scale (Complex.I * rotation t ^ 3) (rotation t ^ 2) = sliceScale 0 := by
      refine scale_eq (sliceScale_pos 0) ?_
      have := sliceScale_equation 0
      simp only [sliceW_zero, map_one, mul_one] at this
      simp only [map_mul, map_pow, Complex.normSq_I, Complex.normSq_eq_norm_sq (rotation t),
        norm_rotation, one_pow, mul_one]
      exact this
    simp only [liftVal, liftZ, liftW, liftEta, mul_zero, zero_div, neg_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tubeRoot_zero, mul_one, one_mul, unitPoint,
      tubeVal, sliceW_zero, hs]
    simp [mul_assoc]
  rw [coe_liftPoint (by simp), Circle.coe_exp]
  exact hz

/-- Every point of the branch circle lies on the core. -/
theorem exists_liftPoint_zero_eq {x : Cover} (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0) :
    ∃ u, liftPoint (u, 0) = x := by
  have hc : cutOut.proj 3 x ∈ knot.carrier := (cutOut.proj_mem_carrier_iff 3 x).2 hx
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
  refine ⟨Circle.exp t, Subtype.ext ?_⟩
  rw [liftPoint_zero]
  exact Prod.ext (congrArg Subtype.val ht) hx.symm

/-- The squeeze of the logarithm of the radius. -/
def logSqueeze (L : ℝ) : ℝ := L * (2 - Real.smoothTransition (L + 1))

theorem logSqueeze_of_le {L : ℝ} (h : L ≤ -1) : logSqueeze L = 2 * L := by
  rw [logSqueeze, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem logSqueeze_of_nonneg {L : ℝ} (h : 0 ≤ L) : logSqueeze L = L := by
  rw [logSqueeze, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_logSqueeze : ContDiff ℝ ∞ logSqueeze :=
  contDiff_id.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))

theorem deriv_logSqueeze_pos (L : ℝ) : 0 < deriv logSqueeze L := by
  set s := Real.smoothTransition
  have hs : HasDerivAt (fun x => s (x + 1)) (deriv s (L + 1)) L :=
    HasDerivAt.comp_add_const L 1
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  have hd : HasDerivAt logSqueeze (2 - s (L + 1) + L * -(deriv s (L + 1))) L := by
    exact ((hasDerivAt_id' L).fun_mul (hs.const_sub 2)).congr_deriv (by ring)
  rw [hd.deriv]
  have h1 := Real.smoothTransition.le_one (L + 1)
  rcases le_or_gt L 0 with hL | hL
  · have h2 : 0 ≤ deriv s (L + 1) := Real.smoothTransition.monotone.deriv_nonneg
    nlinarith
  · have h0 : deriv s (L + 1) = 0 := by
      have he : s =ᶠ[𝓝 (L + 1)] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (show (1 : ℝ) < L + 1 by linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
    rw [h0]
    linarith

theorem strictMono_logSqueeze : StrictMono logSqueeze :=
  strictMono_of_deriv_pos deriv_logSqueeze_pos

theorem surjective_logSqueeze : Function.Surjective logSqueeze := fun y => by
  obtain ⟨L, -, hL⟩ := intermediate_value_Icc (a := -|y| - 1) (b := |y| + 1)
    (by linarith [abs_nonneg y]) contDiff_logSqueeze.continuous.continuousOn
    (show y ∈ Icc (logSqueeze (-|y| - 1)) (logSqueeze (|y| + 1)) by
      rw [logSqueeze_of_le (by linarith [abs_nonneg y]),
        logSqueeze_of_nonneg (by linarith [abs_nonneg y])]
      constructor <;> linarith [abs_nonneg y, neg_abs_le y, le_abs_self y])
  exact ⟨L, hL⟩

/-- The inverse of the squeeze of the logarithm. -/
def logUnsqueeze : ℝ → ℝ := Function.invFun logSqueeze

theorem logUnsqueeze_logSqueeze (L : ℝ) : logUnsqueeze (logSqueeze L) = L :=
  Function.leftInverse_invFun strictMono_logSqueeze.injective L

theorem logSqueeze_logUnsqueeze (y : ℝ) : logSqueeze (logUnsqueeze y) = y :=
  Function.invFun_eq (surjective_logSqueeze y)

theorem contDiff_logUnsqueeze : ContDiff ℝ ∞ logUnsqueeze := by
  let h : ℝ ≃ₜ ℝ :=
    (strictMono_logSqueeze.orderIsoOfSurjective _ surjective_logSqueeze).toHomeomorph
  have hh : (h : ℝ → ℝ) = logSqueeze := rfl
  have hsymm : (h.symm : ℝ → ℝ) = logUnsqueeze := funext fun y =>
    strictMono_logSqueeze.injective (by
      rw [logSqueeze_logUnsqueeze, ← congrFun hh, h.apply_symm_apply])
  rw [← hsymm]
  refine h.contDiff_symm_deriv (f' := deriv logSqueeze) (fun x => (deriv_logSqueeze_pos x).ne')
    (fun x => ?_) (hh ▸ contDiff_logSqueeze)
  rw [hh]
  exact (contDiff_logSqueeze.differentiable (by simp) x).hasDerivAt

theorem logUnsqueeze_of_nonneg {L : ℝ} (h : 0 ≤ L) : logUnsqueeze L = L := by
  conv_lhs => rw [← logSqueeze_of_nonneg h]
  exact logUnsqueeze_logSqueeze L

theorem logUnsqueeze_nonpos {L : ℝ} (h : L ≤ 0) : logUnsqueeze L ≤ 0 := by
  by_contra! hL
  have := strictMono_logSqueeze hL
  rw [logSqueeze_logUnsqueeze, logSqueeze_of_nonneg le_rfl] at this
  linarith

theorem logSqueeze_nonpos {L : ℝ} (h : L ≤ 0) : logSqueeze L ≤ 0 :=
  (strictMono_logSqueeze.monotone h).trans (logSqueeze_of_nonneg le_rfl).le

theorem norm_radialMap_lt {f : ℝ → ℝ} (hf : ∀ L ≤ 0, f L ≤ 0) (hf' : ∀ L, 0 ≤ L → f L = L)
    {c : ℂ} (h : ‖c‖ < 3 / 2) : ‖radialMap f c‖ < 3 / 2 := by
  rcases le_or_gt ‖c‖ 1 with h1 | h1
  · exact (norm_radialMap_le_one hf h1).trans_lt (by norm_num)
  · rwa [radialMap_eq_self f (hf' _ (Real.log_nonneg h1.le))]

/-- The tube as a partial diffeomorphism. -/
def liftTube : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) Cover ∞ :=
  exists_liftPartialDiffeomorph.choose

theorem liftTube_source : liftTube.source = (univ : Set Circle) ×ˢ ball (0 : ℂ) (3 / 2) :=
  exists_liftPartialDiffeomorph.choose_spec.1

theorem coe_liftTube : (liftTube : Circle × ℂ → Cover) = liftPoint :=
  exists_liftPartialDiffeomorph.choose_spec.2.2

theorem mem_liftTube_source {q : Circle × ℂ} (hq : ‖q.2‖ < 3 / 2) : q ∈ liftTube.source := by
  rw [liftTube_source]
  exact ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩

theorem liftPoint_mem_target {q : Circle × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    liftPoint q ∈ liftTube.target := by
  rw [← coe_liftTube]
  exact liftTube.map_source (mem_liftTube_source hq)

theorem liftTube_symm_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 3 / 2) :
    liftTube.symm (liftPoint q) = q := by
  rw [← coe_liftTube]
  exact liftTube.left_inv (mem_liftTube_source hq)

theorem exists_eq_liftPoint {x : Cover} (hx : x ∈ liftTube.target) :
    ∃ q : Circle × ℂ, ‖q.2‖ < 3 / 2 ∧ liftPoint q = x := by
  refine ⟨liftTube.symm x, ?_, ?_⟩
  · have := liftTube.map_target hx
    rw [liftTube_source] at this
    exact mem_ball_zero_iff.1 this.2
  · rw [← coe_liftTube]
    exact liftTube.right_inv hx

open Classical in
/-- A radial map in the tube, extended by the identity. -/
def tubeExtend (f : ℝ → ℝ) (x : Cover) : Cover :=
  if x ∈ liftTube.target ∧ ‖(liftTube.symm x).2‖ ≤ 1 then
    liftPoint ((liftTube.symm x).1, radialMap f (liftTube.symm x).2)
  else x

theorem tubeExtend_liftPoint {f : ℝ → ℝ} (hf : ∀ L, 0 ≤ L → f L = L) {q : Circle × ℂ}
    (hq : ‖q.2‖ < 3 / 2) : tubeExtend f (liftPoint q) = liftPoint (q.1, radialMap f q.2) := by
  rcases le_or_gt ‖q.2‖ 1 with h | h
  · rw [tubeExtend, liftTube_symm_liftPoint hq, if_pos ⟨liftPoint_mem_target hq, h⟩]
  · rw [tubeExtend, liftTube_symm_liftPoint hq, if_neg fun h' => h.not_ge h'.2,
      radialMap_eq_self f (hf _ (Real.log_nonneg h.le))]

theorem tubeExtend_of_notMem {f : ℝ → ℝ} {x : Cover} (hx : x ∉ liftTube.target) :
    tubeExtend f x = x := if_neg fun h => hx h.1

theorem tubeExtend_snd_ne_zero {f : ℝ → ℝ} (hf : ∀ L ≤ 0, f L ≤ 0)
    (hf' : ∀ L, 0 ≤ L → f L = L) {x : Cover}
    (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0) :
    (tubeExtend f x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0 := by
  by_cases ht : x ∈ liftTube.target
  · obtain ⟨q, hq, rfl⟩ := exists_eq_liftPoint ht
    rw [tubeExtend_liftPoint hf' hq, Ne,
      liftPoint_snd_eq_zero_iff (q := (q.1, radialMap f q.2)) (norm_radialMap_lt hf hf' hq)]
    exact radialMap_ne_zero f fun h => hx ((liftPoint_snd_eq_zero_iff hq).2 h)
  · rwa [tubeExtend_of_notMem ht]

theorem tubeExtend_tubeExtend {f g : ℝ → ℝ} (h : ∀ L, f (g L) = L)
    (hg : ∀ L ≤ 0, g L ≤ 0) (hg' : ∀ L, 0 ≤ L → g L = L) (hf' : ∀ L, 0 ≤ L → f L = L)
    (x : Cover) : tubeExtend f (tubeExtend g x) = x := by
  by_cases ht : x ∈ liftTube.target
  · obtain ⟨q, hq, rfl⟩ := exists_eq_liftPoint ht
    rw [tubeExtend_liftPoint hg' hq,
      tubeExtend_liftPoint hf' (q := (q.1, radialMap g q.2)) (norm_radialMap_lt hg hg' hq),
      radialMap_radialMap f g h]
  · rw [tubeExtend_of_notMem ht, tubeExtend_of_notMem ht]

theorem contMDiffAt_tubeExtend {f : ℝ → ℝ} (hfs : ContDiff ℝ ∞ f) (hf : ∀ L ≤ 0, f L ≤ 0)
    (hf' : ∀ L, 0 ≤ L → f L = L) {x : Cover}
    (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (tubeExtend f) x := by
  by_cases ht : x ∈ liftTube.target
  · obtain ⟨q, hq, rfl⟩ := exists_eq_liftPoint ht
    have hc : q.2 ≠ 0 := fun h => hx ((liftPoint_snd_eq_zero_iff hq).2 h)
    have hev : tubeExtend f =ᶠ[𝓝 (liftPoint q)]
        liftTube ∘ Prod.map id (radialMap f) ∘ liftTube.symm := by
      filter_upwards [liftTube.open_target.mem_nhds (liftPoint_mem_target hq)] with y hy
      obtain ⟨q', hq', rfl⟩ := exists_eq_liftPoint hy
      rw [tubeExtend_liftPoint hf' hq', Function.comp_apply, Function.comp_apply,
        liftTube_symm_liftPoint hq', coe_liftTube]
      rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ liftTube.symm (liftPoint q) :=
      liftTube.contMDiffOn_invFun.contMDiffAt
        (liftTube.open_target.mem_nhds (liftPoint_mem_target hq))
    have h2 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (Prod.map id (radialMap f)) (liftTube.symm (liftPoint q)) := by
      rw [liftTube_symm_liftPoint hq]
      exact contMDiffAt_id.prodMap (x := q.1) (y := q.2) (contDiffAt_radialMap hfs hc).contMDiffAt
    have h3 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ liftTube
        (Prod.map id (radialMap f) (liftTube.symm (liftPoint q))) := by
      refine liftTube.contMDiffOn_toFun.contMDiffAt (liftTube.open_source.mem_nhds ?_)
      rw [liftTube_symm_liftPoint hq]
      exact mem_liftTube_source (q := Prod.map id (radialMap f) q)
        (norm_radialMap_lt hf hf' hq)
    exact h3.comp (liftPoint q) (h2.comp (liftPoint q) h1)
  · have hK : IsClosed (liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) := by
      refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_).isClosed
      rw [← coe_liftTube]
      exact liftTube.contMDiffOn_toFun.continuousOn.mono fun q hq =>
        mem_liftTube_source
          ((mem_closedBall_zero_iff.1 hq.2).trans_lt (by norm_num : (1 : ℝ) < 3 / 2))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨q, hq, he⟩ => ht (he ▸ liftPoint_mem_target
      ((mem_closedBall_zero_iff.1 hq.2).trans_lt (by norm_num : (1 : ℝ) < 3 / 2)))] with y hy
    refine if_neg fun h => hy ⟨liftTube.symm y, ⟨mem_univ _, mem_closedBall_zero_iff.2 h.2⟩, ?_⟩
    rw [← coe_liftTube]
    exact liftTube.right_inv h.1

/-- **The squeeze.** -/
theorem exists_squeeze : ∃ R : PartialDiffeomorph (𝓡 3) (𝓡 3) Cover Cover ∞,
    R.source = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0} ∧
      R.target = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0} ∧
        (∀ (u : Circle) (c : ℂ), ‖c‖ ≤ innerRadius →
          R (liftPoint (u, c)) = liftPoint (u, ‖c‖ • c)) ∧
        ∀ x ∉ liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1), R x = x := by
  have hs : ∀ L, 0 ≤ L → logSqueeze L = L := fun L => logSqueeze_of_nonneg
  have hu : ∀ L, 0 ≤ L → logUnsqueeze L = L := fun L => logUnsqueeze_of_nonneg
  refine ⟨{ toFun := tubeExtend logSqueeze
            invFun := tubeExtend logUnsqueeze
            source := {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
            target := {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
            map_source' := fun x hx => tubeExtend_snd_ne_zero (fun L => logSqueeze_nonpos) hs hx
            map_target' := fun x hx => tubeExtend_snd_ne_zero (fun L => logUnsqueeze_nonpos) hu hx
            left_inv' := fun x _ => tubeExtend_tubeExtend logUnsqueeze_logSqueeze
              (fun L => logSqueeze_nonpos) hs hu x
            right_inv' := fun x _ => tubeExtend_tubeExtend logSqueeze_logUnsqueeze
              (fun L => logUnsqueeze_nonpos) hu hs x
            open_source := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
            open_target := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
            contMDiffOn_toFun := fun x hx => (contMDiffAt_tubeExtend contDiff_logSqueeze
              (fun L => logSqueeze_nonpos) hs hx).contMDiffWithinAt
            contMDiffOn_invFun := fun x hx => (contMDiffAt_tubeExtend contDiff_logUnsqueeze
              (fun L => logUnsqueeze_nonpos) hu hx).contMDiffWithinAt }, rfl, rfl,
    fun u c hc => ?_, fun x hx => if_neg fun h => hx
      ⟨liftTube.symm x, ⟨mem_univ _, mem_closedBall_zero_iff.2 h.2⟩, ?_⟩⟩
  show tubeExtend logSqueeze _ = _
  rw [tubeExtend_liftPoint hs (q := (u, c))
    ((hc.trans_lt innerRadius_lt_one).trans (by norm_num : (1 : ℝ) < 3 / 2))]
  refine congrArg (fun z => liftPoint (u, z)) ?_
  rcases eq_or_ne c 0 with rfl | h0
  · simp [radialMap_zero]
  have hn : 0 < ‖c‖ := norm_pos_iff.2 h0
  have hl : Real.log ‖c‖ ≤ -1 := (Real.log_le_iff_le_exp hn).2 hc
  rw [radialMap, logSqueeze_of_le hl,
    show 2 * Real.log ‖c‖ = ((2 : ℕ) : ℝ) * Real.log ‖c‖ by simp,
    Real.exp_nat_mul, Real.exp_log hn]
  · congr 1
    field_simp
  · rw [← coe_liftTube]
    exact liftTube.right_inv h.1

end FurtherTheory.CassonGordonTau.Triple
