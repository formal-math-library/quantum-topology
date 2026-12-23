/-
The equation of a disc with a pole of small residue in a chart family at a hit.
-/
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Chart

/-!
# The equation of a disc with a pole

Let a number `t`, with a cut-off, be added to the second coordinate of a blow-down along a map of
the strip that is a section of a chart family at a hit.  The new map is holomorphic if the section
solves an equation of the strip whose term of order zero depends on `t`.

## Main definitions

* `SeidelSmith.poleCut c r`: the cut-off.
* `SeidelSmith.BlowDown.poleField`: the new part of the term of order zero.
* `SeidelSmith.BlowDown.poleZero`: the term of order zero.

## Main results

* `SeidelSmith.BlowDown.IsHitChart.exists_isStripCoeff`: the coefficients are those of an equation
  of the strip with the parameter `t`.
* `SeidelSmith.BlowDown.IsHitChart.toFun_equation`: the equation in the coordinates of the
  blow-down.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

/-- The distance of two points is at least the one of their times. -/
theorem abs_sub_le_distFrom (c q : ℝ × ℝ) : |q.2 - c.2| ≤ StripRep.distFrom c q := by
  have h := Complex.abs_im_le_norm (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
  rwa [Complex.sub_im, show (Complex.equivRealProd.symm q).im = q.2 by simp,
    show (Complex.equivRealProd.symm c).im = c.2 by simp] at h

/-- The cut-off about `c`: it is one at the distance `r` at most and zero at the distance `2 r` at
least. -/
def poleCut (c : ℝ × ℝ) (r : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((4 - (StripRep.distFrom c q / r) ^ 2) / 3)

theorem contDiff_poleCut (c : ℝ × ℝ) (r : ℝ) : ContDiff ℝ ∞ (poleCut c r) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => StripRep.distFrom c q ^ 2 :=
    (contDiff_norm_sq ℝ).comp (Complex.equivRealProdCLM.symm.contDiff.sub contDiff_const)
  refine Real.smoothTransition.contDiff.comp (ContDiff.div_const (contDiff_const.sub ?_) _)
  simp only [div_pow]
  exact h.div_const _

theorem poleCut_eq_one {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q ≤ r) : poleCut c r q = 1 := by
  have h1 : StripRep.distFrom c q / r ≤ 1 := (div_le_one hr).2 hq
  have h0 : 0 ≤ StripRep.distFrom c q / r := div_nonneg (norm_nonneg _) hr.le
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

theorem poleCut_eq_zero {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ}
    (hq : 2 * r ≤ StripRep.distFrom c q) : poleCut c r q = 0 := by
  have h1 : 2 ≤ StripRep.distFrom c q / r := (le_div_iff₀ hr).2 hq
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The antiholomorphic derivative of the cut-off, without the factor one half. -/
def poleSlope (c : ℝ × ℝ) (r : ℝ) (q : ℝ × ℝ) : ℂ :=
  fderiv ℝ (poleCut c r) q (1, 0) + Complex.I * fderiv ℝ (poleCut c r) q (0, 1)

theorem contDiff_poleSlope (c : ℝ × ℝ) (r : ℝ) : ContDiff ℝ ∞ (poleSlope c r) := by
  have h : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun q => (fderiv ℝ (poleCut c r) q v : ℂ) := fun v =>
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_poleCut c r).fderiv_right (by simp)).clm_apply contDiff_const)
  exact (h _).add (contDiff_const.mul (h _))

/-- The slope of the cut-off vanishes off a ring. -/
theorem poleSlope_eq_zero {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q) : poleSlope c r q = 0 := by
  have h : fderiv ℝ (poleCut c r) q = 0 := by
    rcases hq with hq | hq
    · have h1 : poleCut c r =ᶠ[𝓝 q] fun _ => 1 := by
        filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const hq]
          with q' hq' using poleCut_eq_one hr hq'.le
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
    · have h1 : poleCut c r =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [continuousAt_const.eventually_lt (continuous_distFrom c).continuousAt hq]
          with q' hq' using poleCut_eq_zero hr hq'.le
      rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  simp [poleSlope, h]

namespace BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (B : BlowDown J O f e F)

/-- The derivative of the coordinates of the blow-down, on the model space. -/
def form (x : X) : (Fin d → ℂ) →L[ℝ] F :=
  derivAt (E := Fin d → ℂ) B.toFun x

/-- The equation of the strip in the coordinates of the blow-down. -/
theorem toFun_equation {w : ℝ × ℝ → X} {q : ℝ × ℝ}
    (hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) w q) (hq : q.1 ∈ B.times)
    (hs : w q ∈ B.source) : DifferentiableAt ℝ (fun q => B.toFun (w q)) q ∧
      fderiv ℝ (fun q => B.toFun (w q)) q (1, 0) +
        Complex.I • fderiv ℝ (fun q => B.toFun (w q)) q (0, 1) =
      B.form (w q) (GLUB.flatDeriv w q (1, 0) +
        GLUB.flatPath J q.1 (w q) (GLUB.flatDeriv w q (0, 1))) := by
  have h1 := (B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds hs)).mdifferentiableAt
    (by simp)
  have h3 : HasFDerivAt (fun q => B.toFun (w q)) ((B.form (w q)).comp (GLUB.flatDeriv w q)) q :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp q hw.hasMFDerivAt)
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv, map_add]
  exact congrArg _ (B.holomorphic q.1 hq _ hs _).symm

/-- The derivative of the coordinates of the blow-down along the fibres of a chart family. -/
def fibreForm (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (a : (ℝ × ℝ) × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] F :=
  (fderiv ℝ (fun a => B.toFun (Φ a)) a).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))

/-- The part of the term of order zero that gives a pole: in the coordinates of the blow-down it is
the number `t` times the slope of the cut-off, along the vector of the second coordinate. -/
def poleField (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (c : ℝ × ℝ) (r : ℝ) (t : ℂ) (q : ℝ × ℝ) :
    Fin d → ℂ :=
  (B.fibreForm Φ (q, 0)).inverse ((t * poleSlope c r q) • B.vector)

/-- The term of order zero of the equation of a disc with a pole, with the parameter `t`. -/
def poleZero (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (c : ℝ × ℝ) (r : ℝ) : TR.ZeroCoeff d ℂ :=
  fun q z => GLUB.chartB Φ J (q, z.2) + B.poleField Φ c r z.1 q

namespace IsHitChart

variable {B} {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
include h

/-- The points near the crossing lie in the strip. -/
theorem mem_openStrip {q : ℝ × ℝ} (hq : StripRep.distFrom c q ≤ 3 * r) : q ∈ openStrip :=
  ⟨h.interior q hq, mem_univ _⟩

theorem mem_source {q : ℝ × ℝ} (hq : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ}
    (hw : w ∈ ball (0 : Fin d → ℂ) ρ) : (q, w) ∈ V ∧ Φ (q, w) ∈ B.source :=
  ⟨h.subset_source ⟨TR.openStrip_subset_strip (h.mem_openStrip hq), hw⟩,
    B.finite_subset (h.isChart.subset (h.mem_chart q hq w hw))⟩

/-- The coordinates of the blow-down are smooth in the chart family. -/
theorem contDiffAt_toFun {q : ℝ × ℝ} (hq : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ}
    (hw : w ∈ ball (0 : Fin d → ℂ) ρ) : ContDiffAt ℝ ∞ (fun a => B.toFun (Φ a)) (q, w) := by
  obtain ⟨h1, h2⟩ := h.mem_source hq hw
  exact ((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds h2)).comp (q, w)
    (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds h1))).contDiffAt

/-- The derivative along the fibres through the derivative of the coordinates. -/
theorem fibreForm_eq {q : ℝ × ℝ} (hq : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ}
    (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    B.fibreForm Φ (q, w) = (B.form (Φ (q, w))).comp (GLUB.fibreDeriv Φ (q, w)) := by
  obtain ⟨h1, h2⟩ := h.mem_source hq hw
  have h3 : HasFDerivAt (fun a => B.toFun (Φ a)) ((B.form (Φ (q, w))).comp
      (GLUB.flatDeriv Φ (q, w))) (q, w) := hasMFDerivAt_iff_hasFDerivAt.1
    (((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds h2)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (q, w) ((h.contMDiffOn.contMDiffAt
        (h.isOpen_source.mem_nhds h1)).mdifferentiableAt (by simp)).hasMFDerivAt)
  rw [fibreForm, h3.fderiv]
  rfl

/-- In the ring the derivative along the fibres is constant. -/
theorem fibreForm_eq_zero_section {q : ℝ × ℝ} (hq : r ≤ StripRep.distFrom c q)
    (hq' : StripRep.distFrom c q ≤ 2 * r) {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    B.fibreForm Φ (q, w) = B.fibreForm Φ (q, 0) := by
  obtain ⟨L, hL⟩ := h.exists_affine q hq hq'
  have key : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, B.fibreForm Φ (q, w) = L := fun w hw => by
    have h1 := ((h.contDiffAt_toFun (hq'.trans (by linarith [h.pos])) hw).differentiableAt
      (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right q w)
    exact h1.unique ((L.hasFDerivAt.const_add (B.toFun (Φ (q, 0)))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using hL w' hw'))
  rw [key w hw, key 0 (mem_ball_self h.radius_pos)]

/-- In the ring the derivative along the fibres is invertible. -/
theorem isInvertible_fibreForm {q : ℝ × ℝ} (hq : r ≤ StripRep.distFrom c q)
    (hq' : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    (B.fibreForm Φ (q, w)).IsInvertible := by
  have := B.finiteDimensional
  obtain ⟨h1, h2⟩ := h.mem_source hq' hw
  have h3 : Function.Bijective (B.form (Φ (q, w))) :=
    B.bijective_derivAt h2 (.inl (h.fst_ne_zero q hq hq' w hw))
  rw [h.fibreForm_eq hq' hw]
  exact (show (B.form (Φ (q, w))).IsInvertible from
    ⟨(LinearEquiv.ofBijective (B.form (Φ (q, w))).toLinearMap h3).toContinuousLinearEquiv,
      rfl⟩).comp (h.isInvertible _ h1)

/-- The new term in the coordinates of the blow-down. -/
theorem fibreForm_poleField {q : ℝ × ℝ} (hq : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ}
    (hw : w ∈ ball (0 : Fin d → ℂ) ρ) (t : ℂ) :
    B.fibreForm Φ (q, w) (B.poleField Φ c r t q) = (t * poleSlope c r q) • B.vector := by
  by_cases hq' : StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q
  · simp [poleField, poleSlope_eq_zero h.pos hq']
  · push Not at hq'
    rw [h.fibreForm_eq_zero_section hq'.1 hq'.2 hw, poleField,
      (h.isInvertible_fibreForm hq'.1 hq (mem_ball_self h.radius_pos)).self_apply_inverse]

omit h in
/-- The new term vanishes off the ring. -/
theorem poleField_eq_zero (hr : 0 < r) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q) (t : ℂ) :
    B.poleField Φ c r t q = 0 := by
  simp [poleField, poleSlope_eq_zero hr hq]

/-- The new term is smooth. -/
theorem contDiff_poleField : ContDiff ℝ ∞ fun a : ℂ × (ℝ × ℝ) => B.poleField Φ c r a.1 a.2 := by
  have := B.finiteDimensional
  refine contDiff_iff_contDiffAt.2 fun a => ?_
  by_cases hq : StripRep.distFrom c a.2 < r ∨ 2 * r < StripRep.distFrom c a.2
  · have hev : (fun a : ℂ × (ℝ × ℝ) => B.poleField Φ c r a.1 a.2) =ᶠ[𝓝 a] fun _ => 0 := by
      have hc := ((continuous_distFrom c).comp continuous_snd).continuousAt (x := a)
      rcases hq with hq | hq
      · filter_upwards [hc.eventually_lt continuousAt_const hq] with b hb using
          poleField_eq_zero h.pos (.inl hb) _
      · filter_upwards [continuousAt_const.eventually_lt hc hq] with b hb using
          poleField_eq_zero h.pos (.inr hb) _
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hq
    have h3 : StripRep.distFrom c a.2 ≤ 3 * r := hq.2.trans (by linarith [h.pos])
    have h1 : ContDiffAt ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => B.fibreForm Φ (a.2, 0)) a :=
      (ContDiffAt.comp a (g := fun a => fderiv ℝ (fun a => B.toFun (Φ a)) a)
        (f := fun a : ℂ × (ℝ × ℝ) => (a.2, (0 : Fin d → ℂ)))
        ((h.contDiffAt_toFun h3 (mem_ball_self h.radius_pos)).fderiv_right (by simp))
        (contDiffAt_snd.prodMk contDiffAt_const)).clm_comp contDiffAt_const
    obtain ⟨E, hE⟩ := h.isInvertible_fibreForm hq.1 h3 (mem_ball_self h.radius_pos)
    have h2 : ContDiffAt ℝ ∞ (fun a : ℂ × (ℝ × ℝ) => (B.fibreForm Φ (a.2, 0)).inverse) a :=
      ContDiffAt.comp a (g := ContinuousLinearMap.inverse) (hE ▸ contDiffAt_map_inverse E) h1
    exact h2.clm_apply ((contDiffAt_fst.mul
      ((contDiff_poleSlope c r).contDiffAt.comp a contDiffAt_snd)).smul contDiffAt_const)

/-- **The equation in the coordinates of the blow-down.** -/
theorem toFun_equation {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ q)
    (hq : StripRep.distFrom c q ≤ 3 * r) (hb : ξ q ∈ ball (0 : Fin d → ℂ) ρ) (t : ℂ) :
    DifferentiableAt ℝ (fun q => B.toFun (Φ (q, ξ q)) + (poleCut c r q * t) • B.vector) q ∧
      fderiv ℝ (fun q => B.toFun (Φ (q, ξ q)) + (poleCut c r q * t) • B.vector) q (1, 0) +
        Complex.I • fderiv ℝ (fun q => B.toFun (Φ (q, ξ q)) + (poleCut c r q * t) • B.vector) q
          (0, 1) =
      B.fibreForm Φ (q, ξ q) (fderiv ℝ ξ q (1, 0) +
        GLUB.chartA Φ J (q, ξ q) (fderiv ℝ ξ q (0, 1)) + B.poleZero Φ c r q (t, ξ q)) := by
  obtain ⟨h1, h2⟩ := h.mem_source hq hb
  have hΦ := (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds h1)).mdifferentiableAt (by simp)
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun q => Φ (q, ξ q)) q :=
    MDifferentiableAt.comp q (f := fun q => (q, ξ q)) hΦ
      (differentiableAt_id.prodMk hξ).mdifferentiableAt
  obtain ⟨h3, h4⟩ := B.toFun_equation hw (h.mem_times q hq) h2
  have h5 : HasFDerivAt (fun q => ((poleCut c r q : ℂ) * t) • B.vector)
      ((((Complex.ofRealCLM.comp (fderiv ℝ (poleCut c r) q)).smulRight t).smulRight B.vector)) q :=
    (((Complex.ofRealCLM.hasFDerivAt.comp q ((contDiff_poleCut c r).differentiable
      (by simp) q).hasFDerivAt).mul_const' t).smul_const B.vector)
  have h6 : HasFDerivAt (fun q => B.toFun (Φ (q, ξ q)) + (poleCut c r q * t) • B.vector) _ q :=
    h3.hasFDerivAt.add h5
  refine ⟨h6.differentiableAt, ?_⟩
  have hinv := h.isInvertible _ h1
  have h7 : GLUB.flatDeriv (fun q => Φ (q, ξ q)) q (1, 0) + GLUB.flatPath J q.1 (Φ (q, ξ q))
      (GLUB.flatDeriv (fun q => Φ (q, ξ q)) q (0, 1)) = GLUB.fibreDeriv Φ (q, ξ q)
        (fderiv ℝ ξ q (1, 0) + GLUB.chartA Φ J (q, ξ q) (fderiv ℝ ξ q (0, 1)) +
          GLUB.chartB Φ J (q, ξ q)) := by
    rw [GLUB.mfderiv_chart_section hΦ hξ, GLUB.mfderiv_chart_section hΦ hξ]
    simp only [GLUB.chartA, GLUB.chartB, ContinuousLinearMap.comp_apply, map_add,
      hinv.self_apply_inverse]
    abel
  rw [h7] at h4
  rw [h6.fderiv, poleZero, ← add_assoc, map_add (B.fibreForm Φ (q, ξ q)),
    h.fibreForm_poleField hq hb, h.fibreForm_eq hq hb, ContinuousLinearMap.comp_apply, ← h4]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_add, poleSlope, smul_eq_mul, mul_add, add_smul, smul_smul]
  module

/-- **The coefficients** are those of an equation of the strip with a complex parameter. -/
theorem exists_isStripCoeff [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) : ∃ R', TR.IsStripCoeff (univ : Set ℂ) ρ R'
      (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) := by
  have hab := hT.isStripCoeff_const hJ h.toIsDiscChart ℂ
  set R' := max (R + 1) (|c.2| + 3 * r) with hR'
  have hfar : ∀ q : ℝ × ℝ, R' ≤ |q.2| → ∀ t : ℂ, B.poleField Φ c r t q = 0 := fun q hq t => by
    refine poleField_eq_zero h.pos (.inr ?_) t
    linarith [abs_sub_abs_le_abs_sub q.2 c.2, (le_max_right (R + 1) _).trans hq, h.pos,
      abs_sub_le_distFrom c q]
  have hval : ∀ (q : ℝ × ℝ) (z : ℂ × (Fin d → ℂ)), R' ≤ |q.2| →
      B.poleZero Φ c r q z = TR.chartZero Φ (fun _ : ℂ => J) q z := fun q z hq =>
    (congrArg (GLUB.chartB Φ J (q, z.2) + ·) (hfar q hq z.1)).trans (add_zero _)
  refine ⟨R', ⟨isOpen_univ, h.radius_pos, hab.contDiffOn_lead, hab.contDiffOn_zero.add
    (h.contDiff_poleField.comp (contDiff_snd.fst.prodMk contDiff_fst)).contDiffOn,
    fun s hs t ht z hz => ?_, fun s hs t ht z hz => ?_, fun q hq hqR t _ => ?_⟩,
    hab.sq_lead, hab.totallyReal⟩
  · have h1 := hab.static_pos s hs t ((le_max_left _ _).trans ht) z hz
    have h2 := hab.static_pos s hs R' (le_max_left _ _) z hz
    refine ⟨h1.1.trans h2.1.symm, ?_⟩
    rw [hval (s, t) z (ht.trans (le_abs_self t)), hval (s, R') z (le_abs_self R'), h1.2, h2.2]
  · have h1 := hab.static_neg s hs t (ht.trans (neg_le_neg (le_max_left _ _))) z hz
    have h2 := hab.static_neg s hs (-R') (neg_le_neg (le_max_left _ _)) z hz
    refine ⟨h1.1.trans h2.1.symm, ?_⟩
    rw [hval (s, t) z ((le_neg_of_le_neg ht).trans (neg_le_abs t)),
      hval (s, -R') z (by rw [abs_neg]; exact le_abs_self R'), h1.2, h2.2]
  · rw [hval q (t, 0) hqR]
    exact hab.end_zero q hq ((le_max_left _ _).trans hqR) t (mem_univ _)

end IsHitChart

end BlowDown

end SeidelSmith
