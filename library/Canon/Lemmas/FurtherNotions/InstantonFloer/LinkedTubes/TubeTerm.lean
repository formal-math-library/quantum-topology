/-
The functions of the tubes as terms of the perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Expansion
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.SecondDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CylinderTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusClasses

/-!
# The terms of the tubes

On the flat three-torus the function of a tube is a term of the perturbed Chern-Simons function.  At
the flat connection its gradient vanishes, and its Hessian is given by the integrals of the forms
round the circles of the tube.

## Main definitions

* `FurtherNotions.InstantonFloer.LinkedTubes.loop`: the integrals of a smooth pair round the circles.
* `FurtherNotions.InstantonFloer.LinkedTubes.total`: their mean value over a tube.

## Main result

* `FurtherNotions.InstantonFloer.LinkedTubes.exists_isTermOf_tube`: the term and its Hessian.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Quaternion
open Set Filter MeasureTheory InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open FurtherProofs.InstantonKnot.TorusClasses (quaternions)
open GaugeAnalysis.TwistedTorus (IsSignPeriodic componentSign coordinate bundle isOriented_atlas
  isConnection_zero dualCircle circleLift isUnfolded_oneForm)
open InstantonFloer.Admissible.TorusModel (atlas metric Torus unfold₀)
open GaugeAnalysis.CylinderExamples (densityBump density_eq_zero)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

section Axial

variable {b : FrameOneForm atlas} (hb : bundle.IsOneForm b) (μ : Fin 3)
include hb

theorem contDiff_axial : ContDiff ℝ ∞ (axial b μ) :=
  (coordinate 0).contDiff.comp (isUnfolded_oneForm hb μ).contDiff

theorem isSignPeriodic_axial : IsSignPeriodic (componentSign 0) (axial b μ) :=
  (isUnfolded_oneForm hb μ).signPeriodic 0

end Axial

section Loops

variable {f g : Fin 3 → Coord 3 → ℝ} (hf : ∀ μ, Continuous (f μ)) (hg : ∀ μ, Continuous (g μ))
  (k : Fin 2)

private theorem continuous_integrand {f : Fin 3 → Coord 3 → ℝ} (hf : ∀ μ, Continuous (f μ)) :
    Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ∑ μ, velocity k p.2 μ * f μ (point k p.2 p.1) := by
  refine continuous_finsetSum _ fun μ _ => Continuous.mul ?_ ((hf μ).comp
    ((contDiff_point k).continuous.comp (by fun_prop : Continuous
      fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.2, p.1))))
  fin_cases μ <;> simp only [velocity] <;> fun_prop

include hf in
theorem continuous_loopIntegral : Continuous (loopIntegral k f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_integrand k hf) _ _

include hf hg in
theorem loopIntegral_add (y : EuclideanSpace ℝ (Fin 2)) :
    loopIntegral k (f + g) y = loopIntegral k f y + loopIntegral k g y := by
  have h {f : Fin 3 → Coord 3 → ℝ} (hf : ∀ μ, Continuous (f μ)) :
      IntervalIntegrable (fun t => ∑ μ, velocity k t μ * f μ (point k t y)) volume 0
        (2 * Real.pi) :=
    ((continuous_integrand k hf).comp (by fun_prop : Continuous fun t : ℝ => (y, t))
      ).intervalIntegrable _ _
  rw [loopIntegral, loopIntegral, loopIntegral, ← intervalIntegral.integral_add (h hf) (h hg)]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem loopIntegral_smul (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    loopIntegral k (c • f) y = c * loopIntegral k f y := by
  rw [loopIntegral, loopIntegral, ← intervalIntegral.integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end Loops

variable {hA : ∀ i, Convex ℝ (atlas.domain i)}

/-- The one-form of a smooth pair. -/
def formOf (u : SmoothSection (quaternions hA).imaginaryPairs) : FrameOneForm atlas :=
  ((pairEquiv (I := 𝓡 3) metric isOriented_atlas hA isConnection_zero).symm u).1.2

variable (u v : SmoothSection (quaternions hA).imaginaryPairs) (k : Fin 2)

theorem isOneForm_formOf : bundle.IsOneForm (formOf u) :=
  ((pairEquiv (I := 𝓡 3) metric isOriented_atlas hA isConnection_zero).symm u).2.2

theorem toForm_formOf (p : Torus) :
    toForm (I := 𝓡 3) metric isOriented_atlas hA (formOf u) p = (u p).1.snd :=
  congrFun (toForm_ofForm (I := 𝓡 3) metric isOriented_atlas hA bundle fun p => (u p).2.2) p

/-- The integral of a smooth pair round a circle. -/
def loop (y : EuclideanSpace ℝ (Fin 2)) : ℝ := loopIntegral k (axial (formOf u)) y

theorem continuous_axial_formOf (μ : Fin 3) : Continuous (axial (formOf u) μ) :=
  (contDiff_axial (isOneForm_formOf u) μ).continuous

theorem continuous_loop : Continuous (loop u k) :=
  continuous_loopIntegral (continuous_axial_formOf u) k

theorem loop_add (y : EuclideanSpace ℝ (Fin 2)) : loop (u + v) k y = loop u k y + loop v k y := by
  rw [loop, loop, loop, ← loopIntegral_add (continuous_axial_formOf u) (continuous_axial_formOf v)]
  congr 1
  funext μ x
  simp only [axial, formOf, map_add]
  exact map_add (coordinate 0) _ _

theorem loop_smul (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : loop (c • u) k y = c * loop u k y := by
  rw [loop, loop, ← loopIntegral_smul]
  congr 1
  funext μ x
  simp only [axial, formOf, map_smul]
  exact map_smul (coordinate 0) _ _

/-- The density of the discs. -/
theorem continuous_density : Continuous (densityBump.normed volume) :=
  densityBump.contDiff_normed (n := 0) |>.continuous

/-- The total density of a smooth pair on a tube. -/
def total (k : Fin 2) : SmoothSection (quaternions hA).imaginaryPairs →ₗ[ℝ] ℝ where
  toFun u := ∫ y, loop u k y * densityBump.normed volume y
  map_add' u v := by
    have h (u : SmoothSection (quaternions hA).imaginaryPairs) :
        Integrable fun y => loop u k y * densityBump.normed volume y :=
      ((continuous_loop u k).mul continuous_density).integrable_of_hasCompactSupport
        densityBump.hasCompactSupport_normed.mul_left
    simp only [loop_add, add_mul]
    exact integral_add (h u) (h v)
  map_smul' c u := by
    simp only [loop_smul, mul_assoc, integral_const_mul]
    rfl

/-- A one-form as a pair. -/
def inr {a : Torus → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : (quaternions hA).IsConnection a) :
    SmoothSection (quaternions hA).imaginaryPairs :=
  .mk _ (fun x => ⟨WithLp.toLp 2 (0, a x), zero_mem _, ha.2 x⟩)
    (QuaternionBundle.isSmooth_imaginaryPairs.2 ⟨MetricBundle.isSmooth_zero, ha.1⟩)

theorem inner_inr {a : Torus → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternions hA).IsConnection a) :
    ⟪inr ha, u⟫ = ∫ x, ⟪a x, (u x).1.snd⟫
      ∂(frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame.volume :=
  (SmoothSection.inner_def _ _).trans (integral_congr_ae (ae_of_all _ fun _ =>
    (WithLp.prod_inner_apply _ _).trans
      ((congrArg (· + _) (inner_zero_left _)).trans (zero_add _))))

variable (hA) in
/-- **The Hessian of a tube** at the flat connection. -/
theorem exists_isTermOf_tube : ∃ S : SliceTerm (quaternions hA),
    IsTermOf metric isOriented_atlas hA [((1 : ℝ), tube dualCircle k)] circleLift isConnection_zero
      S ∧ (∀ x, S.toFun 0 x = 0) ∧ ∀ u v, ⟪S.hessianTerm (quaternions hA).isConnection_zero u, v⟫ =
        (∫ y, loop u k y * loop v k y * densityBump.normed volume y) / 2 := by
  obtain ⟨S, -, hS⟩ := exists_sliceTerm_eval (I := 𝓡 3) metric isOriented_atlas hA isConnection_zero
    circleLift [((1 : ℝ), tube dualCircle k)]
  have h0 := (quaternions hA).isConnection_zero
  have h1 (u : SmoothSection (quaternions hA).imaginaryPairs) : ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 →
      |S.function (0 + s • fun x => (u x).1.snd) - S.function 0 -
        s ^ 2 * ∫ y, loop u k y ^ 2 * densityBump.normed volume y| ≤ C * |s| ^ 3 := by
    obtain ⟨C, hC⟩ := exists_abs_eval_tube_le (L := circleLift) k (isOneForm_formOf u)
    have h2 (s : ℝ) : S.function (0 + s • fun x => (u x).1.snd) =
        (tube dualCircle k).eval circleLift (s • formOf u) := by
      have h3 : formOf (s • u) = s • formOf u := by simp only [formOf, map_smul]; rfl
      rw [hS _ ((h0.line (isConnection_snd u)).isConnection s), zero_add, zero_add, ← h3]
      simp only [InstantonWeb.Perturbation.eval, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, one_mul, add_zero]
      rfl
    have h4 := hC 0 (by simp)
    have h5 := h2 0
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sub_zero, abs_nonpos_iff] at h4
    rw [zero_smul, add_zero, eq_neg_of_add_eq_zero_left h4] at h5
    refine ⟨C, fun s hs => ?_⟩
    rw [h2, h5, sub_neg_eq_add]
    exact hC s hs
  refine ⟨(1 / 4 : ℝ) • S,
    isTermOf_smul metric isOriented_atlas hA _ circleLift isConnection_zero hS, fun x => ?_, ?_⟩
  · have h2 := SliceTerm.isConnection (S := S) h0
    obtain ⟨C, hC⟩ := h1 (inr h2)
    have h3 : ⟪inr h2, inr h2⟫ = 0 := (inner_inr _ h2).trans
      (integral_inner_toFun_eq_zero S h0 (isConnection_snd (inr h2)) hC)
    have h4 : S.toFun 0 x = 0 := congrArg
        (fun u : SmoothSection (quaternions hA).imaginaryPairs => (u x).1.snd)
        (inner_self_eq_zero.1 h3)
    exact (congrArg ((1 / 4 : ℝ) • ·) h4).trans (smul_zero _)
  · set K := ((1 / 4 : ℝ) • S).hessianTerm h0
    have h2 (u) : ⟪K u, u⟫ = (∫ y, loop u k y ^ 2 * densityBump.normed volume y) / 2 := by
      obtain ⟨C, hC⟩ := h1 u
      have h3 := integral_inner_deriv_self S h0 (isConnection_snd u) hC
      refine (inner_inr u (SliceTerm.isConnection_deriv (S := (1 / 4 : ℝ) • S) h0
        (isConnection_snd u))).trans ?_
      have h4 (x : Torus) : ⟪((1 / 4 : ℝ) • S).deriv 0 (fun y => (u y).1.snd) x, (u x).1.snd⟫ =
          1 / 4 * ⟪S.deriv 0 (fun y => (u y).1.snd) x, (u x).1.snd⟫ := real_inner_smul_left _ _ _
      simp only [h4, integral_const_mul]
      linarith
    have hi (u v : SmoothSection (quaternions hA).imaginaryPairs) : Integrable fun y =>
        loop u k y * loop v k y * densityBump.normed volume y :=
      (((continuous_loop u k).mul (continuous_loop v k)).mul
        continuous_density).integrable_of_hasCompactSupport
          densityBump.hasCompactSupport_normed.mul_left
    intro u v
    have h3 := h2 (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h2, h2,
      SliceTerm.isSymmetric_hessianTerm h0 v u, real_inner_comm (K u) v] at h3
    have h4 : ∫ y, loop (u + v) k y ^ 2 * densityBump.normed volume y =
        (∫ y, loop u k y ^ 2 * densityBump.normed volume y) +
          2 * (∫ y, loop u k y * loop v k y * densityBump.normed volume y) +
            ∫ y, loop v k y ^ 2 * densityBump.normed volume y := by
      have h5 := integral_add ((hi u u).add ((hi u v).const_mul 2)) (hi v v)
      rw [integral_add' (hi u u) ((hi u v).const_mul 2), integral_const_mul] at h5
      simp only [sq]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h5
      simp only [loop_add, Pi.add_apply]
      ring
    linarith

end FurtherNotions.InstantonFloer.LinkedTubes
