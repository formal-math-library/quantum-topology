/-
A point of the sphere off a transverse curve and off the tangent lines along its link.
-/
import Canon.Lemmas.Knot.TransverseZeroSetLink
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# A pole in general position

The points of `ℂ²` that are real multiples of points where a tangent line of the curve along the
link meets the sphere make the image of three real parameters, so they have dense complement: some
point of the sphere is neither on the curve nor on such a line (`Knot.exists_pole`).
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric MvPolynomial Complex Knot.TransverseCLink

noncomputable section

namespace Knot

/-- The tangent vector `(-∂f/∂b, ∂f/∂a)` of a curve `f = 0`. -/
def curveTangent (f : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-eval x (pderiv 1 f), eval x (pderiv 0 f)]

/-- The tangent vector is killed by the differential. -/
theorem differential_curveTangent (f : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    differential f x (curveTangent f x) = 0 := by
  simp [differential, curveTangent, Fin.sum_univ_two]
  ring

/-- The squared norm of a vector of `ℂ²`. -/
def normSqSum (w : Fin 2 → ℂ) : ℝ := normSq (w 0) + normSq (w 1)

/-- Only zero has squared norm zero. -/
theorem normSqSum_ne_zero {w : Fin 2 → ℂ} (hw : w ≠ 0) : normSqSum w ≠ 0 := fun h => hw <| by
  have h' := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).1 h
  funext j
  fin_cases j
  exacts [normSq_eq_zero.1 h'.1, normSq_eq_zero.1 h'.2]

/-- A line through a point `x` of the sphere meets it again in a circle of parameters. -/
theorem exists_eq_chordParameter {x v : Fin 2 → ℂ} {c : ℂ} (hv : v ≠ 0) (hx : normSqSum x = 1)
    (hy : normSqSum (x + c • v) = 1) :
    ∃ θ : ℝ, c = conj (hermitian x v) * ((normSqSum v)⁻¹ : ℝ) * (exp (θ * I) - 1) := by
  set N := normSqSum v with hN
  set a := conj (hermitian x v) * ((N⁻¹ : ℝ) : ℂ) with ha
  have hN0 : N ≠ 0 := normSqSum_ne_zero hv
  have hexp : normSqSum (x + c • v) = normSqSum x + 2 * (c * hermitian x v).re + normSq c * N := by
    simp only [normSqSum, hN, hermitian, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im]
    ring
  have hzero : 2 * (c * hermitian x v).re + normSq c * N = 0 := by linarith
  have hca : normSq (c + a) = normSq a := by
    have h : (c * conj a).re * N = (c * hermitian x v).re := by
      simp only [ha, map_mul, Complex.conj_conj, conj_ofReal]
      rw [← mul_assoc, re_mul_ofReal, mul_assoc, inv_mul_cancel₀ hN0, mul_one]
    rw [normSq_add]
    have : (normSq c + 2 * (c * conj a).re) * N = 0 := by linear_combination hzero + 2 * h
    linarith [(mul_eq_zero.1 this).resolve_right hN0]
  by_cases ha0 : a = 0
  · rw [ha0, normSq_zero, add_zero, normSq_eq_zero] at hca
    exact ⟨0, by rw [hca, ha0, zero_mul]⟩
  refine ⟨arg ((c + a) / a), ?_⟩
  have h1 : ‖(c + a) / a‖ = 1 := by
    rw [norm_div, Complex.norm_def, Complex.norm_def, hca,
      div_self (Real.sqrt_ne_zero'.2 (normSq_pos.2 ha0))]
  have h2 := norm_mul_exp_arg_mul_I ((c + a) / a)
  rw [h1, ofReal_one, one_mul] at h2
  rw [h2]
  field_simp
  ring

variable {f : MvPolynomial (Fin 2) ℂ} {m : ℕ}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **A pole in general position.**  Some point of the sphere lies neither on the curve nor on a
tangent line to it at a point of the link. -/
theorem exists_pole (hf : IsTransverseToSphere f) (hL : ∀ i t, eval (toC2 (L i t)) f = 0)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx₀ : eval (toC2 x₀) f ≠ 0) :
    ∃ p : Fin 2 → ℂ, ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 = 1 ∧ eval p f ≠ 0 ∧
      ∀ i t, differential f (toC2 (L i t)) (toC2 (L i t) - p) ≠ 0 := by
  let x : Fin m → ℝ → Fin 2 → ℂ := fun i t => toC2 (L i t)
  let v : Fin m → ℝ → Fin 2 → ℂ := fun i t => curveTangent f (x i t)
  have hv : ∀ i t, v i t ≠ 0 := fun i t h => by
    obtain ⟨w, hw⟩ := (hf (L i t) (hL i t)).1
    refine hw ?_
    have h0 : eval (x i t) (pderiv 1 f) = 0 := neg_eq_zero.1 (congrFun h 0)
    have h1 : eval (x i t) (pderiv 0 f) = 0 := congrFun h 1
    simp only [x] at h0 h1
    simp [differential, Fin.sum_univ_two, h0, h1]
  let g : Fin m → ℝ × ℝ × ℝ → Fin 2 → ℂ := fun i q => q.2.2 • (x i q.1 +
    (conj (hermitian (x i q.1) (v i q.1)) * ((normSqSum (v i q.1))⁻¹ : ℝ) *
      (exp (q.2.1 * I) - 1)) • v i q.1)
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i => by
    have hxs : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => x i q.1 :=
      ((contDiff_toC2_link L i).of_le (by simp)).comp contDiff_fst
    have he : ∀ P : MvPolynomial (Fin 2) ℂ,
        ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => eval (x i q.1) P := fun P => by
      simpa [Function.comp_def] using
        ((contDiff_eval_toC2 P).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
          (coordsEquiv.symm.contDiff.comp hxs)
    have hvj : ∀ j, ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => v i q.1 j := fun j => by
      fin_cases j
      exacts [(he _).neg, he _]
    have hxj : ∀ j, ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => x i q.1 j := fun j => contDiff_pi.1 hxs j
    have hcj : ∀ j, ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => conj (x i q.1 j) := fun j =>
      Complex.conjCLE.contDiff.comp (hxj j)
    have hH : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => conj (hermitian (x i q.1) (v i q.1)) :=
      Complex.conjCLE.contDiff.comp (ContDiff.sum fun j _ => (hcj j).mul (hvj j))
    have hNs : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => normSqSum (v i q.1) := by
      simp only [normSqSum, Complex.normSq_eq_norm_sq]
      exact ((hvj 0).norm_sq ℝ).add ((hvj 1).norm_sq ℝ)
    have hN : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => (((normSqSum (v i q.1))⁻¹ : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hNs.inv fun q => normSqSum_ne_zero (hv i q.1))
    have hexp : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => exp (q.2.1 * I) - 1 :=
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp).sub
        contDiff_const
    exact contDiff_snd.snd.smul
      (hxs.add (((hH.mul hN).mul hexp).smul (contDiff_pi.2 hvj)))
  have hdim : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hsmall : dimH (⋃ i, Set.range (g i)) < Module.finrank ℝ (Fin 2 → ℂ) := by
    rw [dimH_iUnion, hdim]
    refine lt_of_le_of_lt (iSup_le fun i => (hg i).dimH_range_le) ?_
    simp [Module.finrank_prod]
    norm_num
  let r : (Fin 2 → ℂ) → ℝ := fun y => √(normSqSum y)
  have hx₀n : normSqSum (toC2 (x₀ : EuclideanSpace ℝ (Fin 4))) = 1 := by
    simpa [normSqSum, Complex.normSq_eq_norm_sq] using mem_sphere_iff.1 x₀.2
  have hr : Continuous r := Real.continuous_sqrt.comp
    ((continuous_normSq.comp (continuous_apply 0)).add (continuous_normSq.comp
        (continuous_apply 1)))
  have hr0 : r (toC2 (x₀ : EuclideanSpace ℝ (Fin 4))) = 1 := by simp [r, hx₀n]
  have hφ : ContinuousAt (fun y : Fin 2 → ℂ => eval ((r y)⁻¹ • y) f)
      (toC2 (x₀ : EuclideanSpace ℝ (Fin 4))) :=
    (MvPolynomial.continuous_eval f).continuousAt.comp
      ((hr.continuousAt.inv₀ (by simp [hr0])).smul continuousAt_id)
  have hev := (hφ.eventually_ne (by simpa [hr0] using hx₀)).and
    (hr.continuousAt.eventually_ne (show r (toC2 (x₀ : EuclideanSpace ℝ (Fin 4))) ≠ 0 by simp
        [hr0]))
  obtain ⟨y, ⟨hyf, hyr⟩, hy⟩ :=
    mem_closure_iff_nhds.1 (dense_compl_of_dimH_lt_finrank hsmall _) _ hev
  have hpn : normSqSum ((r y)⁻¹ • y) = 1 := by
    have h : (r y) ^ 2 = normSqSum y :=
      Real.sq_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    simp only [normSqSum, Pi.smul_apply, Complex.real_smul, normSq_mul, normSq_ofReal] at h ⊢
    field_simp
    linear_combination -h
  refine ⟨(r y)⁻¹ • y, by simpa [normSqSum, Complex.normSq_eq_norm_sq] using hpn, hyf,
    fun i t h0 => hy (Set.mem_iUnion.2 ⟨i, ?_⟩)⟩
  obtain ⟨k, hk⟩ := exists_eq_smul_of_differential_eq_zero (hf (L i t) (hL i t)).1 h0
    (differential_curveTangent f _) (hv i t)
  have hp : (r y)⁻¹ • y = x i t + (-k) • v i t := by
    rw [neg_smul, ← sub_eq_add_neg, ← hk, sub_sub_cancel]
  have hxn : normSqSum (x i t) = 1 := by
    simpa [normSqSum, Complex.normSq_eq_norm_sq] using mem_sphere_iff.1 (L i t).2
  rw [hp] at hpn
  obtain ⟨θ, hθ⟩ := exists_eq_chordParameter (hv i t) hxn hpn
  refine ⟨(t, θ, r y), ?_⟩
  show r y • (x i t + _ • v i t) = y
  rw [← hθ, ← hp, smul_inv_smul₀ hyr]

end Knot

end
