/-
A direction in which the segments from finitely many points meet given surfaces transversally.
-/
import Canon.Lemmas.Port.Analysis.MorseSard
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A general direction

By Sard's theorem some slope is a regular value of all the slopes seen from finitely many points
and differs from those of the lines through two of them.

## Main result

* `FloerLinks.GrigsbyNi.exists_direction`
-/

open Set Filter Function MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- The signed distance of a point from the line through `P` in the unit direction `e`. -/
def lineDist (e P v : ℂ) : ℝ := ((v - P) * conj e).im

/-- **A general direction**: a unit direction such that no two of the points are on one line in
that direction and, where a map of the plane takes a point of a ray from one of the points in that
direction, its distance from the ray has no critical point. -/
theorem exists_direction {ι κ : Type*} [Finite ι] [Finite κ] (φ : κ → ℂ → ℂ)
    (hφ : ∀ c, ContDiff ℝ ∞ (φ c)) (P : ι → ℂ) (hP : Injective P) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ (∀ k l, lineDist e (P k) (P l) = 0 → k = l) ∧
      ∀ c k z, (∃ x : ℝ, 0 < x ∧ φ c z = P k + x • e) →
        fderiv ℝ (fun y => lineDist e (P k) (φ c y)) z ≠ 0 := by
  let U : κ × ι → Set ℂ := fun p => {z | 0 < (φ p.1 z - P p.2).re}
  let f : κ × ι → ℂ → ℝ := fun p z => (φ p.1 z - P p.2).im / (φ p.1 z - P p.2).re
  have hU : ∀ p, IsOpen (U p) := fun p =>
    isOpen_lt continuous_const (Complex.continuous_re.comp ((hφ p.1).continuous.sub continuous_const))
  have hfs : ∀ p, ContDiffOn ℝ ∞ (f p) (U p) := fun p =>
    ((Complex.imCLM.contDiff.comp ((hφ p.1).sub contDiff_const)).contDiffOn).div
      (Complex.reCLM.contDiff.comp ((hφ p.1).sub contDiff_const)).contDiffOn
      fun z hz => ne_of_gt hz
  let bad : Set ℝ := (⋃ p, f p '' {z ∈ U p | fderiv ℝ (f p) z = 0}) ∪
    range fun p : ι × ι => (P p.2 - P p.1).im / (P p.2 - P p.1).re
  have hbad : volume bad = 0 := measure_union_null
    (measure_iUnion_null fun p => Port.volume_image_critical_eq_zero (hU p) (hfs p))
    ((finite_range _).measure_zero _)
  obtain ⟨m, hm⟩ : ∃ m, m ∉ bad := by
    by_contra! hall
    rw [eq_univ_of_forall hall] at hbad
    simp at hbad
  set r : ℝ := √(1 + m ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  set e : ℂ := ⟨r⁻¹, r⁻¹ * m⟩
  have hen : ‖e‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show r⁻¹ * r⁻¹ + r⁻¹ * m * (r⁻¹ * m) = 1 from ?_,
      Real.sqrt_one]
    have : r ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
    field_simp
    linarith
  have hdist : ∀ Q v, lineDist e Q v = r⁻¹ * ((v - Q).im - m * (v - Q).re) := fun Q v => by
    simp [lineDist, e, Complex.mul_im]
    ring
  refine ⟨e, hen, fun k l h0 => by_contra fun hne => ?_, fun c k z ⟨x, hx, hz⟩ hd => hm ?_⟩
  · rw [hdist] at h0
    have h1 : (P l - P k).im = m * (P l - P k).re := by
      have := (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hr0.ne')
      linarith
    have h2 : (P l - P k).re ≠ 0 := fun hre => by
      rw [hre, mul_zero] at h1
      exact hne (hP (sub_eq_zero.1 (Complex.ext hre h1)).symm)
    exact hm (Or.inr ⟨(k, l), by
      show (P l - P k).im / (P l - P k).re = m
      rw [h1, mul_div_cancel_right₀ _ h2]⟩)
  set v := fun y => φ c y - P k
  have hv : v z = x • e := by simp [v, hz]
  have hre : 0 < (v z).re := by
    rw [hv, Complex.smul_re, smul_eq_mul]
    exact mul_pos hx (inv_pos.2 hr0)
  have him : (v z).im = m * (v z).re := by
    rw [hv]
    simp [e]
    ring
  have hvd : HasFDerivAt v (fderiv ℝ v z) z :=
    (((hφ c).sub contDiff_const).differentiable (by simp) z).hasFDerivAt
  set A := Complex.imCLM.comp (fderiv ℝ v z) - m • Complex.reCLM.comp (fderiv ℝ v z)
  have hA : A = 0 := by
    have h2 : HasFDerivAt (fun y => r⁻¹ * ((v y).im - m * (v y).re)) (r⁻¹ • A) z :=
      ((Complex.imCLM.hasFDerivAt.comp z hvd).sub
        ((Complex.reCLM.hasFDerivAt.comp z hvd).const_mul m)).const_mul r⁻¹
    rw [show (fun y => lineDist e (P k) (φ c y)) = fun y => r⁻¹ * ((v y).im - m * (v y).re) from
      funext fun y => hdist (P k) (φ c y), h2.fderiv] at hd
    exact (smul_eq_zero.1 hd).resolve_left (inv_ne_zero hr0.ne')
  refine Or.inl (mem_iUnion.2 ⟨(c, k), z, ⟨hre, ?_⟩, ?_⟩)
  · have h1 : HasFDerivAt (f (c, k)) _ z :=
      (Complex.imCLM.hasFDerivAt.comp z hvd).mul
        ((hasDerivAt_inv hre.ne').comp_hasFDerivAt z (Complex.reCLM.hasFDerivAt.comp z hvd))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y => div_eq_mul_inv _ _)
    rw [h1.fderiv]
    refine ContinuousLinearMap.ext fun u => ?_
    have h3 : (fderiv ℝ v z u).im - m * (fderiv ℝ v z u).re = 0 := DFunLike.congr_fun hA u
    simp [him]
    field_simp
    linarith [h3]
  · show (v z).im / (v z).re = m
    rw [him, mul_div_cancel_right₀ _ hre.ne']

end GrigsbyNi

end FloerLinks
