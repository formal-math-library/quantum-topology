/-
The two functions of a Hopf link in space.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBall
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The two functions of a Hopf link

The zeros of `hopfFunctions` are the two circles of the Hopf link of size one, and they are simple.

## Main results

* `FurtherProofs.WebHomology.isHopfMap_hopfFunctions`: the functions have simple zeros.
* `FurtherProofs.WebHomology.mem_hopfLink_iff`: the zeros are the link.
* `FurtherProofs.WebHomology.isPreconnected_hopfFunctions`: the zeros of each are connected.
* `FurtherProofs.WebHomology.eq_zero_iff`: functions which point to the same side have the same
  zeros.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Function

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonWeb (hopfLink)

/-- A criterion for surjective derivatives: the values of the function on some lines are quadratic
polynomials. -/
private theorem surjective_fderiv {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) {x : Space}
    (h : ∀ w : ℂ, ∃ v c, ∀ t : ℝ, f (x + t • v) = f x + t • w + t ^ 2 • c) :
    Surjective (fderiv ℝ f x) := fun w => by
  obtain ⟨v, c, h⟩ := h w
  have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (f x)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const c)
  have h2 := (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (x := x) v
  exact ⟨v, HasDerivAt.unique h2 ((h1.congr_deriv (by simp)).congr_of_eventuallyEq
    (.of_forall fun t => h t))⟩

private theorem contDiff_hopfFunctions : ContDiff ℝ ∞ hopfFunctions := by
  have h1 (f g : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  exact (h1 _ _ (by fun_prop) (by fun_prop)).prodMk (h1 _ _ (by fun_prop) (by fun_prop))

private theorem hopfFunctions_fst (x : Space) : (hopfFunctions x).1 = 0 ↔
    x 2 = 0 ∧ (x 0 + 1 / 8) ^ 2 + x 1 ^ 2 = (1 / 4) ^ 2 := by
  rw [hopfFunctions, Complex.ext_iff]
  constructor
  · rintro ⟨h1 : _ = (0 : ℝ), h2 : x 2 = (0 : ℝ)⟩
    exact ⟨h2, by rw [h2] at h1; linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by show _ = (0 : ℝ); rw [h1]; linarith, h1⟩

private theorem hopfFunctions_snd (x : Space) : (hopfFunctions x).2 = 0 ↔
    x 1 = 0 ∧ (x 0 - 1 / 8) ^ 2 + x 2 ^ 2 = (1 / 4) ^ 2 := by
  rw [hopfFunctions, Complex.ext_iff]
  constructor
  · rintro ⟨h1 : _ = (0 : ℝ), h2 : x 1 = (0 : ℝ)⟩
    exact ⟨h2, by rw [h2] at h1; linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by show _ = (0 : ℝ); rw [h1]; linarith, h1⟩

/-- The functions have simple zeros and no common ones. -/
theorem isHopfMap_hopfFunctions : IsHopfMap (𝓡 3) hopfFunctions where
  contMDiff := contDiff_hopfFunctions.contMDiff
  ne_zero x h := by
    obtain ⟨h1, h2⟩ := (hopfFunctions_fst x).1 (congrArg Prod.fst h)
    obtain ⟨h3, h4⟩ := (hopfFunctions_snd x).1 (congrArg Prod.snd h)
    nlinarith
  surjective_fst {x} hx := by
    rw [mfderiv_eq_fderiv]
    refine surjective_fderiv contDiff_hopfFunctions.fst fun w => ?_
    obtain ⟨h1, h2⟩ := (hopfFunctions_fst x).1 hx
    refine ⟨!₂[-8 * w.re * (x 0 + 1 / 8), -8 * w.re * x 1, w.im],
      ⟨-(4 * w.re ^ 2 + w.im ^ 2), 0⟩, fun t => ?_⟩
    rw [hx, zero_add, Complex.ext_iff]
    constructor
    · simp [hopfFunctions, h1, Complex.smul_re, -Complex.real_smul]
      linear_combination (-(1 - 8 * t * w.re) ^ 2) * h2
    · simp [hopfFunctions, h1, Complex.smul_im, -Complex.real_smul]
  surjective_snd {x} hx := by
    rw [mfderiv_eq_fderiv]
    refine surjective_fderiv contDiff_hopfFunctions.snd fun w => ?_
    obtain ⟨h1, h2⟩ := (hopfFunctions_snd x).1 hx
    refine ⟨!₂[8 * w.re * (x 0 - 1 / 8), w.im, 8 * w.re * x 2], ⟨4 * w.re ^ 2 + w.im ^ 2, 0⟩,
      fun t => ?_⟩
    rw [hx, zero_add, Complex.ext_iff]
    constructor
    · simp [hopfFunctions, h1, Complex.smul_re, -Complex.real_smul]
      linear_combination (1 + 8 * t * w.re) ^ 2 * h2
    · simp [hopfFunctions, h1, Complex.smul_im, -Complex.real_smul]

/-- The zeros of the functions are the Hopf link of size one. -/
theorem mem_hopfLink_iff {x : Space} :
    x ∈ hopfLink 1 ↔ (hopfFunctions x).1 = 0 ∨ (hopfFunctions x).2 = 0 := by
  rw [hopfFunctions_fst, hopfFunctions_snd]
  exact Iff.rfl

/-- The Hopf link of size one lies in the ball of radius `1 / 2`. -/
theorem norm_lt_of_mem_hopfLink {x : Space} (hx : x ∈ hopfLink 1) : ‖x‖ < 1 / 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  obtain h | h := mem_hopfLink_iff.1 hx
  · obtain ⟨h1, h2⟩ := (hopfFunctions_fst x).1 h
    have h3 : -(3 / 8) ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
    rw [h1]
    linarith
  · obtain ⟨h1, h2⟩ := (hopfFunctions_snd x).1 h
    have h3 : x 0 ≤ 3 / 8 := by nlinarith [sq_nonneg (x 2)]
    rw [h1]
    linarith

/-- The two circles of the Hopf link are connected. -/
theorem isPreconnected_hopfFunctions : IsPreconnected {x | (hopfFunctions x).1 = 0} ∧
    IsPreconnected {x | (hopfFunctions x).2 = 0} := by
  have h1 := isPreconnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0 (1 / 4)
  have h2 {z : ℂ} : z ∈ Metric.sphere 0 (1 / 4) ↔ z.re ^ 2 + z.im ^ 2 = (1 / 4) ^ 2 := by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero,
      Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  constructor
  · convert h1.image (fun z : ℂ => (!₂[z.re - 1 / 8, z.im, 0] : Space))
      (Continuous.continuousOn (by fun_prop)) using 1
    ext x
    simp only [mem_ofPred_eq, hopfFunctions_fst, mem_image, h2]
    refine ⟨fun ⟨h3, h4⟩ => ⟨⟨x 0 + 1 / 8, x 1⟩, h4, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [h3]
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  · convert h1.image (fun z : ℂ => (!₂[z.re + 1 / 8, 0, z.im] : Space))
      (Continuous.continuousOn (by fun_prop)) using 1
    ext x
    simp only [mem_ofPred_eq, hopfFunctions_snd, mem_image, h2]
    refine ⟨fun ⟨h3, h4⟩ => ⟨⟨x 0 - 1 / 8, x 2⟩, h4, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> simp [h3]
    · rintro ⟨z, hz, rfl⟩
      simpa using hz

/-- If two numbers point to the same side, unless both are zero, then none is zero alone. -/
theorem eq_zero_iff {a b : ℂ} (h : a = 0 ∧ b = 0 ∨ 0 < ⟪a, b⟫) : a = 0 ↔ b = 0 :=
  ⟨fun h1 => h.elim And.right fun h2 => absurd h2 (by simp [h1]),
    fun h1 => h.elim And.left fun h2 => absurd h2 (by simp [h1])⟩

end FurtherProofs.WebHomology
