/-
Polar charts of the solid tori of a tube.
-/
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Polar charts of a tube

A tube of a link parametrizes a neighbourhood of each component by `ℝ × ℂ`, with a circle
coordinate and a disc coordinate.  Charts near a boundary torus are written with polar
coordinates in the disc: the point `(x, y, s)` of `ℝ × ℝ × ℝ` goes to the point with the circle
coordinate `x` and the disc coordinate `(a + b s) e^{iy}`, for real numbers `a` and `b`.  This file
proves that such a chart is smooth, computes its differential, and shows that the chart and its
differential are unchanged when `x` or `y` is shifted by a multiple of `2π`, and that two points
with the same image, at positive moduli, differ by such shifts.

## Main definitions and results

* `Knot.Tube.polarMap a b`: the map `(x, y, s) ↦ (x, (a + b s) e^{iy})` of `ℝ × ℝ × ℝ` to `ℝ × ℂ`.
* `Knot.Tube.fderiv_polarMap`: its differential.
* `Knot.Tube.mfderiv_comp_polarMap`: the chain rule for a polar chart of a tube.
* `Knot.Tube.mfderiv_comp_polarMap_add_int_mul`: the differential of a polar chart is periodic.
* `Knot.Tube.exists_int_of_comp_polarMap_eq`: the points of a polar chart with a given image.
* `Knot.Tube.mfderiv_comp_polarMap_injective`: the differential of a polar chart is injective
  away from the core.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.Tube

/-- The polar map `(x, y, s) ↦ (x, (a + b s) e^{iy})` from `ℝ × ℝ × ℝ` to `ℝ × ℂ`. -/
def polarMap (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (p.1, ((a + b * p.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I))

/-- The polar map is smooth. -/
theorem contDiff_polarMap (a b : ℝ) : ContDiff ℝ ∞ (polarMap a b) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => a + b * p.2.2 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := by fun_prop
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((a + b * p.2.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h1
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Complex.exp ((p.2.1 : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const).cexp
  exact contDiff_fst.prodMk (h3.mul h4)

/-- The differential of a map between normed spaces in a direction `v` is the derivative of the
map along the line through the point in the direction `v`. -/
theorem fderiv_apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p v : E} {d : F}
    (hf : DifferentiableAt ℝ f p) (h : HasDerivAt (fun s : ℝ => f (p + s • v)) d 0) :
    fderiv ℝ f p v = d := by
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hl).unique h

/-- The differential of the polar map at the point `(x, y, s)`: the vector `(v₁, v₂, v₃)` goes to
`(v₁, b v₃ e^{iy} + (a + b s) e^{iy} (v₂ i))`. -/
theorem fderiv_polarMap (a b : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (polarMap a b) p v =
      (v.1, ((b * v.2.2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I) +
        ((a + b * p.2.2 : ℝ) : ℂ) *
          (Complex.exp (p.2.1 * Complex.I) * ((v.2.1 : ℂ) * Complex.I))) := by
  refine fderiv_apply_eq_of_hasDerivAt ((contDiff_polarMap a b).differentiable (by simp) p) ?_
  have h1 : HasDerivAt (fun s : ℝ => p.1 + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have h2 : HasDerivAt (fun s : ℝ => ((a + b * (p.2.2 + s * v.2.2) : ℝ) : ℂ))
      ((b * v.2.2 : ℝ) : ℂ) 0 := by
    have h : HasDerivAt (fun s : ℝ => a + b * (p.2.2 + s * v.2.2)) (b * v.2.2) 0 := by
      simpa using
        ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2).const_mul b).const_add a
    exact h.ofReal_comp
  have h3 : HasDerivAt (fun s : ℝ => Complex.exp (((p.2.1 + s * v.2.1 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (p.2.1 * Complex.I) * ((v.2.1 : ℂ) * Complex.I)) 0 := by
    have h : HasDerivAt (fun s : ℝ => p.2.1 + s * v.2.1) v.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
    have h' := (h.ofReal_comp.mul_const Complex.I).cexp
    simpa using h'
  refine (HasDerivAt.prodMk h1 (HasDerivAt.mul h2 h3)).congr_deriv ?_
  simp

/-- The polar map is unchanged, up to a shift of the circle coordinate, when the first two
coordinates are shifted by integer multiples of `2π`. -/
theorem polarMap_add_int_mul (a b : ℝ) (k m : ℤ) (p : ℝ × ℝ × ℝ) :
    polarMap a b (p + (k * (2 * Real.pi), m * (2 * Real.pi), 0)) =
      ((polarMap a b p).1 + k * (2 * Real.pi), (polarMap a b p).2) := by
  unfold polarMap
  refine Prod.ext rfl ?_
  have h : Complex.exp (((p.2.1 + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((p.2.1 : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  simp only [Prod.snd_add, Prod.fst_add, add_zero]
  rw [h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)

/-- A polar chart of a tube is unchanged when the first two coordinates are shifted by integer
multiples of `2π`. -/
theorem comp_polarMap_add_int_mul (i : Fin n) (a b : ℝ) (k m : ℤ) (p : ℝ × ℝ × ℝ) :
    T i (polarMap a b (p + (k * (2 * Real.pi), m * (2 * Real.pi), 0))) = T i (polarMap a b p) := by
  rw [polarMap_add_int_mul, T.apply_add_int_mul]

/-- The polar map is differentiable as a map of manifolds. -/
theorem mdifferentiableAt_polarMap (a b : ℝ) (p : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (polarMap a b) p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ((contDiff_polarMap a b).differentiable (by simp) p).mdifferentiableAt

/-- A polar chart of a tube is differentiable. -/
theorem mdifferentiableAt_comp_polarMap (i : Fin n) (a b : ℝ) (p : ℝ × ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap a b q)) p :=
  ((T.contMDiff i).mdifferentiable (by simp) (polarMap a b p)).comp p
    (mdifferentiableAt_polarMap a b p)

/-- The chain rule for a polar chart of a tube. -/
theorem mfderiv_comp_polarMap (i : Fin n) (a b : ℝ) (p v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap a b q)) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (polarMap a b p)
        (fderiv ℝ (polarMap a b) p v) := by
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (T i ∘ polarMap a b) p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (polarMap a b p)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (polarMap a b) p) :=
    mfderiv_comp p ((T.contMDiff i).mdifferentiable (by simp) (polarMap a b p))
      (mdifferentiableAt_polarMap a b p)
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (polarMap a b) p =
      fderiv ℝ (polarMap a b) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have h3 := congrArg (fun φ => φ v) h1
  rw [h2] at h3
  exact h3

/-- The differential of a map on a normed space which is unchanged by a translation is unchanged
by the translation. -/
theorem mfderiv_add_const_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M} {c : E} (hf : ∀ q, f (q + c) = f q) {p : E}
    (hd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f (p + c)) :
    mfderiv 𝓘(ℝ, E) (𝓡 3) f (p + c) = mfderiv 𝓘(ℝ, E) (𝓡 3) f p := by
  have hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : E => q + c) p :=
    ((differentiableAt_id (𝕜 := ℝ) (x := p)).add_const c).mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, E) (𝓡 3) (f ∘ fun q : E => q + c) p =
      (mfderiv 𝓘(ℝ, E) (𝓡 3) f (p + c)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : E => q + c) p) :=
    mfderiv_comp p hd hτ
  have h2 : (f ∘ fun q : E => q + c) = f := funext hf
  have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q : E => q + c) p = ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id p).add_const c).fderiv
  rw [h2, h3] at h1
  exact (h1.trans (ContinuousLinearMap.comp_id _)).symm

/-- The differential of a polar chart of a tube is unchanged when the first two coordinates are
shifted by integer multiples of `2π`. -/
theorem mfderiv_comp_polarMap_add_int_mul (i : Fin n) (a b : ℝ) (k m : ℤ) (p : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap a b q))
        (p + (k * (2 * Real.pi), m * (2 * Real.pi), 0)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap a b q)) p :=
  mfderiv_add_const_of_periodic (fun q => T.comp_polarMap_add_int_mul i a b k m q)
    (T.mdifferentiableAt_comp_polarMap i a b _)

/-- Two points of polar charts of a tube, at positive moduli of the disc coordinate, have the
same image only if they lie on the same solid torus, at the same modulus, and their first two
coordinates differ by integer multiples of `2π`. -/
theorem exists_int_of_comp_polarMap_eq {i j : Fin n} {a b : ℝ} {p p' : ℝ × ℝ × ℝ}
    (hp : 0 < a + b * p.2.2) (hp' : 0 < a + b * p'.2.2)
    (h : T i (polarMap a b p) = T j (polarMap a b p')) :
    i = j ∧ a + b * p.2.2 = a + b * p'.2.2 ∧
      ∃ k m : ℤ, p.1 = p'.1 + k * (2 * Real.pi) ∧ p.2.1 = p'.2.1 + m * (2 * Real.pi) := by
  obtain ⟨hij, hw, k, hk⟩ := T.injective h
  have hn := congrArg norm hw
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos hp'] at hn
  rw [hn] at hw
  have he : Complex.exp ((p.2.1 : ℂ) * Complex.I) = Complex.exp ((p'.2.1 : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp'.ne') hw
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨hij, hn, k, m, by linarith, ?_⟩
  have hm' : ((p.2.1 : ℝ) : ℂ) = ((p'.2.1 + m * (2 * Real.pi) : ℝ) : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_right_cancel₀ hI
    rw [hm]
    push_cast
    ring
  exact Complex.ofReal_injective hm'

/-- The differential of a polar chart of a tube is injective at the points of non-zero modulus
of the disc coordinate, when the modulus does change with the third coordinate. -/
theorem mfderiv_comp_polarMap_injective (i : Fin n) {a b : ℝ} (hb : b ≠ 0) {p : ℝ × ℝ × ℝ}
    (hp : a + b * p.2.2 ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => T i (polarMap a b q)) p) := by
  intro (v : ℝ × ℝ × ℝ) (v' : ℝ × ℝ × ℝ) h
  have h0 := (T.mfderiv_comp_polarMap i a b p v).symm.trans
    (h.trans (T.mfderiv_comp_polarMap i a b p v'))
  have h1 := T.mfderiv_injective i _ h0
  rw [fderiv_polarMap, fderiv_polarMap] at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have he : Complex.exp ((p.2.1 : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h4 : ((b * v.2.2 : ℝ) : ℂ) + ((a + b * p.2.2 : ℝ) : ℂ) * ((v.2.1 : ℂ) * Complex.I) =
      ((b * v'.2.2 : ℝ) : ℂ) + ((a + b * p.2.2 : ℝ) : ℂ) * ((v'.2.1 : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ he
    linear_combination h3
  have hre := congrArg Complex.re h4
  have him := congrArg Complex.im h4
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.mul_im, Complex.add_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    zero_add] at hre him
  have h5 : v.2.2 = v'.2.2 := mul_left_cancel₀ hb hre
  have h6 : v.2.1 = v'.2.1 := mul_left_cancel₀ hp him
  exact Prod.ext h2 (Prod.ext h6 h5)

end Knot.Tube
