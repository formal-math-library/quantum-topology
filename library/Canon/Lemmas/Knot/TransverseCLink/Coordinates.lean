/-
Coordinates for the links cut out on the sphere by complex curves.
-/
import Canon.Knot.TransverseCLink
import Canon.Lemmas.Knot.RootLink.Polynomial
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The hermitian product at the points of the sphere

For a point `p` of the unit sphere of `ℂ²` and a vector `v`, the hermitian product
`∑ⱼ conj pⱼ vⱼ` has as real part the radial value of `v`; for the velocity of a transverse ℂ-link
it is purely imaginary with positive imaginary part, and this describes the orientation of the
link (`Knot.TransverseCLink.orientation_iff_im_pos`).
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric MvPolynomial

noncomputable section

namespace Knot.TransverseCLink

/-- The coordinates `x ↦ (x₀ + i x₁, x₂ + i x₃)` as a linear isomorphism. -/
def coordsEquiv : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toC2
      invFun := fun w => !₂[(w 0).re, (w 0).im, (w 1).re, (w 1).im]
      map_add' := fun x y => by
        funext j
        fin_cases j <;> apply Complex.ext <;> simp [toC2]
      map_smul' := fun c x => by
        funext j
        fin_cases j <;> apply Complex.ext <;> simp [toC2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [toC2]
      right_inv := fun w => by
        funext j
        fin_cases j <;> simp [toC2] }

/-- The coordinate isomorphism is `toC2`. -/
@[simp]
theorem coordsEquiv_apply (x : EuclideanSpace ℝ (Fin 4)) : coordsEquiv x = toC2 x := rfl

/-- Going back from the complex coordinates. -/
@[simp]
theorem toC2_coordsEquiv_symm (w : Fin 2 → ℂ) : toC2 (coordsEquiv.symm w) = w :=
  coordsEquiv.apply_symm_apply w

/-- The hermitian product `∑ⱼ conj pⱼ vⱼ`. -/
def hermitian (p v : Fin 2 → ℂ) : ℂ :=
  ∑ j, conj (p j) * v j

/-- The radial value is the real part of the hermitian product. -/
theorem radial_eq_re (p v : Fin 2 → ℂ) : radial p v = (hermitian p v).re :=
  (Complex.re_sum _ _).symm

/-- The hermitian product is linear in the vector. -/
theorem hermitian_smul (p v : Fin 2 → ℂ) (c : ℂ) : hermitian p (c • v) = c * hermitian p v := by
  simp only [hermitian, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The squared norm in `ℝ⁴` is the sum of the squared norms of the complex coordinates. -/
theorem norm_sq_eq_toC2 (x : EuclideanSpace ℝ (Fin 4)) : ‖x‖ ^ 2 = ‖toC2 x 0‖ ^ 2 + ‖toC2 x 1‖ ^ 2
    := by
  rw [norm_sq_eq_sum_four, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [toC2, Complex.normSq_apply]
  ring

/-- The points of the sphere in complex coordinates. -/
theorem mem_sphere_iff {x : EuclideanSpace ℝ (Fin 4)} : x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4))
    1) ↔ ‖toC2 x 0‖ ^ 2 + ‖toC2 x 1‖ ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq_toC2, sq_eq_one_iff,
    or_iff_left (fun h => absurd (norm_nonneg x) (by linarith))]

/-- The differential is linear in the vector. -/
theorem differential_smul (f : MvPolynomial (Fin 2) ℂ) (p v : Fin 2 → ℂ) (c : ℂ) :
    differential f p (c • v) = c * differential f p v := by
  simp only [differential, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- The differential is additive in the vector. -/
theorem differential_add (f : MvPolynomial (Fin 2) ℂ) (p v w : Fin 2 → ℂ) :
    differential f p (v + w) = differential f p v + differential f p w := by
  simp only [differential, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The kernel of a nonzero differential is a line. -/
theorem exists_eq_smul_of_differential_eq_zero {f : MvPolynomial (Fin 2) ℂ} {p u v : Fin 2 → ℂ}
    (hne : ∃ w, differential f p w ≠ 0) (hu : differential f p u = 0)
    (hv : differential f p v = 0) (hv0 : v ≠ 0) : ∃ c : ℂ, u = c • v := by
  obtain ⟨w, hw⟩ := hne
  simp only [differential, Fin.sum_univ_two] at hw hu hv
  set A := eval p (pderiv 0 f)
  set B := eval p (pderiv 1 f)
  have key : ∀ x : Fin 2 → ℂ, A * x 0 + B * x 1 = 0 →
      A * (v 0 * x 1 - v 1 * x 0) = 0 ∧ B * (v 0 * x 1 - v 1 * x 0) = 0 := fun x hx =>
    ⟨by linear_combination x 1 * hv - v 1 * hx, by linear_combination v 0 * hx - x 0 * hv⟩
  have hdet : v 0 * u 1 = v 1 * u 0 := by
    rw [← sub_eq_zero]
    by_contra h
    obtain ⟨hA, hB⟩ := key u hu
    rw [(mul_eq_zero.1 hA).resolve_right h, (mul_eq_zero.1 hB).resolve_right h] at hw
    exact hw (by ring)
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0 (funext fun j => by fin_cases j <;> simp [h0, h1])
    refine ⟨u 1 / v 1, funext fun j => ?_⟩
    rw [h0, zero_mul, eq_comm, mul_eq_zero] at hdet
    fin_cases j
    · simp [hdet.resolve_left h1, h0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨u 0 / v 0, funext fun j => ?_⟩
    fin_cases j
    · simp [div_mul_cancel₀ _ h0]
    · simp [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hdet

/-- At a point of the curve some tangent vector points out of the ball. -/
theorem exists_outward {f : MvPolynomial (Fin 2) ℂ} (h : IsTransverseToSphere f) (x :
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hx : eval (toC2 x) f = 0) :
    ∃ v, differential f (toC2 x) v = 0 ∧ 0 < radial (toC2 x) v := by
  obtain ⟨-, v, hv, hr⟩ := h x hx
  rcases hr.lt_or_gt with hlt | hgt
  · refine ⟨(-1 : ℂ) • v, by rw [differential_smul, hv, mul_zero], ?_⟩
    rw [radial_eq_re, hermitian_smul, neg_one_mul, Complex.neg_re, ← radial_eq_re]
    linarith
  · exact ⟨v, hv, hgt⟩

variable {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)

/-- The components of a link of the sphere are smooth curves of `ℂ²`. -/
theorem contDiff_toC2_link (i : Fin m) : ContDiff ℝ ∞ fun t => toC2 (L i t) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact coordsEquiv.contDiff.comp (L.contDiff_coe_sphere i)

/-- The velocity of a component in complex coordinates. -/
def velocity (i : Fin m) (t : ℝ) : Fin 2 → ℂ :=
  deriv (fun s => toC2 (L i s)) t

/-- The velocity is the derivative. -/
theorem hasDerivAt_velocity (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => toC2 (L i s)) (velocity L i t) t :=
  ((contDiff_toC2_link L i).differentiable (by simp) t).hasDerivAt

/-- The velocity does not vanish. -/
theorem velocity_ne_zero (i : Fin m) (t : ℝ) : velocity L i t ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro h
  refine Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((L.contMDiff i).mdifferentiableAt (by simp)) (L.mfderiv_ne_zero i t) ?_
  have h1 := coordsEquiv.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_velocity L i t)
  rw [h, map_zero] at h1
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).deriv
  exact (coordsEquiv.symm_apply_apply _).symm

/-- The velocity is tangent to the sphere. -/
theorem radial_velocity (i : Fin m) (t : ℝ) : radial (toC2 (L i t)) (velocity L i t) = 0 := by
  have h := hasDerivAt_pi.1 (hasDerivAt_velocity L i t)
  have h1 := (h 0).norm_sq.add (h 1).norm_sq
  have h2 : HasDerivAt (fun s => ‖toC2 (L i s) 0‖ ^ 2 + ‖toC2 (L i s) 1‖ ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => mem_sphere_iff.1 (L i s).2)
  have h3 := h1.unique h2
  simp only [Complex.inner] at h3
  simp only [radial, Fin.sum_univ_two, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h3 ⊢
  linarith

/-- The velocity of a link in the zero set is tangent to the curve. -/
theorem differential_velocity {f : MvPolynomial (Fin 2) ℂ} {i : Fin m}
    (hL : ∀ t, eval (toC2 (L i t)) f = 0) (t : ℝ) :
    differential f (toC2 (L i t)) (velocity L i t) = 0 := by
  have h := RootLink.hasDerivAt_eval f (hasDerivAt_velocity L i t)
  simp only [hL] at h
  exact h.unique (hasDerivAt_const t 0)

/-- **The orientation as the boundary of the part of the curve in the ball.**  At a point of a
link cut out by a transverse curve, the velocity is `(a + b i) v` with `0 < b` for all outward
tangent vectors `v` exactly when its hermitian product has positive imaginary part. -/
theorem orientation_iff_im_pos {f : MvPolynomial (Fin 2) ℂ} (hf : IsTransverseToSphere f)
    {i : Fin m} (hL : ∀ t, eval (toC2 (L i t)) f = 0) (t : ℝ) :
    (∀ v, differential f (toC2 (L i t)) v = 0 → 0 < radial (toC2 (L i t)) v →
      ∃ a b : ℝ, 0 < b ∧ velocity L i t = ((a : ℂ) + b * Complex.I) • v) ↔
      0 < (hermitian (toC2 (L i t)) (velocity L i t)).im := by
  have hre : (hermitian (toC2 (L i t)) (velocity L i t)).re = 0 := by
    rw [← radial_eq_re]
    exact radial_velocity L i t
  constructor
  · intro h
    obtain ⟨v, hv, hr⟩ := exists_outward hf (L i t) (hL t)
    obtain ⟨a, b, hb, hab⟩ := h v hv hr
    rw [radial_eq_re] at hr
    rw [hab, hermitian_smul] at hre ⊢
    set P := hermitian (toC2 (L i t)) v
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
      zero_add] at hre ⊢
    have h1 : 0 < (a * P.im + b * P.re) * P.re := by
      have e : (a * P.im + b * P.re) * P.re = b * (P.re ^ 2 + P.im ^ 2) := by
        linear_combination P.im * hre
      rw [e]
      exact mul_pos hb (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg _))
    exact pos_of_mul_pos_left h1 hr.le
  · intro h v hv hr
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp [radial] at hr
    obtain ⟨c, hc⟩ := exists_eq_smul_of_differential_eq_zero (hf (L i t) (hL t)).1
      (differential_velocity L hL t) hv hv0
    refine ⟨c.re, c.im, ?_, by rw [Complex.re_add_im]; exact hc⟩
    rw [radial_eq_re] at hr
    rw [hc, hermitian_smul] at hre h
    set P := hermitian (toC2 (L i t)) v
    rw [Complex.mul_re] at hre
    rw [Complex.mul_im] at h
    have h1 : 0 < c.im * (P.re ^ 2 + P.im ^ 2) := by
      have e : c.im * (P.re ^ 2 + P.im ^ 2) = (c.re * P.im + c.im * P.re) * P.re := by
        linear_combination (-P.im) * hre
      rw [e]
      exact mul_pos h hr
    exact pos_of_mul_pos_left h1 (by positivity)

/-- The components of a transverse ℂ-link run with positive hermitian imaginary part. -/
theorem im_hermitian_pos {f : MvPolynomial (Fin 2) ℂ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : IsTransverseCLinkOf f L) (i :
        Fin m) (t : ℝ) :
    0 < (hermitian (toC2 (L i t)) (velocity L i t)).im :=
  (orientation_iff_im_pos L h.transverse (fun s => by
    have h1 : L i s ∈ L.carrier := L.apply_mem_carrier i s
    rwa [h.carrier_eq] at h1) t).1 (h.boundary_orientation i t)

end Knot.TransverseCLink

end
