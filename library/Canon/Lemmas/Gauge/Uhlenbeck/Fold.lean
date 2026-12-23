/-
Pullback of connection forms along maps of `ℝ⁴` and the fold of `ℝ⁴` onto the unit ball.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Pullback of connection forms and the fold onto the ball

The curvature of a pulled back connection form is the pullback of the curvature.  The fold
`x ↦ foldFactor δ ‖x‖² • x` is the identity on the unit ball and the inversion in the unit sphere
outside the ball of squared radius `1 + δ`; between the two its derivative is bounded by a
constant that does not depend on `δ`, so that the curvature energy of a form pulled back by it is
at most a multiple of the energy on the ball, up to an error that vanishes with `δ`.

## Main results

* `Gauge.Uhlenbeck.curv_pullback`: the curvature of a pullback.
* `Gauge.Uhlenbeck.density_pullback_le`: the resulting bound on the curvature density.
* `Gauge.Uhlenbeck.exists_foldJacobian_le`: the fold has derivative bounded uniformly in `δ`.
* `Gauge.Uhlenbeck.abs_det_fderiv_inversion`: the Jacobian of the inversion.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

section Pd

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A vector of `ℝ⁴` is the sum of its coordinates times the unit vectors. -/
theorem eq_sum_smul_single (v : Fin 4 → ℝ) : v = ∑ l, v l • Pi.single l (1 : ℝ) := by
  ext m
  simp [Pi.single_apply]

/-- The chain rule in coordinates. -/
theorem pd_comp {f : (Fin 4 → ℝ) → W} {φ : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) (j : Fin 4) :
    pd j (fun y => f (φ y)) x = ∑ l, pd j φ x l • pd l f (φ x) := by
  have h : fderiv ℝ (fun y => f (φ y)) x = (fderiv ℝ f (φ x)).comp (fderiv ℝ φ x) :=
    (hf.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  simp only [pd, h, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [eq_sum_smul_single (fderiv ℝ φ x (Pi.single j 1))]
  simp only [map_sum, map_smul]

/-- The partial derivative of a coordinate of a map. -/
theorem pd_apply_coord {φ : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (i k : Fin 4) :
    pd i (fun y => φ y k) x = pd i φ x k := by
  simp only [pd]
  rw [((hasFDerivAt_pi'.1 hφ.hasFDerivAt) k).fderiv]
  rfl

/-- The partial derivative of a product with a scalar function. -/
theorem pd_smul {c : (Fin 4 → ℝ) → ℝ} {f : (Fin 4 → ℝ) → W} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (j : Fin 4) :
    pd j (fun y => c y • f y) x = pd j c x • f x + c x • pd j f x := by
  simp only [pd, fderiv_fun_smul hc hf]
  simp [add_comm]

/-- The partial derivative of a finite sum. -/
theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 4 → ℝ) → W} {x : Fin 4 → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (j : Fin 4) :
    pd j (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd j (f k) x := by
  simp only [pd]
  rw [fderiv_fun_sum hf]
  simp

/-- Second partial derivatives of a twice differentiable map commute. -/
theorem pd_pd_comm {φ : (Fin 4 → ℝ) → W} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (i j : Fin 4) : pd j (pd i φ) x = pd i (pd j φ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : Fin 4, pd b (pd a φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single b 1) (Pi.single a 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single a 1)) x (Pi.single b 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq _ _

end Pd

/-- The squared Euclidean length. -/
def sqSum (x : Fin 4 → ℝ) : ℝ :=
  ∑ k, x k ^ 2

/-- The squared length of the curvature at a point. -/
def density (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, ‖curv A i j x‖ ^ 2

/-- The curvature density is not negative. -/
theorem density_nonneg (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (x : Fin 4 → ℝ) : 0 ≤ density A x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The pullback of a connection form along a map of `ℝ⁴`. -/
def pullback (φ : (Fin 4 → ℝ) → Fin 4 → ℝ) (A : Fin 4 → (Fin 4 → ℝ) → 𝔹) (i : Fin 4)
    (x : Fin 4 → ℝ) : 𝔹 :=
  ∑ k, pd i φ x k • A k (φ x)

/-- The curvature of a pullback is the pullback of the curvature. -/
theorem curv_pullback {φ : (Fin 4 → ℝ) → Fin 4 → ℝ} {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) (hA : ∀ k, DifferentiableAt ℝ (A k) (φ x))
    (i j : Fin 4) :
    curv (pullback φ A) i j x =
      ∑ k, ∑ l, (pd i φ x k * pd j φ x l) • curv A k l (φ x) := by
  have hφ1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hDφ : ∀ a, DifferentiableAt ℝ (pd a φ) x := fun a =>
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have hcoef : ∀ a k, DifferentiableAt ℝ (fun y => pd a φ y k) x := fun a k =>
    differentiableAt_pi.1 (hDφ a) k
  have hAφ : ∀ k, DifferentiableAt ℝ (fun y => A k (φ y)) x := fun k => (hA k).comp x hφ1
  have hd : ∀ a b, pd b (pullback φ A a) x =
      ∑ k, pd b (pd a φ) x k • A k (φ x) +
      ∑ k, ∑ l, (pd a φ x k * pd b φ x l) • pd l (A k) (φ x) := by
    intro a b
    show pd b (fun y => ∑ k, pd a φ y k • A k (φ y)) x = _
    rw [pd_sum (f := fun k y => pd a φ y k • A k (φ y)) Finset.univ
      (fun k _ => (hcoef a k).fun_smul (hAφ k)) b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_smul (hcoef a k) (hAφ k), pd_apply_coord (hDφ a) b k, pd_comp (hA k) hφ1,
      Finset.smul_sum]
    simp only [smul_smul]
  have hprod : ∀ a b, pullback φ A a x * pullback φ A b x =
      ∑ k, ∑ l, (pd a φ x k * pd b φ x l) • (A k (φ x) * A l (φ x)) := by
    intro a b
    simp only [pullback, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [smul_mul_smul_comm]
  have hswap : ∀ F : Fin 4 → Fin 4 → 𝔹,
      (∑ k, ∑ l, (pd j φ x k * pd i φ x l) • F k l) =
        ∑ k, ∑ l, (pd i φ x k * pd j φ x l) • F l k := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  simp only [curv, hd i j, hd j i, hprod i j, hprod j i, pd_pd_comm hφ i j, hswap]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- Pulling back by a map whose partial derivatives are bounded by `K` multiplies the curvature
density by at most `256 K ^ 4`. -/
theorem density_pullback_le {φ : (Fin 4 → ℝ) → Fin 4 → ℝ} {A : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) (hA : ∀ k, DifferentiableAt ℝ (A k) (φ x))
    {K : ℝ} (hK : ∀ i k, |pd i φ x k| ≤ K) :
    density (pullback φ A) x ≤ 256 * K ^ 4 * density A (φ x) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0)
  have key : ∀ i j, ‖curv (pullback φ A) i j x‖ ^ 2 ≤ 16 * K ^ 4 * density A (φ x) := by
    intro i j
    rw [curv_pullback hφ hA]
    calc ‖∑ k, ∑ l, (pd i φ x k * pd j φ x l) • curv A k l (φ x)‖ ^ 2
        ≤ (∑ k, ∑ l, K ^ 2 * ‖curv A k l (φ x)‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
          gcongr
          exacts [hK i k, hK j l]
      _ = (∑ p : Fin 4 × Fin 4, K ^ 2 * ‖curv A p.1 p.2 (φ x)‖) ^ 2 := by
          rw [Fintype.sum_prod_type]
      _ ≤ 16 * ∑ p : Fin 4 × Fin 4, (K ^ 2 * ‖curv A p.1 p.2 (φ x)‖) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun p : Fin 4 × Fin 4 => K ^ 2 * ‖curv A p.1 p.2 (φ x)‖)
      _ = 16 * K ^ 4 * density A (φ x) := by
          simp only [density, mul_pow, ← Finset.mul_sum, Fintype.sum_prod_type]
          ring
  calc density (pullback φ A) x ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, 16 * K ^ 4 * density A (φ x) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = 256 * K ^ 4 * density A (φ x) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The curvature of a form multiplied by a scalar function. -/
theorem curv_smul_fun {c : (Fin 4 → ℝ) → ℝ} {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hA : ∀ k, DifferentiableAt ℝ (A k) x) (i j : Fin 4) :
    curv (fun k y => c y • A k y) i j x = c x • curv A i j x + pd i c x • A j x -
      pd j c x • A i x + (c x ^ 2 - c x) • (A i x * A j x - A j x * A i x) := by
  simp only [curv, pd_smul hc (hA _), smul_mul_smul_comm, sq, smul_sub, smul_add, sub_smul]
  abel

/-- The curvature of an affinely rescaled form. -/
theorem curv_scale {A : Fin 4 → (Fin 4 → ℝ) → 𝔹} (hA : ∀ k, Differentiable ℝ (A k)) (c : ℝ)
    (b : Fin 4 → ℝ) (i j : Fin 4) (x : Fin 4 → ℝ) :
    curv (fun k y => c • A k (c • y + b)) i j x = c ^ 2 • curv A i j (c • x + b) := by
  have hg : HasFDerivAt (fun y : Fin 4 → ℝ => c • y + b)
      (c • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) x :=
    ((hasFDerivAt_id x).const_smul c).add_const b
  have key : ∀ a k, pd a (fun y => c • A k (c • y + b)) x = c ^ 2 • pd a (A k) (c • x + b) := by
    intro a k
    have h := (((hA k) (c • x + b)).hasFDerivAt.comp x hg).const_smul c
    show fderiv ℝ (c • (A k ∘ fun y => c • y + b)) x _ = _
    rw [h.fderiv]
    simp [pd, smul_smul, sq]
  simp only [curv, key, smul_mul_smul_comm, ← sq, smul_sub, smul_add]

section Radial

/-- The squared length is smooth. -/
theorem contDiff_sqSum : ContDiff ℝ ∞ sqSum :=
  ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).pow 2

/-- The squared length is not negative. -/
theorem sqSum_nonneg (x : Fin 4 → ℝ) : 0 ≤ sqSum x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared length of a multiple. -/
theorem sqSum_smul (c : ℝ) (x : Fin 4 → ℝ) : sqSum (c • x) = c ^ 2 * sqSum x := by
  simp [sqSum, Finset.mul_sum, mul_pow]

/-- A coordinate is at most the length. -/
theorem sq_le_sqSum (x : Fin 4 → ℝ) (k : Fin 4) : x k ^ 2 ≤ sqSum x :=
  Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- The product of two coordinates is at most the squared length. -/
theorem abs_mul_le_sqSum (x : Fin 4 → ℝ) (i k : Fin 4) : |x i * x k| ≤ sqSum x := by
  have hi := sq_le_sqSum x i
  have hk := sq_le_sqSum x k
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i - x k), sq_nonneg (x i + x k)]

/-- The partial derivatives of the squared length. -/
theorem pd_sqSum (i : Fin 4) (x : Fin 4 → ℝ) : pd i sqSum x = 2 * x i := by
  have h : HasFDerivAt sqSum (∑ k, ((2 : ℕ) • x k ^ (2 - 1)) •
      (ContinuousLinearMap.proj k : (Fin 4 → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply k x).pow 2
  simp [pd, h.fderiv, Pi.single_apply]

/-- The radial map with factor `g`. -/
def radial (g : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  g (sqSum x) • x

/-- The squared length of the image of a radial map. -/
theorem sqSum_radial (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    sqSum (radial g x) = g (sqSum x) ^ 2 * sqSum x :=
  sqSum_smul _ _

/-- The partial derivatives of a radial map. -/
theorem pd_radial {g : ℝ → ℝ} {g' : ℝ} {x : Fin 4 → ℝ} (hg : HasDerivAt g g' (sqSum x))
    (i k : Fin 4) :
    pd i (radial g) x k = g (sqSum x) * (if i = k then 1 else 0) + 2 * g' * (x i * x k) := by
  have hs : HasFDerivAt sqSum (fderiv ℝ sqSum x) x :=
    (contDiff_sqSum.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (radial g) (g (sqSum x) • ContinuousLinearMap.id ℝ (Fin 4 → ℝ) +
      (g' • fderiv ℝ sqSum x).smulRight x) x :=
    (hg.comp_hasFDerivAt x hs).smul (hasFDerivAt_id x)
  have hp : fderiv ℝ sqSum x (Pi.single i 1) = 2 * x i := pd_sqSum i x
  simp only [pd, h.fderiv, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hp,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rcases eq_or_ne i k with rfl | hik
  · simp only [↓reduceIte]
    ring
  · simp only [if_neg hik, if_neg (Ne.symm hik)]
    ring

/-- The radial map of the reciprocal, the inversion in the unit sphere, has partial derivatives
at most `3 / ‖x‖²`. -/
theorem abs_pd_inversion_le {x : Fin 4 → ℝ} (hx : 0 < sqSum x) (i k : Fin 4) :
    |pd i (radial fun u => u⁻¹) x k| ≤ 3 / sqSum x := by
  rw [pd_radial (hasDerivAt_inv hx.ne')]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(sqSum x)⁻¹ * (if i = k then (1 : ℝ) else 0)| ≤ 1 / sqSum x := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hx), one_div]
    exact mul_le_of_le_one_right (inv_nonneg.2 hx.le) (by split_ifs <;> simp)
  have h2 : |2 * -(sqSum x ^ 2)⁻¹ * (x i * x k)| ≤ 2 / sqSum x := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (sqSum x ^ 2)⁻¹),
      abs_two]
    refine (mul_le_mul_of_nonneg_left (abs_mul_le_sqSum x i k) (by positivity)).trans
      (le_of_eq ?_)
    field_simp
  calc _ ≤ 1 / sqSum x + 2 / sqSum x := add_le_add h1 h2
    _ = 3 / sqSum x := by ring

/-- The inversion in the unit sphere has Jacobian `‖x‖⁻⁸`. -/
theorem abs_det_fderiv_inversion {x : Fin 4 → ℝ} (hx : 0 < sqSum x) :
    |(fderiv ℝ (radial fun u => u⁻¹) x).det| = (sqSum x ^ 4)⁻¹ := by
  have hM : LinearMap.toMatrix' (fderiv ℝ (radial fun u => u⁻¹) x).toLinearMap =
      (sqSum x)⁻¹ • (1 + Matrix.replicateCol Unit (fun k => (-2 / sqSum x) * x k) *
        Matrix.replicateRow Unit x) := by
    ext k i
    rw [LinearMap.toMatrix'_apply]
    show pd i (radial fun u => u⁻¹) x k = _
    rw [pd_radial (hasDerivAt_inv hx.ne')]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul]
    rcases eq_or_ne i k with rfl | hik
    · simp only [↓reduceIte]
      field_simp
    · simp only [if_neg hik, if_neg (Ne.symm hik)]
      field_simp
  show |LinearMap.det (fderiv ℝ (radial fun u => u⁻¹) x).toLinearMap| = _
  rw [← LinearMap.det_toMatrix', hM, Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  have hd : x ⬝ᵥ (fun k => (-2 / sqSum x) * x k) = -2 := by
    have : x ⬝ᵥ (fun k => (-2 / sqSum x) * x k) = (-2 / sqSum x) * sqSum x := by
      simp only [dotProduct, sqSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, div_mul_cancel₀ _ hx.ne']
  rw [hd, inv_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (sqSum x ^ 4)⁻¹)]
  norm_num

/-- The inversion is its own inverse. -/
theorem inversion_inversion {x : Fin 4 → ℝ} (hx : 0 < sqSum x) :
    radial (fun u => u⁻¹) (radial (fun u => u⁻¹) x) = x := by
  have h : sqSum (radial (fun u => u⁻¹) x) = (sqSum x)⁻¹ := by
    rw [sqSum_radial]
    field_simp
  conv_lhs => rw [radial, h]
  simp [radial, smul_smul, hx.ne']

end Radial

section Fold

/-- The factor of the fold with collar `δ`: one up to `1`, the reciprocal from `1 + δ` on. -/
def foldFactor (δ u : ℝ) : ℝ :=
  (1 + Real.smoothTransition ((u - 1) / δ) * (u - 1))⁻¹

variable {δ : ℝ}

/-- The denominator of the factor of the fold is at least one. -/
theorem one_le_foldDenom (hδ : 0 < δ) (u : ℝ) :
    1 ≤ 1 + Real.smoothTransition ((u - 1) / δ) * (u - 1) := by
  rcases le_total u 1 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
    simp
  · nlinarith [Real.smoothTransition.nonneg ((u - 1) / δ)]

/-- The factor of the fold is positive. -/
theorem foldFactor_pos (hδ : 0 < δ) (u : ℝ) : 0 < foldFactor δ u :=
  inv_pos.2 (lt_of_lt_of_le one_pos (one_le_foldDenom hδ u))

/-- The factor of the fold is at most one. -/
theorem foldFactor_le_one (hδ : 0 < δ) (u : ℝ) : foldFactor δ u ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_foldDenom hδ u)

/-- The factor of the fold is one up to `1`. -/
theorem foldFactor_of_le_one (hδ : 0 < δ) {u : ℝ} (hu : u ≤ 1) : foldFactor δ u = 1 := by
  have h : (u - 1) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [foldFactor, Real.smoothTransition.zero_of_nonpos h]
  simp

/-- The factor of the fold is the reciprocal from `1 + δ` on. -/
theorem foldFactor_of_le (hδ : 0 < δ) {u : ℝ} (hu : 1 + δ ≤ u) : foldFactor δ u = u⁻¹ := by
  have h : 1 ≤ (u - 1) / δ := (one_le_div hδ).2 (by linarith)
  rw [foldFactor, Real.smoothTransition.one_of_one_le h]
  ring

/-- The factor of the fold is smooth. -/
theorem contDiff_foldFactor (hδ : 0 < δ) : ContDiff ℝ ∞ (foldFactor δ) := by
  refine ContDiff.inv ?_ fun u => (lt_of_lt_of_le one_pos (one_le_foldDenom hδ u)).ne'
  exact contDiff_const.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_id.sub contDiff_const))

/-- The derivative of the smooth step, and its product with the variable, are bounded. -/
theorem exists_smoothTransition_deriv_le :
    ∃ K : ℝ, 0 < K ∧ ∀ s, |deriv Real.smoothTransition s| ≤ K ∧
      |s * deriv Real.smoothTransition s| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hc' : Continuous fun s => |deriv Real.smoothTransition s| +
      |s * deriv Real.smoothTransition s| := by fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc'.continuousOn (s := Set.Icc (0 : ℝ) 1))
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · have := hK s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    constructor <;> linarith [le_max_left K 1, abs_nonneg (deriv Real.smoothTransition s),
      abs_nonneg (s * deriv Real.smoothTransition s)]
  · have h0 : deriv Real.smoothTransition s = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h | h
      · rw [(show Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) by
          filter_upwards [Iio_mem_nhds h] with z hz
          exact Real.smoothTransition.zero_of_nonpos hz.le).deriv_eq, deriv_const]
      · rw [(show Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) by
          filter_upwards [Ioi_mem_nhds h] with z hz
          exact Real.smoothTransition.one_of_one_le hz.le).deriv_eq, deriv_const]
    simp [h0]

/-- The fold with collar `δ` is smooth. -/
theorem contDiff_fold (hδ : 0 < δ) : ContDiff ℝ ∞ (radial (foldFactor δ)) :=
  ((contDiff_foldFactor hδ).comp contDiff_sqSum).smul contDiff_id

/-- The fold is the identity on the ball. -/
theorem fold_of_le_one (hδ : 0 < δ) {x : Fin 4 → ℝ} (hx : sqSum x ≤ 1) :
    radial (foldFactor δ) x = x := by
  simp [radial, foldFactor_of_le_one hδ hx]

/-- The derivative of the factor of the fold vanishes up to `1`. -/
theorem hasDerivAt_foldFactor_of_le_one (hδ : 0 < δ) {u : ℝ} (hu : u ≤ 1) :
    HasDerivAt (foldFactor δ) 0 u := by
  have hd : HasDerivAt (foldFactor δ) (deriv (foldFactor δ) u) u :=
    ((contDiff_foldFactor hδ).differentiable (by simp) u).hasDerivAt
  have hw : HasDerivWithinAt (foldFactor δ) 0 (Set.Iic u) u :=
    (hasDerivWithinAt_const u (Set.Iic u) (1 : ℝ)).congr
      (fun z hz => foldFactor_of_le_one hδ (hz.trans hu)) (foldFactor_of_le_one hδ hu)
  rwa [(uniqueDiffWithinAt_Iic u).eq_deriv _ hd.hasDerivWithinAt hw] at hd

/-- On the ball the fold has the identity as its derivative. -/
theorem pd_fold_of_le_one (hδ : 0 < δ) {x : Fin 4 → ℝ} (hx : sqSum x ≤ 1) (i k : Fin 4) :
    pd i (radial (foldFactor δ)) x k = if i = k then 1 else 0 := by
  rw [pd_radial (hasDerivAt_foldFactor_of_le_one hδ hx), foldFactor_of_le_one hδ hx]
  simp

/-- The derivative of the fold in the collar is bounded independently of the collar. -/
theorem exists_foldJacobian_le :
    ∃ L : ℝ, 0 < L ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ x : Fin 4 → ℝ,
      sqSum x ∈ Set.Icc 1 (1 + δ) → ∀ i k, |pd i (radial (foldFactor δ)) x k| ≤ L := by
  obtain ⟨K, hK0, hK⟩ := exists_smoothTransition_deriv_le
  refine ⟨1 + 4 * (K + 1), by positivity, fun δ hδ x hx i k => ?_⟩
  have hδ0 := hδ.1
  set u := sqSum x with hu
  set s := (u - 1) / δ with hs
  have hden : HasDerivAt (fun u : ℝ => 1 + Real.smoothTransition ((u - 1) / δ) * (u - 1))
      (deriv Real.smoothTransition s * (1 / δ) * (u - 1) + Real.smoothTransition s * 1) u :=
    (HasDerivAt.fun_mul
      (HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun v : ℝ => (v - 1) / δ) u
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) s).hasDerivAt
        (((hasDerivAt_id' u).sub_const 1).div_const δ))
      ((hasDerivAt_id' u).sub_const 1)).const_add 1
  have h1 := one_le_foldDenom hδ0 u
  have hfold : HasDerivAt (foldFactor δ) _ u := hden.fun_inv (lt_of_lt_of_le one_pos h1).ne'
  rw [pd_radial hfold]
  have hval : |deriv Real.smoothTransition s * (1 / δ) * (u - 1) +
      Real.smoothTransition s * 1| ≤ K + 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show deriv Real.smoothTransition s * (1 / δ) * (u - 1) =
        s * deriv Real.smoothTransition s by rw [hs]; ring]
      exact (hK s).2
    · rw [mul_one, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · show |foldFactor δ u * _| ≤ 1
    rw [abs_mul, abs_of_pos (foldFactor_pos hδ0 u)]
    exact mul_le_one₀ (foldFactor_le_one hδ0 u) (abs_nonneg _) (by split_ifs <;> simp)
  · rw [abs_mul, abs_mul, abs_two, abs_div, abs_neg]
    have hq : |x i * x k| ≤ 2 := (abs_mul_le_sqSum x i k).trans
      (hx.2.trans (by linarith [hδ.2]))
    have h2 : 1 ≤ |(1 + Real.smoothTransition s * (u - 1)) ^ 2| :=
      (one_le_pow₀ h1).trans (le_abs_self _)
    calc _ ≤ 2 * (K + 1) * 2 := by
          gcongr
          exact (div_le_self (abs_nonneg _) h2).trans hval
      _ = 4 * (K + 1) := by ring

/-- Outside the collar the fold is the inversion nearby. -/
theorem fold_eventuallyEq_inversion (hδ : 0 < δ) {x : Fin 4 → ℝ} (hx : 1 + δ < sqSum x) :
    radial (foldFactor δ) =ᶠ[𝓝 x] radial fun u => u⁻¹ := by
  filter_upwards [(isOpen_lt continuous_const contDiff_sqSum.continuous).mem_nhds hx] with z hz
  simp [radial, foldFactor_of_le hδ (le_of_lt hz)]

/-- The fold maps everything into the ball of squared radius `1 + δ`. -/
theorem sqSum_fold_le (hδ : 0 < δ) (x : Fin 4 → ℝ) :
    sqSum (radial (foldFactor δ) x) ≤ 1 + δ := by
  rw [sqSum_radial]
  have h0 := sqSum_nonneg x
  have hp := foldFactor_pos hδ (sqSum x)
  have hl := foldFactor_le_one hδ (sqSum x)
  rcases le_total (sqSum x) (1 + δ) with h | h
  · nlinarith [pow_le_one₀ (n := 2) hp.le hl]
  · rw [foldFactor_of_le hδ h]
    have : (0 : ℝ) < sqSum x := by linarith
    field_simp
    nlinarith

end Fold

end Gauge.Uhlenbeck
