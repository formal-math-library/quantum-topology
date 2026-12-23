/-
Squeezing the fibres of a vector bundle, and immersions of the half-space.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace

/-!
# Squeezing the fibres

An inner product space is squeezed into a ball by a map that is the identity on a smaller ball and
depends smoothly on both radii, so that the fibres of a product can be squeezed into balls whose
radii vary with the point of the base.

## Main definitions

* `FurtherNotions.RelativeHandlebody.fibreSqueeze q R`: the squeeze into the ball of radius `√R`.

## Main results

* `FurtherNotions.RelativeHandlebody.norm_fibreSqueeze_sq_lt`,
  `FurtherNotions.RelativeHandlebody.fibreSqueeze_of_le`,
  `FurtherNotions.RelativeHandlebody.contDiff_fibreSqueeze`,
  `FurtherNotions.RelativeHandlebody.injective_fibreSqueeze`,
  `FurtherNotions.RelativeHandlebody.injective_fderiv_fibreSqueeze`: its properties.
* `FurtherNotions.RelativeHandlebody.injective_fderiv_prodMk_fst`: immersions over a factor.
* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorph_of_ambient`: maps of a half-space given by
  immersions of `ℝⁿ`.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The denominator of the squeeze: it is `1` for `u ≤ q` and grows like `u / R`. -/
def squeezeDenom (q R u : ℝ) : ℝ :=
  1 + (u - q) / R * expNegInvGlue ((u - q) / (R - q))

variable {q R u : ℝ}

/-- The denominator on the inner ball. -/
theorem squeezeDenom_of_le (hR : q < R) (h : u ≤ q) : squeezeDenom q R u = 1 := by
  rw [squeezeDenom, expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 hR).le), mul_zero, add_zero]

/-- The denominator is at least `1`. -/
theorem one_le_squeezeDenom (hq : 0 < q) (hR : q < R) (u : ℝ) : 1 ≤ squeezeDenom q R u := by
  rcases le_total u q with h | h
  · exact (squeezeDenom_of_le hR h).ge
  · exact le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (sub_nonneg.2 h) (hq.trans hR).le) (expNegInvGlue.nonneg _))

/-- The squeezed square is less than `R`. -/
theorem lt_mul_squeezeDenom (hq : 0 < q) (hR : q < R) (u : ℝ) : u < R * squeezeDenom q R u := by
  have hR0 : 0 < R := hq.trans hR
  rcases le_or_gt u q with h | h
  · rw [squeezeDenom_of_le hR h]
    linarith
  · have hk : 0 < R - q := sub_pos.2 hR
    have hz : 0 < (u - q) / (R - q) := div_pos (sub_pos.2 h) hk
    have h1 : 1 - ((u - q) / (R - q))⁻¹ < expNegInvGlue ((u - q) / (R - q)) := by
      rw [expNegInvGlue, if_neg hz.not_ge]
      have := Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero hz.ne'))
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 (sub_pos.2 h)
    have h3 : (u - q) * (1 - ((u - q) / (R - q))⁻¹) = u - R := by
      have := (sub_pos.2 h).ne'
      field_simp
      ring
    rw [h3] at h2
    have h4 : R * squeezeDenom q R u = R + (u - q) * expNegInvGlue ((u - q) / (R - q)) := by
      rw [squeezeDenom]
      field_simp
    linarith

/-- The denominator grows so slowly that the squeezed square increases. -/
theorem exists_hasDerivAt_squeezeDenom (hq : 0 < q) (hR : q < R) (u : ℝ) :
    ∃ d, HasDerivAt (squeezeDenom q R) d u ∧ u * d < squeezeDenom q R u := by
  have hR0 : 0 < R := hq.trans hR
  have hk : 0 < R - q := sub_pos.2 hR
  set z := (u - q) / (R - q) with hz
  have h1 : HasDerivAt expNegInvGlue (z⁻¹ ^ 2 * expNegInvGlue z) z := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 z
  have h2 : HasDerivAt (squeezeDenom q R)
      (1 / R * expNegInvGlue z + (u - q) / R * (z⁻¹ ^ 2 * expNegInvGlue z * (1 / (R - q)))) u := by
    have h3 (k : ℝ) : HasDerivAt (fun u => (u - q) / k) (1 / k) u :=
      ((hasDerivAt_id u).sub_const q).div_const k
    exact ((h3 R).mul (HasDerivAt.comp u h1 (h3 (R - q)))).const_add 1
  refine ⟨_, h2, ?_⟩
  have hu : u = q + (R - q) * z := by
    rw [hz]
    field_simp
    ring
  rw [squeezeDenom, ← hz]
  rcases le_or_gt z 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · have h3 : (1 + z⁻¹) * expNegInvGlue z ≤ 1 := by
      rw [expNegInvGlue, if_neg h.not_ge, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _), add_comm]
      exact Real.add_one_le_exp _
    have h4 := expNegInvGlue.pos_of_pos h
    have h5 : u * (1 / R * expNegInvGlue z +
        (u - q) / R * (z⁻¹ ^ 2 * expNegInvGlue z * (1 / (R - q)))) =
        (u - q) / R * expNegInvGlue z + (1 + z⁻¹) * expNegInvGlue z -
          (R - q) / R * z⁻¹ * expNegInvGlue z := by
      rw [hu]
      field_simp
      ring
    have h6 : 0 < (R - q) / R * z⁻¹ * expNegInvGlue z := by positivity
    rw [h5]
    linarith

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The squeeze of an inner product space into the ball of radius `√R`, the identity on the ball of
radius `√q`. -/
def fibreSqueeze (q R : ℝ) (v : B) : B :=
  (√(squeezeDenom q R (‖v‖ ^ 2)))⁻¹ • v

/-- The squeeze is the identity on the inner ball. -/
theorem fibreSqueeze_of_le (hR : q < R) {v : B} (h : ‖v‖ ^ 2 ≤ q) : fibreSqueeze q R v = v := by
  rw [fibreSqueeze, squeezeDenom_of_le hR h, Real.sqrt_one, inv_one, one_smul]

/-- The square of the norm is squeezed by the denominator. -/
theorem norm_fibreSqueeze_sq (hq : 0 < q) (hR : q < R) (v : B) :
    ‖fibreSqueeze q R v‖ ^ 2 = ‖v‖ ^ 2 / squeezeDenom q R (‖v‖ ^ 2) := by
  have h : 0 ≤ squeezeDenom q R (‖v‖ ^ 2) := zero_le_one.trans (one_le_squeezeDenom hq hR _)
  rw [fibreSqueeze, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt h, inv_mul_eq_div]

/-- The values lie in the ball of radius `√R`. -/
theorem norm_fibreSqueeze_sq_lt (hq : 0 < q) (hR : q < R) (v : B) :
    ‖fibreSqueeze q R v‖ ^ 2 < R := by
  rw [norm_fibreSqueeze_sq hq hR, div_lt_iff₀ (zero_lt_one.trans_le (one_le_squeezeDenom hq hR _))]
  exact lt_mul_squeezeDenom hq hR _

/-- The squeezed square increases with the square. -/
theorem strictMono_div_squeezeDenom (hq : 0 < q) (hR : q < R) :
    StrictMono fun u => u / squeezeDenom q R u := by
  refine strictMono_of_deriv_pos fun u => ?_
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeezeDenom hq hR u
  have h0 : 0 < squeezeDenom q R u := zero_lt_one.trans_le (one_le_squeezeDenom hq hR u)
  rw [show deriv (fun u => u / squeezeDenom q R u) u = _ from
    ((hasDerivAt_id u).div hd h0.ne').deriv]
  exact div_pos (by simpa using h) (by positivity)

/-- The squeeze is injective. -/
theorem injective_fibreSqueeze (hq : 0 < q) (hR : q < R) :
    Injective (fibreSqueeze q R : B → B) := by
  intro v w h
  have h1 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := (strictMono_div_squeezeDenom hq hR).injective <|
    (norm_fibreSqueeze_sq hq hR v).symm.trans ((congrArg (‖·‖ ^ 2) h).trans
      (norm_fibreSqueeze_sq hq hR w))
  rw [fibreSqueeze, fibreSqueeze, h1] at h
  exact smul_right_injective B (inv_ne_zero (Real.sqrt_ne_zero'.2
    (zero_lt_one.trans_le (one_le_squeezeDenom hq hR _)))) h

/-- The squeeze is an immersion. -/
theorem injective_fderiv_fibreSqueeze (hq : 0 < q) (hR : q < R) (v : B) :
    Injective (fderiv ℝ (fibreSqueeze q R) v) := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeezeDenom hq hR (‖v‖ ^ 2)
  have h0 : 0 < squeezeDenom q R (‖v‖ ^ 2) := zero_lt_one.trans_le (one_le_squeezeDenom hq hR _)
  have hs : 0 < √(squeezeDenom q R (‖v‖ ^ 2)) := Real.sqrt_pos.2 h0
  have hk : HasDerivAt (fun u => (√(squeezeDenom q R u))⁻¹)
      (-(d / (2 * √(squeezeDenom q R (‖v‖ ^ 2)))) / √(squeezeDenom q R (‖v‖ ^ 2)) ^ 2) (‖v‖ ^ 2) :=
    (hd.sqrt h0.ne').inv hs.ne'
  have h1 := (hk.comp_hasFDerivAt v (hasStrictFDerivAt_norm_sq v).hasFDerivAt).smul
    (hasFDerivAt_id v)
  have h2 : fderiv ℝ (fibreSqueeze q R) v = _ := h1.fderiv
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [h2] at hw
  set s := √(squeezeDenom q R (‖v‖ ^ 2)) with hs'
  have hw : s⁻¹ • w + (-(d / (2 * s)) / s ^ 2 * (2 * inner ℝ v w)) • v = 0 := by
    simpa [mul_comm, mul_assoc] using hw
  have h3 : inner ℝ v w = 0 := by
    have h4 := congrArg (inner ℝ v) hw
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      inner_zero_right] at h4
    have h5 : (s ^ 2 - ‖v‖ ^ 2 * d) * inner ℝ v w = 0 := by
      have h6 := congrArg (s ^ 3 * ·) h4
      field_simp at h6
      linarith
    refine (mul_eq_zero.1 h5).resolve_left (sub_pos.2 ?_).ne'
    rwa [hs', Real.sq_sqrt h0.le]
  rw [h3, mul_zero, mul_zero, zero_smul, add_zero] at hw
  exact (smul_eq_zero.1 hw).resolve_left (inv_ne_zero hs.ne')

/-- The squeeze is smooth in the radii as well. -/
theorem contDiff_fibreSqueeze {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {q R : A → ℝ}
    {f : A → B} (hq : ContDiff ℝ ∞ q) (hR : ContDiff ℝ ∞ R) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ a, 0 < q a) (h1 : ∀ a, q a < R a) :
    ContDiff ℝ ∞ fun a => fibreSqueeze (q a) (R a) (f a) := by
  have h2 : ContDiff ℝ ∞ fun a => squeezeDenom (q a) (R a) (‖f a‖ ^ 2) :=
    contDiff_const.add ((((hf.norm_sq ℝ).sub hq).div hR fun a => ((h0 a).trans (h1 a)).ne').mul
      (expNegInvGlue.contDiff.comp (((hf.norm_sq ℝ).sub hq).div (hR.sub hq)
        fun a => (sub_pos.2 (h1 a)).ne')))
  have h3 (a : A) : 0 < squeezeDenom (q a) (R a) (‖f a‖ ^ 2) :=
    zero_lt_one.trans_le (one_le_squeezeDenom (h0 a) (h1 a) _)
  exact ((h2.sqrt fun a => (h3 a).ne').inv fun a => (Real.sqrt_pos.2 (h3 a)).ne').smul hf

/-- A map over the first factor is an immersion when it is one on the fibres. -/
theorem injective_fderiv_prodMk_fst {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : A × B → B} {p : A × B} (hf : DifferentiableAt ℝ f p)
    (h : Injective (fderiv ℝ (fun b => f (p.1, b)) p.2)) :
    Injective (fderiv ℝ (fun p : A × B => (p.1, f p)) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hf.hasFDerivAt
  rw [show fderiv ℝ (fun p : A × B => (p.1, f p)) p = _ from h1.fderiv] at hv
  have h2 : v.1 = 0 := congrArg Prod.fst hv
  have h3 : fderiv ℝ f p v = 0 := congrArg Prod.snd hv
  have h4 : HasFDerivAt (fun b => f (p.1, b)) _ p.2 :=
    HasFDerivAt.comp p.2 (f := fun b => (p.1, b)) hf.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  rw [h4.fderiv] at h
  refine Prod.ext h2 (h (Eq.trans ?_ (map_zero _).symm))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← h2]
  exact h3

/-- A map of a half-space given by an immersion of `ℝⁿ` that carries its boundary into itself is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_of_ambient {n : ℕ} [NeZero n]
    {f : EuclideanHalfSpace n → EuclideanHalfSpace n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ ∞ F)
    (h : ∀ x, (f x).1 = F x.1) (hi : ∀ x, Injective (fderiv ℝ F x))
    (h0 : ∀ x, x.1 0 = 0 → (f x).1 0 = 0) : IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ f := by
  have hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f := fun x =>
    contMDiffAt_of_ambient hF.contDiffAt (.of_forall h)
  refine fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hf ?_
    (.of_forall fun y hy => Manifold.HalfSpace.mem_boundary_iff.2
      (h0 y (Manifold.HalfSpace.mem_boundary_iff.1 hy)))
  have h1 : mfderiv (𝓡∂ n) (𝓡 n) ((fun x : EuclideanHalfSpace n => x.1) ∘ f) x =
      mfderiv (𝓡∂ n) (𝓡 n) (F ∘ fun x : EuclideanHalfSpace n => x.1) x := by
    rw [show (fun x : EuclideanHalfSpace n => x.1) ∘ f = _ from funext h]
    rfl
  rw [mfderiv_comp x ((contMDiff_val_halfSpace (k := ∞) _).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp)), mfderiv_val_halfSpace, mfderiv_comp x
    (hF.differentiable (by simp) _).mdifferentiableAt
    ((contMDiff_val_halfSpace (k := ∞) _).mdifferentiableAt (by simp)), mfderiv_val_halfSpace,
    mfderiv_eq_fderiv] at h1
  have h2 : Bijective (fderiv ℝ F x.1) :=
    ⟨hi x.1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ F x.1).toLinearMap)).1 (hi x.1)⟩
  rwa [show ⇑(fderiv ℝ F x.1) = mfderiv (𝓡∂ n) (𝓡∂ n) f x from
    funext fun v => (DFunLike.congr_fun h1 v).symm] at h2

end FurtherNotions.RelativeHandlebody

end
