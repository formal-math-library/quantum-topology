/-
Flat closed bands on the once-punctured torus.
-/
import Canon.Lemmas.Links2.NormalCurve.TorusCurves
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Flat bands on the once-punctured torus

A framed link in the thickened once-punctured torus has *flat* framing when its bands lie at one
height.  Such a band is an annulus on the surface, given by two angles that depend on two
parameters.

* `Published2.TransverseTangle.isBandFamily_of_angles`: when two angles give an embedded annulus.
* `Published2.TransverseTangle.flatLevel`: the flat band around a parallel of the meridian.
* `Published2.TransverseTangle.flatRing R`: the flat band of the circles of radius `R y / 8` about
  the point `(1 / 8, 1 / 2)`, up to a distortion of the second coordinate.
* `Published2.TransverseTangle.flatCircle`: the flat band around a circle that touches the
  longitude.
-/

open scoped Manifold ContDiff Topology
open Set Real Surface Skein Published2.NormalCurve

attribute [local instance] finrank_real_complex_fact'

namespace Published2.TransverseTangle

/-- **Flat bands by angles.**  A map into the once-punctured torus at the height `0` with the angles
`2π u` and `2π v` is a closed band if it has period one, if the two angles have independent
differentials, and if they separate the points of the strip up to the period. -/
theorem isBandFamily_of_angles {b : ℝ × ℝ → puncturedTorus × ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ p, ((b p).1 : Circle × Circle) = (Circle.exp (2 * π * u p), Circle.exp (2 * π * v p)))
    (hb0 : ∀ p, (b p).2 = 0) (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ∀ w, fderiv ℝ u p w = 0 → fderiv ℝ v p w = 0 → w = 0)
    (heq : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 →
      Circle.exp (2 * π * u p) = Circle.exp (2 * π * u q) →
      Circle.exp (2 * π * v p) = Circle.exp (2 * π * v q) → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ b := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun p => Circle.exp (2 * π * u p) :=
      contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun p => Circle.exp (2 * π * v p) :=
      contMDiff_circleExp.comp (contDiff_const.mul hv).contMDiff
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun p => (b p).1 := by
      rw [Manifold.contMDiff_opens_iff]
      exact (h1.prodMk h2).congr hb
    have h4 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p => (b p).2 :=
      (contMDiff_const (c := (0 : ℝ))).congr hb0
    exact h3.prodMk h4
  -- the differential of an angle vanishes where that of the band does
  have key : ∀ {g : puncturedTorus → Circle} {θ : ℝ × ℝ → ℝ} {p w : ℝ × ℝ},
      ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ g → ContDiff ℝ ∞ θ →
      (∀ q, g (b q).1 = Circle.exp (2 * π * θ q)) →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b p w = 0 → fderiv ℝ θ p w = 0 := by
    intro g θ p w hg hθ hgb hw
    let φ : puncturedTorus × ℝ → ℝ := fun x => imagMul (Circle.exp (-(2 * π * θ p))) (g x.1)
    have hφ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ :=
      (contMDiff_imagMul _).comp (hg.comp contMDiff_fst)
    have h1 := mfderiv_comp p (hφ.mdifferentiable (by simp) (b p))
      (hsmooth.mdifferentiable (by simp) p)
    have h2 : φ ∘ b = fun q => sin (2 * π * θ q - 2 * π * θ p) := by
      funext q
      simp only [φ, Function.comp_apply]
      rw [hgb, imagMul, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, sub_eq_add_neg]
    have h3 : HasFDerivAt (fun q => sin (2 * π * θ q - 2 * π * θ p))
        (cos (2 * π * θ p - 2 * π * θ p) • (2 * π) • fderiv ℝ θ p) p :=
      ((((hθ.differentiable (by simp) p).hasFDerivAt).const_mul (2 * π)).sub_const _).sin
    rw [h2, mfderiv_eq_fderiv, h3.fderiv, sub_self, cos_zero, one_smul] at h1
    have h4 : (2 * π) • fderiv ℝ θ p w = 0 :=
      (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h1).trans <|
        (congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) φ (b p)) hw).trans
          (map_zero _)
    exact (smul_eq_zero.1 h4).resolve_left (by positivity)
  refine ⟨fun _ => hsmooth, fun _ => hper, fun _ s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine (injective_iff_map_eq_zero _).2 fun w hw => hinj (s, t) ht w ?_ ?_
    · exact key contMDiff_coordinates.1 hu (fun q => congrArg Prod.fst (hb q)) hw
    · exact key contMDiff_coordinates.2 hv (fun q => congrArg Prod.snd (hb q)) hw
  · have h1 := congrArg (fun x : puncturedTorus × ℝ => (x.1 : Circle × Circle)) h
    simp only [hb] at h1
    exact ⟨Subsingleton.elim _ _, heq (s, t) (s', t') ht ht' (congrArg Prod.fst h1)
      (congrArg Prod.snd h1)⟩

/-- The height `1 / 2 + arctan y / π` between `0` and `1`, which increases with `y`. -/
noncomputable def flatHeight (y : ℝ) : Ioo (0 : ℝ) 1 :=
  ⟨1 / 2 + arctan y / π, by
    have h1 : -(1 / 2) < arctan y / π := by
      rw [lt_div_iff₀ pi_pos]
      linarith [neg_pi_div_two_lt_arctan y]
    have h2 : arctan y / π < 1 / 2 := by
      rw [div_lt_iff₀ pi_pos]
      linarith [arctan_lt_pi_div_two y]
    constructor <;> linarith⟩

/-- The flat band around the parallel of the meridian at the height `1 / 2`.  It is swept out by the
parallels at the heights near `1 / 2`. -/
noncomputable def flatLevel (p : ℝ × ℝ) : puncturedTorus × ℝ :=
  (level (flatHeight p.2) p.1, 0)

/-- The flat band around a parallel of the meridian is a closed band. -/
theorem isBandFamily_flatLevel :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => flatLevel := by
  have hv : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => 1 / 2 + arctan p.2 / π)
      ((1 / (1 + p.2 ^ 2) * π⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p => by
    have h1 := (((hasDerivAt_arctan p.2).div_const π).const_add (1 / 2)).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    rwa [div_eq_mul_inv] at h1
  refine isBandFamily_of_angles (u := Prod.fst) (v := fun p => 1 / 2 + arctan p.2 / π) contDiff_fst
    (contDiff_const.add ((contDiff_arctan.comp contDiff_snd).div_const π)) (fun p => rfl)
    (fun p => rfl) (fun s t => Prod.ext (periodic_level _ s) rfl) (fun p _ w h1 h2 => ?_)
    fun p q _ _ h1 h2 => ?_
  · rw [fderiv_fst] at h1
    rw [(hv p).fderiv] at h2
    have h3 : 1 / (1 + p.2 ^ 2) * π⁻¹ * w.2 = 0 := h2
    have h4 : 1 / (1 + p.2 ^ 2) * π⁻¹ ≠ 0 := by positivity
    exact Prod.ext h1 ((mul_eq_zero.1 h3).resolve_left h4)
  · obtain ⟨h3, h4⟩ := eq_of_level_eq (c := flatHeight p.2) (d := flatHeight q.2) (s := p.1)
      (t := q.1) (Subtype.ext (Prod.ext h1 h2))
    have h5 : 1 / 2 + arctan p.2 / π = 1 / 2 + arctan q.2 / π := congrArg Subtype.val h3
    exact ⟨arctan_injective ((div_left_inj' pi_ne_zero).1 (add_left_cancel h5)), h4⟩

/-- The second coordinate of a flat ring, which is between `3 / 8` and `5 / 8`. -/
theorem ring_mem_Ioo (x : ℝ) : 1 / 2 + arctan x / (4 * π) ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  have h1 : -(1 / 8) < arctan x / (4 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [neg_pi_div_two_lt_arctan x]
  have h2 : arctan x / (4 * π) < 1 / 8 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [arctan_lt_pi_div_two x]
  constructor <;> linarith

/-- The flat ring with the radii `R`.  It is swept out by circles about the point `(1 / 8, 1 / 2)`,
the one at the height `y` having the radius `R y / 8` in the first coordinate.  The second
coordinate is distorted, so that all these circles lie in the square whose sides are glued. -/
noncomputable def flatRing (R : ℝ → ℝ) (p : ℝ × ℝ) : puncturedTorus × ℝ :=
  (angleCurve (fun t => (1 + R p.2 * cos (2 * π * t)) / 8)
    (fun t => 1 / 2 + arctan (R p.2 * sin (2 * π * t)) / (4 * π))
    (fun t => exp_ne_one ⟨1 / 2 + arctan (R p.2 * sin (2 * π * t)) / (4 * π), by
      have h := ring_mem_Ioo (R p.2 * sin (2 * π * t))
      constructor <;> linarith [h.1, h.2]⟩) p.1, 0)

/-- A flat ring is a closed band if its radius is monotone and not too large. -/
theorem isBandFamily_flatRing {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hR0 : ∀ y, |y| ≤ 1 → 0 < R y ∧ R y ≤ 3 / 2) (hR' : ∀ y, |y| ≤ 1 → deriv R y ≠ 0)
    (hi : ∀ y z, |y| ≤ 1 → |z| ≤ 1 → R y = R z → y = z) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => flatRing R := by
  have hper : ∀ s : ℝ, 2 * π * (s + 1) = 2 * π * s + 2 * π := fun s => by ring
  refine isBandFamily_of_angles (u := fun p => (1 + R p.2 * cos (2 * π * p.1)) / 8)
    (v := fun p => 1 / 2 + arctan (R p.2 * sin (2 * π * p.1)) / (4 * π))
    (by fun_prop) (contDiff_const.add ((contDiff_arctan.comp (by fun_prop)).div_const _))
    (fun p => rfl) (fun p => rfl) (fun s t => ?_) (fun p hp w h1 h2 => ?_)
    fun p q hp hq h1 h2 => ?_
  · simp only [flatRing, angleCurve, hper, cos_add_two_pi, sin_add_two_pi]
  · have hρ : HasFDerivAt (fun p : ℝ × ℝ => R p.2)
        (deriv R p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hR.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
    have hθ : HasFDerivAt (fun p : ℝ × ℝ => 2 * π * p.1)
        ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul (2 * π)
    have hu := (((hasDerivAt_id _).const_add 1).div_const 8).comp_hasFDerivAt p (hρ.mul hθ.cos)
    have hv := (((hasDerivAt_arctan _).div_const (4 * π)).const_add (1 / 2)).comp_hasFDerivAt p
      (hρ.mul hθ.sin)
    have h3 : cos (2 * π * p.1) * (deriv R p.2 * w.2) -
        R p.2 * (sin (2 * π * p.1) * (2 * π * w.1)) = 0 := by
      have h := (DFunLike.congr_fun hu.fderiv w).symm.trans h1
      simp at h
      linarith
    have h4 : sin (2 * π * p.1) * (deriv R p.2 * w.2) +
        R p.2 * (cos (2 * π * p.1) * (2 * π * w.1)) = 0 := by
      have h := (DFunLike.congr_fun hv.fderiv w).symm.trans h2
      have hC : 1 / (1 + (R p.2 * sin (2 * π * p.1)) ^ 2) / (4 * π) ≠ 0 := by positivity
      refine (mul_eq_zero.1 (Eq.trans ?_ h)).resolve_left hC
      simp
      ring
    have h5 := sin_sq_add_cos_sq (2 * π * p.1)
    have h6 : deriv R p.2 * w.2 = 0 := by
      linear_combination cos (2 * π * p.1) * h3 + sin (2 * π * p.1) * h4 - deriv R p.2 * w.2 * h5
    have h7 : R p.2 * (2 * π) * w.1 = 0 := by
      linear_combination cos (2 * π * p.1) * h4 - sin (2 * π * p.1) * h3 -
        R p.2 * (2 * π) * w.1 * h5
    have h8 := (hR0 p.2 hp).1
    exact Prod.ext ((mul_eq_zero.1 h7).resolve_left (by positivity))
      ((mul_eq_zero.1 h6).resolve_left (hR' p.2 hp))
  · obtain ⟨hp0, hp1⟩ := hR0 p.2 hp
    obtain ⟨hq0, hq1⟩ := hR0 q.2 hq
    have hc : ∀ x r : ℝ, 0 < r → r ≤ 3 / 2 → |r * cos x| ≤ 3 / 2 := fun x r h h' => by
      rw [abs_mul, abs_of_pos h]
      nlinarith [abs_cos_le_one x, abs_nonneg (cos x)]
    have h3 := eq_of_abs_sub_lt_one h1 <| by
      have h4 := abs_le.1 (hc (2 * π * p.1) _ hp0 hp1)
      have h5 := abs_le.1 (hc (2 * π * q.1) _ hq0 hq1)
      rw [abs_lt]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    have h4 := eq_of_abs_sub_lt_one h2 <| by
      have h5 := ring_mem_Ioo (R p.2 * sin (2 * π * p.1))
      have h6 := ring_mem_Ioo (R q.2 * sin (2 * π * q.1))
      rw [abs_lt]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    have h5 : R p.2 * cos (2 * π * p.1) = R q.2 * cos (2 * π * q.1) := by linarith
    have h6 : R p.2 * sin (2 * π * p.1) = R q.2 * sin (2 * π * q.1) :=
      arctan_injective ((div_left_inj' (by positivity : 4 * π ≠ 0)).1 (add_left_cancel h4))
    have h7 : R p.2 = R q.2 := by
      refine (pow_left_inj₀ hp0.le hq0.le two_ne_zero).1 ?_
      linear_combination (R p.2 * cos (2 * π * p.1) + R q.2 * cos (2 * π * q.1)) * h5 +
        (R p.2 * sin (2 * π * p.1) + R q.2 * sin (2 * π * q.1)) * h6 -
        R p.2 ^ 2 * sin_sq_add_cos_sq (2 * π * p.1) + R q.2 ^ 2 * sin_sq_add_cos_sq (2 * π * q.1)
    rw [h7] at h5 h6
    refine ⟨hi _ _ hp hq h7, exists_int_of_exp_eq (Circle.ext ?_)⟩
    rw [Circle.coe_exp, Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · simpa only [Complex.exp_ofReal_mul_I_re] using mul_left_cancel₀ hq0.ne' h5
    · simpa only [Complex.exp_ofReal_mul_I_im] using mul_left_cancel₀ hq0.ne' h6

/-- The flat band around the circle of radius `1 / 8` about the point `(1 / 8, 1 / 2)`, up to a
distortion of the second coordinate.  This circle touches the longitude. -/
noncomputable def flatCircle : ℝ × ℝ → puncturedTorus × ℝ := flatRing fun y => 1 + y / 2

/-- The flat band around the circle that touches the longitude is a closed band. -/
theorem isBandFamily_flatCircle :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => flatCircle := by
  refine isBandFamily_flatRing (by fun_prop) (fun y hy => ?_) (fun y _ => ?_) fun y z _ _ h => ?_
  · constructor <;> linarith [(abs_le.1 hy).1, (abs_le.1 hy).2]
  · have h : HasDerivAt (fun y : ℝ => 1 + y / 2) (1 / 2) y :=
      ((hasDerivAt_id y).div_const 2).const_add 1
    rw [h.deriv]
    norm_num
  · linarith

end Published2.TransverseTangle
