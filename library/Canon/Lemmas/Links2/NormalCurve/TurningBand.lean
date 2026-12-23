/-
Bands over the unit circle of the plane that make full turns.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.Kauffman.Unlink
import Canon.Published2.NormalCurve.Basic

/-!
# Turning bands over the unit circle

In the thickened plane `ℂ × ℝ` the band `Published2.NormalCurve.turningBand k` is an annulus whose
central curve is the unit circle at height zero. It stands vertically over the point `1` and makes
`k` full turns about the circle. The framing tells these annuli apart.

## Main results

* `Published2.NormalCurve.isCurveSystem_unitCircle`: the unit circle is a multicurve.
* `Published2.NormalCurve.turningBand_core`: the central curve of the turning bands.
* `Published2.NormalCurve.not_isotopicB_turningLink`: the annulus without turns is not isotopic to
  the annulus with one turn.
-/

open scoped Manifold ContDiff
open Skein Skein.ComplexPlane KauffmanSphere KauffmanSphere.Unlink

noncomputable section

namespace Published2.NormalCurve

/-- The unit circle of the complex plane, as a closed curve of period one. -/
def unitCircle (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

/-- The unit circle is a multicurve. -/
theorem isCurveSystem_unitCircle : IsCurveSystem 𝓘(ℝ, ℂ) fun _ : Fin 1 => unitCircle := by
  have hd : ∀ t : ℝ, HasDerivAt unitCircle (unitCircle t * (2 * Real.pi * Complex.I)) t := fun t => by
    have h := ((((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi : ℂ)).mul_const
      Complex.I)).cexp
    rw [Complex.ofReal_one, mul_one] at h
    exact h
  refine ⟨inferInstance, fun _ => contMDiff_iff_contDiff.2 ?_, fun _ t => ?_, fun _ t => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint, fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩⟩
  · exact Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  · show Complex.exp _ = Complex.exp _
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  · rw [mfderiv_eq_fderiv]
    have h : fderiv ℝ unitCircle t 1 = unitCircle t * (2 * Real.pi * Complex.I) := (hd t).deriv
    exact fun h0 => mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero]) (h.symm.trans h0)
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h3 : (s : ℂ) = t + k := mul_right_cancel₀ h2 (by linear_combination hk)
    have h4 : s = t + k := by exact_mod_cast h3
    exact ⟨-k, by rw [h4]; push_cast; ring⟩

/-- The band over the unit circle of the complex plane that stands vertically over the point `1` and
makes `k` full turns about the circle. -/
def turningBand (k : ℤ) (i : Fin 1) (p : ℝ × ℝ) : ℂ × ℝ :=
  ofSpace (twistBand i (fun s => Real.cos (Real.pi / 2 + k * (2 * Real.pi * s)))
    (fun s => Real.sin (Real.pi / 2 + k * (2 * Real.pi * s))) p)

/-- The central curve of the band is the unit circle at height zero. -/
theorem turningBand_core (k : ℤ) (i : Fin 1) (t : ℝ) :
    turningBand k i (t, 0) = (unitCircle t, 0) := by
  obtain rfl := Subsingleton.elim i 0
  refine spaceDiffeomorph.injective (Eq.trans (spaceDiffeomorph.apply_symm_apply _) ?_)
  rw [twistBand_apply]
  refine Knot.coords3_injective (Eq.trans ?_ (coords3_toSpace _).symm)
  have h : unitCircle t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    simp [unitCircle]
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [Knot.coords3_apply, unlinkCentre]

/-- The turning band is an embedded annulus. -/
theorem isBandFamily_turningBand (k : ℤ) :
    IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (turningBand k) := by
  have h := isBandFamily_twistBand_angle (n := 1)
    (Θ := fun _ s => Real.pi / 2 + k * (2 * Real.pi * s)) (fun _ => by fun_prop) (fun _ => k)
    fun _ s => by ring
  exact h.comp_of_injOn (f := ofSpace) contMDiff_ofSpace spaceDiffeomorph.symm.injective.injOn
    (fun x _ => ((spaceDiffeomorph.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).injective) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The framed link of the turning band. -/
def turningLink (k : ℤ) : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
  ⟨_, 1, turningBand k, isBandFamily_turningBand k, rfl⟩

/-- The annulus over the unit circle that stands vertically everywhere is not isotopic to the annulus
that makes one full turn about the circle: the total framings differ by one. -/
theorem not_isotopicB_turningLink : ¬ (turningLink 0).IsotopicB (turningLink 1) := by
  intro h
  obtain ⟨o, ho⟩ := exists_orientation_preserves
  have h1 := FramedLink.IsotopicB.map contMDiff_toSpace injective_toSpace ho h
  have hclass : ∀ k : ℤ, ((framedUnlink 1).twist fun _ => k).skeinClass = Quotient.mk
      (FramedLink.isotopySetoid 𝓘(ℝ, E3) E3) ((turningLink k).map toSpace) := fun k => by
    refine skeinClass_twist_framedUnlink (Θ := fun _ s => Real.pi / 2 + k * (2 * Real.pi * s))
      (fun _ => by fun_prop) _ (fun _ s => by ring) ?_
    rw [FramedLink.coe_map contMDiff_toSpace injective_toSpace ho]
    ext x
    constructor
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, (spaceDiffeomorph.apply_symm_apply _).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨_, ⟨i, s, t, ht, rfl⟩, spaceDiffeomorph.apply_symm_apply _⟩
  obtain ⟨L, L', hL, hL', ht⟩ := exists_isFramingTwist_twist (0 : Fin 1 → ℤ) 0
  have h0 := hclass 0
  have h2 := hclass 1
  rw [show (fun _ : Fin 1 => (0 : ℤ)) = 0 from rfl, hL] at h0
  rw [show (fun _ : Fin 1 => (1 : ℤ)) = 0 + Pi.single 0 1 by
    funext i
    obtain rfl := Subsingleton.elim i 0
    simp, hL'] at h2
  have f0 := FramedLink.IsotopicB.framing_eq (Quotient.exact h0)
  have f1 := FramedLink.IsotopicB.framing_eq (Quotient.exact h2)
  have f2 := FramedLink.IsotopicB.framing_eq h1
  have f3 := IsFramingTwist.framing_eq ht
  omega

end Published2.NormalCurve
