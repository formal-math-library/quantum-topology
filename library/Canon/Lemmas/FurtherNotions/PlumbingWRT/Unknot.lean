/-
The bracket of a threading along the zero-framed unknot.
-/
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Framing
import Canon.Lemmas.Skein.Bracket.Functional
import Canon.Lemmas.Skein.ChebyshevFrobenius.TrivialComponent
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.ThreadFramedCurve

/-!
# The zero-framed unknot

A framed knot of space that is isotopic to the plane circle and has self-linking number zero is
isotopic to the circle with its radial field.  The thin annulus of this field is a standard
annulus, so the bracket of a polynomial threaded along it is the value at the bracket of a loop.

## Main results

* `FurtherNotions.PlumbingWRT.bracket_thread_unknot`: the bracket of a threading along the unknot.
-/

open scoped Manifold ContDiff
open Polynomial Skein

noncomputable section

namespace FurtherNotions.PlumbingWRT

/-- The annulus around the plane circle that is swept out by its radial field is the standard
flat annulus, scaled. -/
theorem bandOfWidth_radialCircle (i : Fin 1) (q : ℝ × ℝ) :
    Knot.radialCircle.bandOfWidth (1 / 3) i q = (2 / 3 : ℝ) • tiltedBand 0 q := by
  show Knot.unknotCurve _ + (1 / 3 * q.2) • Knot.unknotCurve _ = _
  ext k
  fin_cases k <;> simp [Knot.unknotCurve, tiltedBand] <;> ring

/-- **The zero-framed unknot.** The bracket of a polynomial `P` threaded along a framed unknot of
space with self-linking number zero is the value of `P` at `-A² - A⁻²`. -/
theorem bracket_thread_unknot {R : Type*} [CommRing R] (A : Rˣ)
    {F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hF : F.toLink.IsotopicB Knot.unknot)
    (hF0 : HasSelfLinking F 0) {w : ℝ} (hw : 0 < w) (hb : IsBandFamily (𝓡 3) (F.bandOfWidth w))
    (P : Fin 1 → R[X]) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A P (F.bandOfWidth w)) =
      (P 0).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
  have hcircle : HasSelfLinking Knot.radialCircle 0 := ⟨1, one_pos, fun ε _ _ i => by
    rw [Knot.radialCircle.linkingIntegral_pushoff_eq_zero_of_flat i (fun _ => rfl) fun _ => rfl]
    simp⟩
  have hband : ∀ c : ℝ, 0 < c → IsBandFamily (𝓡 3) fun (_ : Fin 1) q => c • tiltedBand 0 q :=
    fun c hc => (isBandFamily_tiltedBand 0).comp_of_preserves
      (contDiff_id.const_smul c).contMDiff (smul_right_injective _ hc.ne')
      (preserves_smul_euclidean hc)
  have hradial : Knot.radialCircle.bandOfWidth (1 / 3) =
      fun (_ : Fin 1) q => (2 / 3 + (0 : ℝ) / 3) • tiltedBand 0 q := by
    funext i q
    rw [bandOfWidth_radialCircle]
    norm_num
  have hflat : (fun (_ : Fin 1) q => (2 / 3 + (1 : ℝ) / 3) • tiltedBand 0 q) =
      fun _ => tiltedBand 0 := by
    funext _ q
    norm_num
  have hP : P = fun _ => P 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [(hF0.isotopic hcircle hF).thread_bandOfWidth_eq _ A hw (by norm_num) hb
      (hradial ▸ hband _ (by norm_num)) P, hradial,
    thread_eq_of_family _ A (B := fun u (_ : Fin 1) q => (2 / 3 + u / 3) • tiltedBand 0 q)
      (fun _ => ((contDiff_const.add (contDiff_fst.div_const 3)).smul
        (contDiff_tiltedBand.comp (contDiff_const.prodMk contDiff_snd))).contMDiff)
      (fun u hu => hband _ (by linarith [hu.1])) P,
    hflat, hP, thread_tiltedBand_zero, map_smul, SkeinModule.bracket_mk,
    FramedLink.bracket_empty, smul_eq_mul, mul_one]
  congr 1
  push_cast
  ring

end FurtherNotions.PlumbingWRT
