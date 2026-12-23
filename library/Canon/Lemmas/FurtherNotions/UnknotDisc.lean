/-
The knots of the three-sphere that bound a disc are the trivial ones.
-/
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.Knot.Menasco.UnknotSummand
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SpanningDisc
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Trivial knots bound discs

A knot of the three-sphere is called trivial when it is isotopic to the round circle, and also when
it is the boundary of an embedded disc.  The two notions agree.

## Main statements

* `FurtherNotions.UnknotDisc.isotopicB_unknot_iff_exists_image_eq_carrier`: the comparison in the
  three-sphere.
* `FurtherNotions.UnknotDisc.isotopicB_unknot_of_image_eq_carrier`: a knot of `ℝ³` that bounds a disc
  is trivial.
-/

open Function Metric Set
open scoped ContDiff Manifold

namespace FurtherNotions.UnknotDisc

open Knot

/-- **A knot that bounds a disc is trivial.**  If the image of a knot of `ℝ³` is the boundary of a
smoothly embedded disc, then the knot is isotopic to the round circle. -/
theorem isotopicB_unknot_of_image_eq_carrier {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d) (hinj : InjOn d (closedBall 0 1))
    (himm : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d w))
    (hK : d '' sphere 0 1 = K.carrier) : K.IsotopicB unknot := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs : ContDiff ℝ ∞ (SpanningDisc.circles d 1) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => ((1 : ℝ), t) := contDiff_const.prodMk contDiff_id
    have h2 := (SpanningDisc.contDiff_circles hd).comp h
    exact h2
  obtain ⟨B, hB⟩ : ∃ B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ (i : Fin 1) (t : ℝ), B i t = d (Complex.exp (t * Complex.I)) :=
    ⟨Link.ofContDiff (fun _ => SpanningDisc.circles d 1) (fun _ => hs)
      (fun _ => SpanningDisc.periodic_circles d 1)
      (fun _ t => SpanningDisc.deriv_circles_ne_zero hd himm h1 t)
      (fun i j _ _ h => ⟨Subsingleton.elim i j,
        SpanningDisc.circles_injective hd hinj (himm 0 (by simp)) h1 h⟩),
      fun _ t => SpanningDisc.circles_one hd t⟩
  obtain ⟨L, hL, hL0, -⟩ := SpanningDisc.exists_isotopic_flat B 0 hd hinj himm
    (fun t => (hB 0 t).symm) fun j hj => (hj (Subsingleton.elim j 0)).elim
  have hu : L = unknot := Link.ext fun i t => by
    rw [Subsingleton.elim i 0, hL0]
    rfl
  have hL' : B.IsotopicB unknot := hu ▸ hL
  have hc : K.carrier = B.carrier := by
    rw [← hK, ← Complex.range_exp_mul_I, ← range_comp]
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range, comp_apply, hB]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  exact Link.isotopicB_unknot_of_unorientedEquivalent
    ((Link.unorientedEquivalent_of_carrier_eq K B hc).trans
      (hL'.trans trivialLink_one_isotopic_unknot.symm).equivalent.unorientedEquivalent)

/-- **A knot of the three-sphere is trivial exactly when it bounds a disc.**  The knot `K` is
isotopic to the round circle if and only if its image is the boundary of a smoothly embedded disc:
there is a smooth map `d` of the plane into the sphere, injective with injective differential on the
closed unit disc, that maps the unit circle onto `K`. -/
theorem isotopicB_unknot_iff_exists_image_eq_carrier
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    K.IsotopicB unknot.toSphere ↔
      ∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧
        InjOn d (closedBall 0 1) ∧
        (∀ w ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w)) ∧
        d '' sphere 0 1 = K.carrier := by
  have hcar : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      L.carrier = range (L 0) := fun L => by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨i, h⟩ => Subsingleton.elim i 0 ▸ h, fun h => ⟨0, h⟩⟩
  constructor
  · intro h
    obtain ⟨ψ, -, -, hψ⟩ := h.symm.exists_diffeomorph_family_sphere
    obtain ⟨f, hf⟩ : ∃ f : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ w, f w = !₂[w.re, w.im, 0] :=
      ⟨Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
        Complex.imCLM.smulRight (EuclideanSpace.single 1 1), fun w => by
          ext i
          fin_cases i <;> simp⟩
    have hf0 : Injective f := fun w w' h => by
      rw [hf, hf] at h
      exact Complex.ext (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h)
        (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h)
    have h1 : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ f := f.contDiff.contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (stereoInv ∘ f) := contMDiff_stereoInv.comp h1
    refine ⟨ψ 1 ∘ stereoInv ∘ f, (ψ 1).contMDiff.comp h2,
      ((ψ 1).injective.comp (stereoInv_injective.comp hf0)).injOn, fun w _ => ?_, ?_⟩
    · rw [mfderiv_comp w ((ψ 1).contMDiff.mdifferentiableAt (by simp))
        (h2.mdifferentiableAt (by simp)),
        mfderiv_comp w (contMDiff_stereoInv.mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, f.fderiv]
      exact ((ψ 1).mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        ((mfderiv_stereoInv_injective _).comp hf0)
    · rw [← Complex.range_exp_mul_I, ← range_comp, hcar]
      refine congrArg range (funext fun t => ?_)
      rw [← hψ 0 t, Link.toSphere_apply]
      refine congrArg (fun x => ψ 1 (stereoInv x)) ((hf _).trans ?_)
      rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
  · rintro ⟨d, hd, hinj, himm, hK⟩
    obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
    obtain ⟨ψ, -, -, hψ⟩ := hk.exists_diffeomorph_family_sphere
    obtain ⟨Φ, d₀, hΦ, hd₀, hinj₀, himm₀, hkey⟩ :=
      Kirby.exists_diffeomorph_sphere_stereoInv_disc (d := ψ 1 ∘ d) ((ψ 1).contMDiff.comp hd)
        ((ψ 1).injective.comp_injOn hinj) (fun w hw => by
          rw [mfderiv_comp w ((ψ 1).contMDiff.mdifferentiableAt (by simp))
            (hd.mdifferentiableAt (by simp))]
          exact ((ψ 1).mfderivToContinuousLinearEquiv (by simp) _).injective.comp (himm w hw))
        k.toSphere.isClosed_carrier (by
          rw [hcar]
          rintro _ ⟨t, rfl⟩
          exact stereoInv_apply_three_ne_one _)
    refine hk.trans (isotopicB_unknot_of_image_eq_carrier hd₀ hinj₀ himm₀
      (stereoInv_injective.image_injective ?_)).toSphere
    have h1 : stereoInv '' k.carrier = k.toSphere.carrier := (Link.carrier_map k _ _ _ _).symm
    have h2 : stereoInv '' (d₀ '' sphere 0 1) = (fun x => Φ (ψ 1 x)) '' K.carrier := by
      rw [← hK, image_image, image_image]
      exact image_congr fun w _ => hkey w
    rw [h1, h2, hcar, hcar, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [comp_apply, hψ]
    exact hΦ _ (mem_iUnion.2 ⟨0, t, rfl⟩)

end FurtherNotions.UnknotDisc
