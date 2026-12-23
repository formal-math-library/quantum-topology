/-
What isotopy to the unknot gives for a knot of the 3-sphere.
-/
import Canon.Knot.SmoothAmbient
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Stereographic
import Canon.Manifold3.WeakReducibility

/-!
# Knots isotopic to the unknot

A knot of the 3-sphere that is isotopic to the unknot is carried onto the great circle by a
diffeomorphism, bounds a smooth disc, the image of the flat disc, and is smoothly ambient
isotopic to the parametrised great circle.

## Main results

* `Knot.exists_isSmoothDisc_sphereUnknot`: the great circle bounds a smooth disc.
* `Knot.Link.IsotopicB.unknot_consequences`: the three consequences of isotopy to the unknot.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The plane as the first two coordinates of three-space. -/
private def planeIncl : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp }

private theorem injective_planeIncl : Injective planeIncl := by
  intro z w h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  exact Complex.ext (by simpa [planeIncl] using h0) (by simpa [planeIncl] using h1)

/-- The great circle bounds the stereographic image of the flat disc. -/
theorem exists_isSmoothDisc_sphereUnknot :
    ∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Manifold3.IsSmoothDisc D sphereUnknot := by
  set f : ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun z => stereoInv (planeIncl z) with hf
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ f :=
    contMDiff_stereoInv.comp planeIncl.contMDiff
  refine ⟨f '' closedBall 0 1, f, ⟨univ, isOpen_univ, subset_univ _, hs.contMDiffOn⟩,
    ((stereoInv_injective.comp injective_planeIncl).injOn), fun z _ => ?_, rfl, ?_⟩
  · rw [show f = stereoInv ∘ planeIncl from rfl,
      mfderiv_comp z (contMDiff_stereoInv.mdifferentiableAt (by simp))
        planeIncl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, planeIncl.fderiv]
    exact (mfderiv_stereoInv_injective (planeIncl z)).comp injective_planeIncl
  · rw [← OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range, mem_image, mem_sphere_zero_iff_norm]
    have key : ∀ t : ℝ, f (Complex.exp (t * Complex.I)) = unknot.toSphere 0 t := by
      intro t
      show stereoInv _ = stereoInv (unknotCurve t)
      congr 1
      ext i
      fin_cases i <;> simp [planeIncl, unknotCurve, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := Complex.norm_eq_one_iff z |>.1 hz
      exact ⟨0, t, (key t).symm⟩
    · rintro ⟨i, t, rfl⟩
      rw [Subsingleton.elim i 0]
      exact ⟨_, Complex.norm_exp_ofReal_mul_I t, key t⟩

/-- **Consequences of isotopy to the unknot.**  A knot of the 3-sphere that is isotopic to the
unknot is carried onto the great circle by a diffeomorphism, bounds a smooth disc and is moved
onto the great circle by a smooth ambient isotopy. -/
theorem Link.IsotopicB.unknot_consequences
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB unknot.toSphere) :
    (∃ g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), g '' K.carrier = sphereUnknot) ∧
      (∃ D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Manifold3.IsSmoothDisc D K.carrier) ∧
      ∃ γ : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        SmoothAmbientIsotopic (𝓡 3) (K 0) γ ∧ range γ = sphereUnknot := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have hr : ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, L.carrier = range (L 0) :=
    fun L => ciSup_unique
  have himg : ψ 1 '' K.carrier = sphereUnknot := by
    rw [← OpenBook.carrier_unknot_toSphere_eq_sphereUnknot, hr, hr, ← range_comp]
    exact congrArg range (funext fun t => hψ1 0 t)
  refine ⟨⟨ψ 1, himg⟩, ?_, unknot.toSphere 0, ?_, ?_⟩
  · obtain ⟨D, f, ⟨U, hU, hUD, hfs⟩, hfi, hfd, hfD, hfC⟩ := exists_isSmoothDisc_sphereUnknot
    refine ⟨(ψ 1).symm '' D, (ψ 1).symm ∘ f, ⟨U, hU, hUD,
      (ψ 1).symm.contMDiff.comp_contMDiffOn hfs⟩,
      (ψ 1).symm.injective.comp_injOn hfi, fun z hz => ?_, by rw [image_comp, hfD], ?_⟩
    · rw [mfderiv_comp z ((ψ 1).symm.contMDiff.mdifferentiableAt (by simp))
        ((hfs.contMDiffAt (hU.mem_nhds (hUD hz))).mdifferentiableAt (by simp))]
      exact ((ψ 1).symm.mfderivToContinuousLinearEquiv (by simp) (f z)).injective.comp (hfd z hz)
    · rw [image_comp, hfC, ← himg, (ψ 1).symm_image_image]
  · exact ⟨K.isManifold, K.t2Space, ψ, hψ, hψ0, funext fun t => hψ1 0 t⟩
  · rw [← hr, OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]

end Knot

end
