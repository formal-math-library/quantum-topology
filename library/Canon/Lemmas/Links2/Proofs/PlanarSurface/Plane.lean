/-
Maps into domains of the plane and the orientation of the plane.
-/
import Canon.Lemmas.Manifold.DiffeomorphOfInterior
import Canon.Lemmas.Surface.CircleDomain
import Canon.Manifold.Orientation.Euclidean

/-!
# Orientations of domains of the plane

A domain of the complex plane `ℂ` bounded by circles is oriented by the basis `1, i`, and `ℝ²` by
its standard basis.  The identification of the two planes respects these orientations, so a map
into such a domain preserves orientation as soon as it does as a map into `ℝ²`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff
open Surface Surface.CircleDomain

namespace Published2.Links.PlanarSurface

/-- The identification of `ℂ` with `ℝ²` by real and imaginary part preserves orientation. -/
theorem preserves_planeEquiv :
    planeOrientation.Preserves (Manifold.Orientation.euclidean 2) planeEquiv := by
  intro z
  refine ⟨planeEquiv.toLinearEquiv, fun v => ?_, ?_⟩
  · exact (DFunLike.congr_fun
      (planeEquiv.toContinuousLinearMap.hasMFDerivAt (x := z)).mfderiv v).symm
  · have hmap : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
        Complex.basisOneI.map planeEquiv.toLinearEquiv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply]
    simp only [planeOrientation, Manifold.Orientation.euclidean, Manifold.Orientation.ofModel,
      Complex.orientation, Orientation.reindex_apply, Basis.orientation, hmap]
    rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A smooth map into a domain of the plane bounded by circles preserves orientation when it does
so as a map into `ℝ²`. -/
theorem preserves_of_plane {n : ℕ} {P : CircleDomain n} {o : Manifold.Orientation I M}
    {f : M → P.carrier} (hf : ContMDiff I (𝓡∂ 2) 1 f)
    (h : o.Preserves (Manifold.Orientation.euclidean 2) fun x => planeEquiv (f x : ℂ)) :
    o.Preserves P.orientation f := by
  have hd : MDifferentiable 𝓘(ℝ, ℂ) (𝓡 2) planeEquiv :=
    planeEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero
  have hv : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : P.carrier → ℂ) :=
    P.contMDiff_val.mdifferentiable (by simp)
  have hfd : MDifferentiable I (𝓡∂ 2) f := hf.mdifferentiable one_ne_zero
  refine Manifold.Orientation.preserves_of_comp_eq (ψ := id)
    (K := fun x => planeEquiv (f x : ℂ)) (K' := planeEquiv ∘ (Subtype.val : P.carrier → ℂ)) h
    (fun x => ?_) (Manifold.Orientation.Preserves.id _) ((hd.comp hv).comp hfd) (hd.comp hv)
    mdifferentiable_id hfd fun _ => rfl
  exact (preserves_planeEquiv _).comp (Manifold.Orientation.preserves_comap planeOrientation
    Subtype.val (P.contMDiff_val.of_le (by simp)) P.bijective_mfderiv_val x) (hd _) (hv _)

end Published2.Links.PlanarSurface
