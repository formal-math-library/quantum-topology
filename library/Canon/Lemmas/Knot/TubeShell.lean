/-
Orientation of a tube, read in the radius, the meridian angle and the parameter of the parallel.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# The boundary orientation of a tube

Around the core of a solid torus `T i : ℝ × ℂ → M` of a tube there are the coordinates
`(ρ, θ, t) ↦ T i (t, exp (ρ + θ i))`: the logarithm `ρ` of the radius, which grows outwards, the
angle `θ` along the meridians and the parameter `t` along the parallels.  The tube carries the
standard orientation of `ℝ × ℂ` to the orientation of the manifold exactly when these
coordinates, in this order, are positively oriented.  So for such a tube the meridian followed by
the parallel is the orientation of each torus around the core as the boundary of the solid torus
inside it, with the outward normal first.

## Main results

* `Manifold3.shellCoord`, `Manifold3.preservesAt_shellCoord`: the linear change of coordinates
  `(ρ, θ, t) ↦ (t, ρ + θ i)` carries the standard orientation of `ℝ³` to that of `ℝ × ℂ`.
* `Knot.Tube.preserves_iff_preserves_shell`: the criterion.
-/

open Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

/-- Coordinates on a shell around the core of a solid torus: `(ρ, θ, t) ↦ (t, ρ + θ i)`, where
`ρ` is the logarithm of the radius, `θ` the angle around the core and `t` the parameter along
the core. -/
def shellCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (2 : Fin 3)).prod
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3)) +
      (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (1 : Fin 3)))

/-- The values of the shell coordinates. -/
theorem shellCoord_apply (x : EuclideanSpace ℝ (Fin 3)) :
    shellCoord x = (x 2, (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := by
  refine Prod.ext ?_ ?_
  · simp [shellCoord]
  · simp [shellCoord]
    ring

/-- The images of the standard basis of `ℝ³` under the shell coordinates form a positive basis
of `ℝ × ℂ`. -/
theorem det_shellCoord_pos :
    0 < realComplexBasis.det fun i : Fin 3 =>
      shellCoord ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
    realComplexBasis_repr_two, shellCoord_apply]

/-- The shell coordinates carry the standard orientation of `ℝ³` to the standard orientation of
`ℝ × ℂ`. -/
theorem preservesAt_shellCoord (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) shellCoord x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) finrank_real_prod_complex
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
      Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (realComplexBasis : Basis (Fin 3) ℝ (ℝ × ℂ)) ?_ ?_ ?_
  · exact (Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  · exact stdOrientationRealComplex_eq
  · rw [mfderiv_eq_fderiv, shellCoord.hasFDerivAt.fderiv]
    exact det_shellCoord_pos

end Manifold3

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} [IsManifold (𝓡 3) ∞ M]

/-- A parametrization of a tube carries the standard orientation of `ℝ × ℂ` to the orientation
of the manifold exactly when the logarithm of the radius, the angle around the core and the
parameter along the core, in this order, are positively oriented coordinates around the core:
the outward normal of the solid torus, followed by the direction of the meridian and by the
direction of the parallel, is a positive frame. -/
theorem preserves_iff_preserves_shell (T : Tube L) (i : Fin n)
    (o : Manifold.Orientation (𝓡 3) M) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves o
        (T i) ↔
      (Manifold.Orientation.euclidean 3).Preserves o fun x : EuclideanSpace ℝ (Fin 3) =>
        T i (x 2, Complex.exp ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) := by
  have key : (fun x : EuclideanSpace ℝ (Fin 3) =>
      T i (x 2, Complex.exp ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I))) =
      T i ∘ (Manifold3.expCoord ∘ Manifold3.shellCoord) := by
    funext x
    change _ = T i (Manifold3.expCoord (Manifold3.shellCoord x))
    rw [Manifold3.shellCoord_apply]
    rfl
  have hdE : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Manifold3.expCoord z := fun z =>
    (Manifold3.hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
  have hdS : ∀ z, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Manifold3.shellCoord z := fun z =>
    Manifold3.shellCoord.differentiableAt.mdifferentiableAt
  have hdT : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) z := fun z =>
    ((T.contMDiff_self i) z).mdifferentiableAt (by simp)
  have hj : ∀ x, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (Manifold3.expCoord ∘ Manifold3.shellCoord) x := fun x =>
    Manifold.Orientation.PreservesAt.comp (Manifold3.preservesAt_expCoord _)
      (Manifold3.preservesAt_shellCoord x) (hdE _) (hdS x)
  rw [key]
  constructor
  · intro hT x
    exact Manifold.Orientation.PreservesAt.comp (hT _) (hj x) (hdT _) ((hdE _).comp x (hdS x))
  · intro h
    exact T.preserves_of_preservesAt i
      (Manifold.Orientation.PreservesAt.of_comp_right (hj 0) (h 0) (hdT _)
        ((hdE _).comp 0 (hdS 0)))

end Knot.Tube
