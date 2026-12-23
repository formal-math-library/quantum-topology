/-
The cohomology class of the direction of a vector field without zeros.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.Manifold.CircleLattice.SphereMap
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Manifold.FundamentalCycle

/-!
# The class of the direction of a vector field

Let `u` be a vector field without zeros on a manifold with a frame of three fields.  Its direction
is a map `n` to the unit sphere of three-space.

## Main definitions

* `FurtherNotions.DirectionClass.IsSphereGenerator`: the generator of the second cohomology of the
  sphere.
* `FurtherNotions.DirectionClass.directionMap`: the map `n`.

## Main results

* `FurtherNotions.DirectionClass.halfChernForm_eq`: half the Chern form of the planes orthogonal to `u`
  is the pull-back by `n` of the area form of the sphere, divided by the area `4π`.
-/

open AlgebraicTopology Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

/-- The unit sphere of three-space. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The class `μ` is the generator of the second cohomology of the two-sphere with value one on the
fundamental class of the sphere, oriented as the boundary of the ball. -/
def IsSphereGenerator (μ : singularCohomologyB ℤ S2 ℤ 2) : Prop :=
  ∀ z : singularChain S2 2, IsFundamentalCycle (sphereOrientation 2) z →
    singularCohomologyB.kronecker ℤ S2 ℤ 2 μ (cycleClass ℤ (singularChainComplexB ℤ S2) 2
      ((singularChainLinearEquivFinsupp ℤ S2 2).symm z)) = 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {u : (x : M) → TangentSpace I x}

/-- The direction of a vector field without zeros in a frame, as a map to the unit sphere: the field
divided by its length, for the metric which makes the frame orthonormal. -/
def directionMap (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0) :
    C(M, S2) where
  toFun x := ⟨WithLp.toLp 2 (SeibergWitten.direction he u x), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa using SeibergWitten.sum_direction_sq he u (hu0 x)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    have hc := (continuous_frame_coeff_totalSpace he).comp hu
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact (SeibergWitten.contDiffAt_inv_sqrt_smul (y := fun j => he.coeff j x (u x))
      (SeibergWitten.sum_sq_coeff_ne_zero he (hu0 x))).continuousAt.comp hc.continuousAt

/-- The coordinates of the direction. -/
theorem ofLp_directionMap (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hu0 : ∀ x, u x ≠ 0) (x : M) :
    (directionMap he hu hu0 x : EuclideanSpace ℝ (Fin 3)).ofLp = SeibergWitten.direction he u x :=
  rfl

/-- The direction of a smooth field is smooth. -/
theorem contMDiff_directionMap
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hu0 : ∀ x, u x ≠ 0) : ContMDiff I (𝓡 2) ∞ (directionMap he hu.continuous hu0) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x => WithLp.toLp 2 (SeibergWitten.direction he u x) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
      (SeibergWitten.contMDiff_direction he u hu hu0)
  exact h.codRestrict_sphere fun x => (directionMap he hu.continuous hu0 x).2

/-- **The half Chern form is a pull-back from the sphere.** -/
theorem halfChernForm_eq
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hu0 : ∀ x, u x ≠ 0) :
    SeibergWitten.IsHalfChernClass.halfChernForm he u =
      (4 * Real.pi)⁻¹ • pullback I (𝓡 2) (directionMap he hu.continuous hu0)
        CircleLattice.areaForm := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have h1 : pullback I (𝓡 2) (directionMap he hu.continuous hu0) CircleLattice.areaForm =
      pullback I 𝓘(ℝ, Fin 3 → ℝ) (SeibergWitten.direction he u) SeibergWitten.solidAngle :=
    (pullback_comp (CircleLattice.contMDiff_ofLp_coe.mdifferentiable (by simp))
      ((contMDiff_directionMap he hu hu0).mdifferentiable (by simp)) _).symm
  rw [h1]
  have h2 : SeibergWitten.IsHalfChernClass.halfChernForm he u =
    (2 : ℝ)⁻¹ • SeibergWitten.detChernForm he u := rfl
  rw [h2, SeibergWitten.detChernForm_eq_pullback he u (hn.mdifferentiable (by simp)), smul_smul]
  congr 1
  rw [← mul_inv]
  ring_nf

end FurtherNotions.DirectionClass
