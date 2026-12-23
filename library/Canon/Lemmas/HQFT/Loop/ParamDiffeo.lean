/-
A parametrised circle X-manifold is the standard circle.
-/
import Canon.Lemmas.HQFT.Loop.ParamPull
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# A parametrised circle X-manifold is the standard circle

An oriented based parametrisation `c` of a circle X-manifold `M` is `1`-periodic, so it induces a
map of the circle `ℝ/ℤ` onto `M`. That map is a diffeomorphism: it is smooth and bijective, and
its derivative is invertible because the velocity of `c` does not vanish. It preserves the
orientations and the base points, so `M` is X-homeomorphic to the standard circle `ℝ/ℤ` with the
characteristic map read along `c`.

## Main definitions

* `HQFT.Model.paramCirc`: the map of the circle `ℝ/ℤ` that a parametrisation induces.
* `HQFT.Model.paramDiffeo`: it as a diffeomorphism.

## Main statements

* `HQFT.Model.det_mfderiv_paramCirc`: the determinant of the derivative of the induced map is the
  velocity of the parametrisation.
* `HQFT.Model.isLocalDiffeomorph_paramCirc`: the induced map is a local diffeomorphism.
* `HQFT.Model.basepoints_eq_of_circleParam`: a parametrised circle has one base point.
* `HQFT.Model.exists_xHomeomorph_circleX`: a circle X-manifold with an oriented based
  parametrisation is X-homeomorphic to a standard circle by the map the parametrisation induces.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus Bordism.HQFTBridge

universe v

variable {X : Type v} [TopologicalSpace X] {x : X} {M : XManifold.{0} X x 1}

/-- The map of the circle `ℝ/ℤ` that a parametrisation of a circle X-manifold induces. -/
def paramCirc (c : M.CircleParam) : Circ → M.M := c.periodic.lift

/-- The induced map of the circle at the class of a real number is the parametrisation there. -/
theorem paramCirc_coe (c : M.CircleParam) (t : ℝ) : paramCirc c (t : Circ) = c.toFun t := rfl

/-- The induced map of the circle, read through the lift of the circle to `[a, a + 1)`. -/
theorem paramCirc_eq (c : M.CircleParam) (a : ℝ) (θ : Circ) :
    paramCirc c θ = c.toFun (L a θ) := by
  rw [← paramCirc_coe, coe_L]

/-- The map of the circle that a parametrisation induces is smooth: in the chart at a point it
is the parametrisation. -/
theorem contMDiff_paramCirc (c : M.CircleParam) : ContMDiff (𝓡 1) (𝓡 1) ∞ (paramCirc c) :=
  fun θ => by
    have h : paramCirc c = c.toFun ∘ (fun v : EuclideanSpace ℝ (Fin 1) => v 0) ∘
        extChartAt (𝓡 1) θ := funext fun θ' => paramCirc_eq c (base θ) θ'
    rw [h]
    exact (c.contMDiff _).comp θ
      (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff _).comp θ
        contMDiffAt_extChartAt)

/-- The map of the circle that a parametrisation induces is injective. -/
theorem injective_paramCirc (c : M.CircleParam) : Function.Injective (paramCirc c) :=
  fun θ θ' h => by
    rw [paramCirc_eq c 0, paramCirc_eq c 0] at h
    have h' := c.injOn (by simpa using L_mem 0 θ) (by simpa using L_mem 0 θ') h
    rw [← coe_L 0 θ, h', coe_L]

/-- The map of the circle that a parametrisation induces is surjective. -/
theorem surjective_paramCirc (c : M.CircleParam) : Function.Surjective (paramCirc c) :=
  fun m => by
    obtain ⟨t, rfl⟩ := c.surjective m
    exact ⟨(t : Circ), rfl⟩

/-- The determinant of the derivative of the induced map of the circle is the velocity of the
parametrisation. -/
theorem det_mfderiv_paramCirc (c : M.CircleParam) (t : ℝ) :
    LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) (paramCirc c) (t : Circ)).toLinearMap =
    (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c.toFun t) 1 0 := by
  have h : c.toFun = paramCirc c ∘ fun r : ℝ => (r : Circ) := rfl
  rw [h, mfderiv_comp t ((contMDiff_paramCirc c _).mdifferentiableAt (by simp))
    ((param_affine t).1.mdifferentiableAt (by simp)), (param_affine t).2]
  show _ = (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
    mfderiv (𝓡 1) (𝓡 1) (paramCirc c) (t : Circ))
      ((1 : ℝ) • (WithLp.toLp 2 fun _ => (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) 0
  rw [apply_zero_eq_det_mul]
  simp

/-- The induced map of the circle has positive derivative in the oriented charts. -/
theorem sign_mul_det_mfderiv_paramCirc_pos (c : M.CircleParam) (θ : Circ) :
    0 < ((M.orientation.sign (paramCirc c θ) : ℤ) : ℝ) *
      LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡 1) (𝓡 1) (paramCirc c) θ).toLinearMap := by
  have h := c.orientation (L 0 θ)
  rw [← det_mfderiv_paramCirc, ← paramCirc_coe, coe_L] at h
  exact h

/-- The map of the circle that a parametrisation induces is a local diffeomorphism. -/
theorem isLocalDiffeomorph_paramCirc (c : M.CircleParam) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (paramCirc c) := fun θ => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' θ)
    (Filter.Eventually.of_forall fun θ' => contMDiff_paramCirc c θ') ?_
  have h0 : LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) (paramCirc c) θ).toLinearMap ≠ 0 := fun h0 => by
    have h := sign_mul_det_mfderiv_paramCirc_pos c θ
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  exact (LinearMap.equivOfDetNeZero _ h0).bijective

/-- The map of the circle that a parametrisation induces, as a diffeomorphism. -/
def paramDiffeo (c : M.CircleParam) : Circ ≃ₘ⟮𝓡 1, 𝓡 1⟯ M.M :=
  (isLocalDiffeomorph_paramCirc c).diffeomorphOfBijective
    ⟨injective_paramCirc c, surjective_paramCirc c⟩

/-- The diffeomorphism of a parametrisation at the class of a real number is the
parametrisation there. -/
theorem paramDiffeo_coe (c : M.CircleParam) (t : ℝ) : paramDiffeo c (t : Circ) = c.toFun t := rfl

/-- A circle X-manifold with a parametrisation has one base point, the point where the
parametrisation starts. -/
theorem basepoints_eq_of_circleParam (c : M.CircleParam) : M.basepoints = {c.toFun 0} := by
  refine Subset.antisymm (fun p hp => ?_) (singleton_subset_iff.2 c.basepoint_mem)
  obtain ⟨q, -, hq⟩ := M.existsUnique_basepoint (c.toFun 0)
  have hconn : ∀ m : M.M, m ∈ connectedComponent (c.toFun 0) := fun m => by
    obtain ⟨t, rfl⟩ := c.surjective m
    exact (isPreconnected_range c.contMDiff.continuous).subset_connectedComponent
      (mem_range_self 0) (mem_range_self t)
  rw [mem_singleton_iff, hq p ⟨hp, hconn p⟩, hq _ ⟨c.basepoint_mem, hconn _⟩]

/-- A circle X-manifold with an oriented based parametrisation `c` is X-homeomorphic to the
standard circle `ℝ/ℤ` with the characteristic map read along `c`; the X-homeomorphism is the map
of the circle that `c` induces. -/
theorem exists_xHomeomorph_circleX (c : M.CircleParam) :
    ∃ (g : C(Circ, X)) (hg : g 0 = x) (e : (circleX g hg).XHomeomorph M),
      ∀ t : ℝ, e.toDiffeomorph (t : Circ) = c.toFun t := by
  refine ⟨M.charMap.comp ⟨paramCirc c, (contMDiff_paramCirc c).continuous⟩, ?_,
    ⟨paramDiffeo c, fun θ => ?_, ?_, fun _ => rfl⟩, paramDiffeo_coe c⟩
  · show M.charMap (paramCirc c ((0 : ℝ) : Circ)) = x
    exact M.charMap_basepoint _ c.basepoint_mem
  · show 0 < (((1 * M.orientation.sign (paramCirc c θ) : ℤˣ) : ℤ) : ℝ) * _
    rw [one_mul]
    exact sign_mul_det_mfderiv_paramCirc_pos c θ
  · show paramCirc c '' {0} = M.basepoints
    rw [image_singleton, basepoints_eq_of_circleParam c]
    rfl

end HQFT.Model

end
