/-
The Wess–Zumino three-form of the unit quaternions.
-/
import Canon.Lemmas.Gauge.QuaternionStereographic
import Canon.Lemmas.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Geometry.Manifold.SphericalBoundary
import Canon.Lemmas.Manifold.Parallelizable
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.Manifold3.SphereQuotient
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# The Wess–Zumino three-form of `SU(2)`

The unit quaternions are the group `SU(2)`. For the trace in the representation by complex
`2 × 2` matrices the three-form `(1/24π²) Tr (g⁻¹dg)³` is `-(1/2π²)` times the volume form of
the sphere, so it is smooth with integral periods and it is the curvature of a differential
character. The Lie algebra is the algebra of imaginary quaternions, which is simple.

## Main definitions

* `Quaternion.unitaryHom`: the representation.
* `Quaternion.unitTrace`: the trace form of the representation.

## Main results

* `Quaternion.wessZuminoThreeForm_unitTrace`: the three-form is a multiple of the volume form.
* `Quaternion.hasIntegralPeriods_unitTrace`: its periods are integers.
* `Quaternion.exists_hasCharacteristicPair_unitTrace`: it is the curvature of a character.
* `Quaternion.isSimple_groupLieAlgebra`: the Lie algebra is simple.
-/

open Metric RadialCone Module
open scoped Quaternion Manifold ContDiff Real Matrix.Norms.L2Operator

noncomputable section

namespace Quaternion

attribute [local instance] fact_finrank_eq_three_add_one

/-- The unit quaternions are a smooth Lie group. -/
theorem lieGroup_infty_unitSphere : LieGroup (𝓡 3) ∞ (sphere (0 : ℍ[ℝ]) 1) :=
  Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)

/-- The unit quaternions are a Lie group of the smoothness of the Lie bracket. -/
theorem lieGroup_three_unitSphere :
    LieGroup (𝓡 3) (minSmoothness ℝ 3) (sphere (0 : ℍ[ℝ]) 1) :=
  Manifold.lieGroup_unitSphere_quaternion.of_le (by simp)

attribute [local instance] lieGroup_infty_unitSphere lieGroup_three_unitSphere

/-- The inclusion of the unit quaternions as a multiplicative map. -/
def unitSphereHom : sphere (0 : ℍ[ℝ]) 1 →* ℍ[ℝ] where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The representation of the unit quaternions by unitary matrices. -/
def unitaryHom : sphere (0 : ℍ[ℝ]) 1 →* Matrix.unitaryGroup (Fin 2) ℂ :=
  (toMatrix.toRingHom.toMonoidHom.comp unitSphereHom).codRestrict _ fun x =>
    (Matrix.mem_specialUnitaryGroup_iff.1
      (toMatrix_mem_specialUnitaryGroup (mem_sphere_zero_iff_norm.1 x.2))).1

/-- The inclusion of the unit quaternions is smooth. -/
theorem contMDiff_unitSphereHom : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ unitSphereHom :=
  contMDiff_coe_sphere

/-- The representation is smooth. -/
theorem contMDiff_unitaryHom : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
    fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ) :=
  toMatrixCLM.contMDiff.comp contMDiff_unitSphereHom

/-- The trace form of the representation. -/
def unitTrace : LieGroup.InvariantQuadraticForm (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) :=
  LieGroup.unitaryTraceForm (𝓡 3) unitaryHom contMDiff_unitaryHom

/-- The coordinates of a quaternion. -/
def coordinates : ℍ[ℝ] →L[ℝ] (Fin 4 → ℝ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).toContinuousLinearMap).comp
    (linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The unit quaternions in coordinates. -/
def sphereCoordinates (x : sphere (0 : ℍ[ℝ]) 1) : Fin 4 → ℝ := coordinates (x : ℍ[ℝ])

/-- The coordinates are smooth. -/
theorem contMDiff_sphereCoordinates :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) ∞ sphereCoordinates :=
  coordinates.contMDiff.comp contMDiff_unitSphereHom

/-- The squares of the coordinates sum to one. -/
theorem sum_sq_sphereCoordinates (x : sphere (0 : ℍ[ℝ]) 1) :
    ∑ i, sphereCoordinates x i ^ 2 = 1 := by
  have h : Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  rw [Quaternion.normSq_def'] at h
  simp [Fin.sum_univ_four, sphereCoordinates, coordinates, linearIsometryEquivTuple_apply, h]

/-- The determinant in the orthonormal basis of Euclidean space and in coordinates. -/
theorem detForm_coordinates (q : Fin 4 → ℍ[ℝ]) :
    detForm (fun j => coordinates (q j)) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det fun j => linearIsometryEquivTuple (q j) := by
  rw [detForm_apply, Module.Basis.det_apply, Module.Basis.det_apply]
  congr 1

/-- **The three-form of the unit quaternions**: it is `-(1/2π²)` times the volume form of the
sphere. -/
theorem wessZuminoThreeForm_unitTrace :
    unitTrace.wessZuminoThreeForm = (-(2 * π ^ 2)⁻¹) •
      Manifold.pullback (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) sphereCoordinates
        (Manifold.coordForm sphereForm) := by
  funext x
  ext v
  have hv : v = ![v 0, v 1, v 2] := by funext j; fin_cases j <;> rfl
  let d : TangentSpace (𝓡 3) x → ℍ[ℝ] := fun w => mvfderiv (𝓡 3) unitSphereHom x w
  have hA : ∀ w : TangentSpace (𝓡 3) x,
      (unitaryHom x⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
        mvfderiv (𝓡 3) (fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ)) x w =
      toMatrix (star (x : ℍ[ℝ]) * d w) := fun w => by
    rw [map_mul]
    refine congrArg₂ (· * ·) (congrArg toMatrix (Manifold.coe_inv_unitSphere_quaternion x)) ?_
    exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => T w)
      (Manifold.mvfderiv_clm_comp toMatrixCLM
        ((contMDiff_unitSphereHom x).mdifferentiableAt (by simp)))
  have hB : ∀ w : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) sphereCoordinates x w = coordinates (d w) := fun w =>
    congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ) => T w)
      (Manifold.mvfderiv_clm_comp coordinates
        ((contMDiff_unitSphereHom x).mdifferentiableAt (by simp)))
  have hn : Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  have key := re_star_mul_mul_commutator (x : ℍ[ℝ]) fun j => d (v j)
  rw [hn] at key
  beta_reduce at key
  have hdet : (Manifold.pullback (𝓡 3) 𝓘(ℝ, Fin 4 → ℝ) sphereCoordinates
      (Manifold.coordForm sphereForm) x) v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (linearIsometryEquivTuple (x : ℍ[ℝ]))
          fun j => linearIsometryEquivTuple (d (v j))) := by
    show detForm (Matrix.vecCons (coordinates (x : ℍ[ℝ]))
      fun j => mvfderiv (𝓡 3) sphereCoordinates x (v j)) = _
    simp only [hB]
    have h := detForm_coordinates (Fin.cons (x : ℍ[ℝ]) fun j => d (v j))
    refine Eq.trans (congrArg detForm (funext fun j => ?_)) (h.trans (congrArg _ (funext fun j =>
      ?_)))
    · cases j using Fin.cases <;> rfl
    · cases j using Fin.cases <;> rfl
  show _ = -(2 * π ^ 2)⁻¹ * _
  refine Eq.trans ?_ (congrArg (-(2 * π ^ 2)⁻¹ * ·) hdet.symm)
  conv_lhs => rw [hv]
  refine (LieGroup.wessZuminoThreeForm_pullbackTraceForm_apply
    ((Matrix.unitaryGroup (Fin 2) ℂ).subtype.comp unitaryHom) contMDiff_unitaryHom
    (Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ))
    (fun a b => by simp [Matrix.trace_mul_comm a b]) x (v 0) (v 1) (v 2)).trans ?_
  show (8 * π ^ 2)⁻¹ * (Matrix.trace
    (((unitaryHom x⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * mvfderiv (𝓡 3)
        (fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ)) x (v 0)) *
      ((((unitaryHom x⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * mvfderiv (𝓡 3)
        (fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ)) x (v 1)) *
          ((unitaryHom x⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * mvfderiv (𝓡 3)
        (fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ)) x (v 2))) -
        (((unitaryHom x⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * mvfderiv (𝓡 3)
        (fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ)) x (v 2)) *
          ((unitaryHom x⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * mvfderiv (𝓡 3)
        (fun g => (unitaryHom g : Matrix (Fin 2) (Fin 2) ℂ)) x (v 1)))))).re = _
  rw [hA, hA, hA, ← map_mul, ← map_mul, ← map_sub, ← map_mul, trace_toMatrix, Complex.ofReal_re,
    key]
  field_simp
  ring

/-- The three-form is smooth. -/
theorem isSmoothForm_unitTrace : Manifold.IsSmoothForm (𝓡 3) unitTrace.wessZuminoThreeForm := by
  rw [wessZuminoThreeForm_unitTrace]
  exact (((Manifold.isSmoothForm_self_iff _).2 detForm.curryLeft.contDiff).pullback
    contMDiff_sphereCoordinates).const_smul _

/-- The three-form has integral periods. -/
theorem hasIntegralPeriods_unitTrace :
    Manifold.HasIntegralPeriods (𝓡 3) unitTrace.wessZuminoThreeForm := fun z hz => by
  obtain ⟨m, hm⟩ := Manifold.exists_chainIntegral_sphereForm_eq contMDiff_sphereCoordinates
    sum_sq_sphereCoordinates z hz
  refine ⟨-m, ?_⟩
  rw [wessZuminoThreeForm_unitTrace, Manifold.chainIntegral_const_smul, hm]
  field_simp
  push_cast
  ring

/-- The three-form integrates to zero over boundaries. -/
theorem chainIntegral_unitTrace_chainBoundary
    (B : Manifold.SmoothSimplex (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 4 →₀ ℤ) :
    Manifold.chainIntegral (𝓡 3) unitTrace.wessZuminoThreeForm
      (Manifold.chainBoundary 3 B) = 0 := by
  rw [wessZuminoThreeForm_unitTrace, Manifold.chainIntegral_const_smul,
    Manifold.chainIntegral_sphereForm_chainBoundary contMDiff_sphereCoordinates
      sum_sq_sphereCoordinates, mul_zero]

/-- The three-form is the curvature of a differential character, whose characteristic class has
it as real image. -/
theorem exists_hasCharacteristicPair_unitTrace :
    ∃ (α : Manifold.differentialCharacters (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2),
      Manifold.HasCharacteristicPair α unitTrace.wessZuminoThreeForm φ ∧
        Manifold.HasRealImage φ unitTrace.wessZuminoThreeForm :=
  Manifold.exists_hasCharacteristicPair isSmoothForm_unitTrace hasIntegralPeriods_unitTrace
    chainIntegral_unitTrace_chainBoundary

/-- A combination of an imaginary quaternion `q` and a double commutator with it is any multiple
of an imaginary quaternion `p`. -/
theorem double_commutator_eq {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) :
    (4 * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)) • p =
      (4 * (q.imI * p.imI + q.imJ * p.imJ + q.imK * p.imK)) • q +
        (q * (p * q - q * p) - (p * q - q * p) * q) := by
  ext <;> simp [hp, hq] <;> ring

/-- The Lie algebra of the unit quaternions is simple. -/
theorem isSimple_groupLieAlgebra :
    LieAlgebra.IsSimple ℝ (GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) := by
  let d := LieGroup.algebraDeriv (𝓡 3) (unitSphereHom : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ])
  have hlie : ∀ a b : GroupLieAlgebra (𝓡 3) (sphere (0 : ℍ[ℝ]) 1),
      d ⁅a, b⁆ = d a * d b - d b * d a :=
    LieGroup.algebraDeriv_lie unitSphereHom contMDiff_unitSphereHom
  have hinj : Function.Injective d := injective_mvfderiv_subtypeVal_sphere 1
  have hre : ∀ a, (d a).re = 0 := fun a => by
    have h : d a ∈ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1).range :=
      LinearMap.mem_range_self _ a
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Quaternion.inner_def] at h
    simpa using h
  have hsurj : ∀ p : ℍ[ℝ], p.re = 0 → ∃ a, d a = p := fun p hp => by
    have h : p ∈ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) 1).range := by
      rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
        Quaternion.inner_def]
      simpa using hp
    exact h
  refine ⟨fun J => or_iff_not_imp_left.2 fun hJ => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, ha0⟩ : ∃ a ∈ J, a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hJ ((LieSubmodule.eq_bot_iff J).2 hcon)
    have hq : d a ≠ 0 := fun h => ha0 (hinj (h.trans (map_zero d).symm))
    have hns : (d a).imI ^ 2 + (d a).imJ ^ 2 + (d a).imK ^ 2 ≠ 0 := fun h => by
      refine hq (Quaternion.ext _ _ (hre a) ?_ ?_ ?_) <;>
        simp only [Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero] <;>
        nlinarith [sq_nonneg (d a).imI, sq_nonneg (d a).imJ, sq_nonneg (d a).imK]
    refine eq_top_iff.2 fun b _ => ?_
    have hb := double_commutator_eq (hre b) (hre a)
    rw [← hlie b a, ← hlie a ⁅b, a⁆, ← map_smul, ← map_smul, ← map_add] at hb
    have h1 := hinj hb
    have hmem : (4 * ((d a).imI ^ 2 + (d a).imJ ^ 2 + (d a).imK ^ 2)) • b ∈ J := by
      rw [h1]
      exact J.add_mem (J.smul_mem _ ha) (lie_mem_right ℝ _ J a _ (lie_mem_right ℝ _ J b a ha))
    have h4 := J.smul_mem (4 * ((d a).imI ^ 2 + (d a).imJ ^ 2 + (d a).imK ^ 2))⁻¹ hmem
    rwa [inv_smul_smul₀ (mul_ne_zero four_ne_zero hns)] at h4
  · obtain ⟨a, ha⟩ := hsurj ⟨0, 1, 0, 0⟩ rfl
    obtain ⟨b, hb⟩ := hsurj ⟨0, 0, 1, 0⟩ rfl
    have hk : ∀ p q : ℍ[ℝ], (p * q - q * p).imK = 2 * (p.imI * q.imJ - p.imJ * q.imI) :=
      fun p q => by simp; ring
    have h0 := hk (d a) (d b)
    rw [← hlie, h.trivial a b, map_zero, ha, hb] at h0
    norm_num at h0

end Quaternion
