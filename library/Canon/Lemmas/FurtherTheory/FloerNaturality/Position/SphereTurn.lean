/-
Isotopies of the three-sphere made to fix a point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Isotopies of the three-sphere made to fix a point

The three-sphere is the group of unit quaternions, so the track of a point under an isotopy is
undone by right multiplications.  An isotopy of the sphere whose end fixes a point therefore has the
same end as one which fixes this point at all times.

## Main results

* `FurtherTheory.FloerNaturality.exists_isIsotopyOn_singleton`
-/

open Set Metric
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- The unit quaternion of a point of the sphere. -/
def sphereQuaternion (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm x

/-- It has norm one. -/
theorem norm_sphereQuaternion (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖sphereQuaternion x‖ = 1 := by
  rw [sphereQuaternion, LinearIsometryEquiv.norm_map]
  exact mem_sphere_zero_iff_norm.1 x.2

/-- It is a unit. -/
theorem sphereQuaternion_mul_star (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereQuaternion x * star (sphereQuaternion x) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_sphereQuaternion]
  simp

/-- It is a unit. -/
theorem star_mul_sphereQuaternion (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    star (sphereQuaternion x) * sphereQuaternion x = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_sphereQuaternion]
  simp

/-- The right multiplication of the unit quaternions that carries `q` to `p`. -/
def sphereTurn (p q x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨Quaternion.linearIsometryEquivTuple
    (sphereQuaternion x * (star (sphereQuaternion q) * sphereQuaternion p)), by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_mul, norm_mul, norm_star]
      simp only [norm_sphereQuaternion, mul_one]⟩

variable (p q x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The quaternion of a turned point. -/
theorem sphereQuaternion_sphereTurn : sphereQuaternion (sphereTurn p q x) =
    sphereQuaternion x * (star (sphereQuaternion q) * sphereQuaternion p) :=
  LinearIsometryEquiv.symm_apply_apply _ _

/-- Points with one quaternion are equal. -/
theorem sphereQuaternion_injective : Function.Injective sphereQuaternion := fun _ _ h =>
  Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)

/-- The turn carries `q` to `p`. -/
theorem sphereTurn_self : sphereTurn p q q = p := sphereQuaternion_injective <| by
  rw [sphereQuaternion_sphereTurn, ← mul_assoc, sphereQuaternion_mul_star, one_mul]

/-- The turn from a point to itself does not move. -/
theorem sphereTurn_refl : sphereTurn p p x = x := sphereQuaternion_injective <| by
  rw [sphereQuaternion_sphereTurn, star_mul_sphereQuaternion, mul_one]

/-- The turn back. -/
theorem sphereTurn_sphereTurn : sphereTurn q p (sphereTurn p q x) = x :=
  sphereQuaternion_injective <| by
    rw [sphereQuaternion_sphereTurn, sphereQuaternion_sphereTurn, mul_assoc, mul_assoc,
      ← mul_assoc (sphereQuaternion p), sphereQuaternion_mul_star, one_mul,
      star_mul_sphereQuaternion, mul_one]

/-- The quaternion is smooth in the point. -/
theorem contMDiff_sphereQuaternion : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ sphereQuaternion :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
    contMDiff_coe_sphere

/-- Turns are smooth in the points on which they depend. -/
theorem contMDiff_sphereTurn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {f g h : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContMDiff I (𝓡 3) ∞ f) (hg : ContMDiff I (𝓡 3) ∞ g) (hh : ContMDiff I (𝓡 3) ∞ h) :
    ContMDiff I (𝓡 3) ∞ fun y => sphereTurn (f y) (g y) (h y) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hstar : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) :=
    (LinearMap.toContinuousLinearMap
      { toFun := star, map_add' := star_add, map_smul' := fun r a => by simp }).contDiff
  have hc : ContDiff ℝ ∞ fun a : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] =>
      Quaternion.linearIsometryEquivTuple (a.2.2 * (star a.2.1 * a.1)) :=
    Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.comp
      (contDiff_snd.snd.mul ((hstar.comp contDiff_snd.fst).mul contDiff_fst))
  exact ContMDiff.codRestrict_sphere (hc.contMDiff.comp
    ((contMDiff_sphereQuaternion.comp hf).prodMk_space
      ((contMDiff_sphereQuaternion.comp hg).prodMk_space (contMDiff_sphereQuaternion.comp hh))))
    fun y => (sphereTurn (f y) (g y) (h y)).2

/-- **An isotopy whose end fixes a point** has the same end as one which fixes it at all times. -/
theorem exists_isIsotopyOn_singleton {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΨ : IsIsotopyOn univ ∅ Ψ) (hp : Ψ 1 p = p) :
    ∃ Φ, IsIsotopyOn univ {p} Φ ∧ Φ 1 = Ψ 1 := by
  refine ⟨fun t =>
    { toFun := fun x => sphereTurn p (Ψ t p) (Ψ t x)
      invFun := fun y => (Ψ t).symm (sphereTurn (Ψ t p) p y)
      left_inv := fun x =>
        (congrArg (Ψ t).symm (sphereTurn_sphereTurn p _ _)).trans ((Ψ t).symm_apply_apply x)
      right_inv := fun y =>
        (congrArg (sphereTurn p _) ((Ψ t).apply_symm_apply _)).trans (sphereTurn_sphereTurn _ p y)
      contMDiff_toFun := contMDiff_sphereTurn contMDiff_const contMDiff_const (Ψ t).contMDiff
      contMDiff_invFun := (Ψ t).symm.contMDiff.comp
        (contMDiff_sphereTurn contMDiff_const contMDiff_const contMDiff_id) },
    ⟨contMDiff_sphereTurn contMDiff_const
      (hΨ.contMDiff.comp (contMDiff_fst.prodMk contMDiff_const)) hΨ.contMDiff, fun x => ?_,
      fun t x hx => (hx (mem_univ x)).elim, fun t x hx => ?_⟩, ?_⟩
  · show sphereTurn p (Ψ 0 p) (Ψ 0 x) = x
    rw [hΨ.apply_zero, hΨ.apply_zero, sphereTurn_refl]
  · rw [mem_singleton_iff.1 hx]
    exact sphereTurn_self p (Ψ t p)
  · ext1 x
    show sphereTurn p (Ψ 1 p) (Ψ 1 x) = Ψ 1 x
    rw [hp, sphereTurn_refl]

end FurtherTheory.FloerNaturality
