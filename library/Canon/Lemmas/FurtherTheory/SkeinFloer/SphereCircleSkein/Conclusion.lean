/-
The dimension of the skein module of the product of the two-sphere and the circle.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleSkein.Charts
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleSkein.Dimension

/-!
# The skein module of the product of the two-sphere and the circle: dimension

## Main results

* `FurtherTheory.SkeinFloer.rank_skeinModule_sphereCircle`: over `ℚ(A)` it is one.
* `FurtherTheory.SkeinFloer.aleph0_le_rank_skeinModule_sphereCircle_one`: at `A = 1` it is infinite.
-/

open Metric Skein Skein.Lens
open scoped ContDiff Manifold Polynomial

namespace FurtherTheory.SkeinFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
  (e : M ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))

include e

/-- The skein module of an oriented manifold diffeomorphic to the product of the two-sphere and the
circle is that of two solid tori with the same meridian. -/
theorem nonempty_lensSkein_linearEquiv_of_diffeomorph (R : Type*) [CommRing R] (A : Rˣ) :
    Nonempty (LensSkein R A (-1) 0 0 1 ≃ₗ[R] SkeinModule o R A) := by
  obtain ⟨o', ho', -⟩ := o.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞)
    (by exact_mod_cast le_top) e.isLocalDiffeomorph e.surjective fun x y h =>
      ⟨id, e.injective h, .of_forall fun _ => rfl, mdifferentiableAt_id,
        Manifold.Orientation.Preserves.id o x⟩
  obtain ⟨f⟩ := nonempty_lensSkein_linearEquiv_sphereCircle R A o'
  exact ⟨f.trans (SkeinModule.mapEquiv e ho').symm⟩

/-- **The skein module of the product of the two-sphere and the circle over `ℚ(A)` is a line.** -/
theorem rank_skeinModule_sphereCircle :
    Module.rank (RatFunc ℚ) (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) =
      1 := by
  obtain ⟨f⟩ := nonempty_lensSkein_linearEquiv_of_diffeomorph o e (RatFunc ℚ)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  rw [← f.rank_eq]
  refine rank_lensSkein_sameMeridian _ two_ne_zero fun c h => ?_
  have h1 : (Polynomial.X : ℚ[X]) ^ (4 * c + 4) + 1 =
      Polynomial.X ^ (2 * c + 4) + Polynomial.X ^ (2 * c) := by
    refine RatFunc.algebraMap_injective ℚ ?_
    simp only [map_add, map_pow, map_one, RatFunc.algebraMap_X]
    have h0 : ∀ n : ℕ, (RatFunc.X : RatFunc ℚ) ^ n * RatFunc.X⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ RatFunc.X_ne_zero, one_pow]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h
    linear_combination RatFunc.X ^ (2 * c + 2) * h - h0 (2 * c + 2) + RatFunc.X ^ (2 * c) * h0 2
  by_contra hc
  have h2 := congrArg (Polynomial.coeff · (4 * c + 4)) h1
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hc, show 4 * c + 4 ≠ 2 * c by omega] at h2

/-- At `A = 1` the skein module has infinite dimension. -/
theorem aleph0_le_rank_skeinModule_sphereCircle_one (F : Type) [Field F] :
    Cardinal.aleph0 ≤ Module.rank F (SkeinModule o F 1) := by
  obtain ⟨f⟩ := nonempty_lensSkein_linearEquiv_of_diffeomorph o e F 1
  rw [← f.rank_eq]
  exact aleph0_le_rank_lensSkein_sameMeridian_one F

end FurtherTheory.SkeinFloer
