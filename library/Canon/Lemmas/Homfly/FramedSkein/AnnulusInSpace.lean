/-
The thickened annulus in space.
-/
import Canon.Lemmas.Skein.CoreTwistChebyshev
import Canon.Lemmas.Skein.Kink.Chart

/-!
# The thickened annulus in space

An orientation-preserving embedding of the thickened annulus in `ℝ³`.

## Main results

* `Homfly.exists_annulusInSpace`: there is such an embedding.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Skein

/-- The linear change of coordinates from the lattice of the axis to the lattice of the
exponential polar covering. -/
def axisToPolar : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[96 * q 0 - q 1, 96 * q 0 + q 1, q 2]
  map_add' q q' := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r q := by ext i; fin_cases i <;> simp <;> ring

/-- The determinant of the change of coordinates is positive. -/
theorem det_axisToPolar : 0 < LinearMap.det axisToPolar := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, axisToPolar]

/-- The thickened annulus embeds in space preserving orientation. -/
theorem exists_annulusInSpace :
    ∃ T : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T ∧ Function.Injective T ∧
        (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3)
          T := by
  set L := LinearMap.toContinuousLinearMap axisToPolar with hL
  have hd : ∀ q, 0 < (fderiv ℝ (Kink.cover ∘ L) q).det := fun q => by
    rw [fderiv_comp q (Kink.contDiff_cover.differentiable (by simp) _) L.differentiableAt,
      L.fderiv]
    show 0 < LinearMap.det (((fderiv ℝ Kink.cover (L q)).toLinearMap).comp axisToPolar)
    rw [LinearMap.det_comp]
    exact mul_pos (Kink.det_fderiv_cover_pos _) det_axisToPolar
  have hpres : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (Kink.cover ∘ L) :=
    fun q => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hd q)
  have hπ : IsLatticeCover (𝓡 3) (Kink.cover ∘ L) KCF.axisLattice := by
    refine ⟨(Kink.contDiff_cover.comp L.contDiff).contMDiff,
      fun q => injective_mfderiv_of_preserves hpres q,
      fun q => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, Kink.cover_eq_iff, ← map_sub,
      KCF.mem_axisLattice_iff]
    generalize x - y = d
    constructor
    · intro h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
      simp [hL, axisToPolar, Kink.period] at e0 e1 e2
      exact ⟨k, by linarith, by linarith, by linarith⟩
    · rintro ⟨k, h0, h1, h2⟩
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
      ext i
      fin_cases i <;> simp [hL, axisToPolar, Kink.period, h0, h1, h2] <;> ring
  obtain ⟨T, hT, hTi, hTo, -⟩ := Lens.exists_tubeCover_eq hπ hpres
  exact ⟨T, hT, hTi, hTo⟩

end Homfly
