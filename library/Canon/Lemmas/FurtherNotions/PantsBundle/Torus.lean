/-
Meyer's signature of two Dehn twists of the torus.
-/
import Canon.Lemmas.LinearAlgebra.MeyerSignatureValues
import Canon.Lemmas.Manifold.TorusIntersectionForm
import Canon.Lemmas.FurtherNotions.PantsBundle.Duality
import Canon.Lemmas.Surface.TorusTwistMember
import Canon.Surface.ToHomeoMod

/-!
# Two Dehn twists of the torus

## Main results

* `FurtherNotions.PantsBundle.isSymplecticBasis_circleBasis`: the two circles of the flat torus are a
  symplectic basis.
* `FurtherNotions.PantsBundle.homologySignature_twist`: Meyer's signature of two twists is `1`, and that
  of their inverses is `-1`.
-/

open AlgebraicTopology Matrix Manifold Manifold.FlatTorus Surface Surface.FlatTorusExample
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

/-- The two circles of the flat torus are a symplectic basis of its first homology. -/
theorem isSymplecticBasis_circleBasis : IsSymplecticBasis (FlatTorus.orientation 2) circleBasis :=
  ⟨homologyForm, FlatTorus.isHomologyIntersectionForm_homologyForm, homologyForm_circleBasis⟩

/-- The twist of the torus and its inverse have the matrices of the shears in the basis of the
circles. -/
theorem realHomologyMatrix_twist :
    realHomologyMatrix (FlatTorus.orientation 2) circleBasis
        (Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ (QuotientGroup.mk smoothShearMember)) =
      symplecticToGL (Fin 1) (symplecticShearElem (Fin 1) 1) := by
  refine Units.ext ?_
  change (LinearMap.toMatrix circleBasis circleBasis
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
        (matrixContinuousMap dehnTwistMatrix.1))).hom).map _ = _
  rw [toMatrix_circleBasis_matrixContinuousMap, symplecticToGL_symplecticShearElem]
  simp [sumMatrix, dehnTwistMatrix, symplecticShear, fromBlocks_map]

/-- **Meyer's signature of two Dehn twists of the torus** is `1`, and that of their inverses is
`-1`. -/
theorem homologySignature_twist :
    let φ := Surface.Mod.toHomeoMod (FlatTorus.orientation 2) ∅ (QuotientGroup.mk smoothShearMember)
    HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis (φ, φ) = 1 ∧
      HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis (φ⁻¹, φ⁻¹) = -1 := by
  intro φ
  have key {ψ} {t : ℝ} (ht : t ≠ 0)
      (h : realHomologyMatrix (FlatTorus.orientation 2) circleBasis ψ =
        symplecticToGL (Fin 1) (symplecticShearElem (Fin 1) t)) :
      HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis (ψ, ψ) =
        (SignType.sign t : ℤ) := by
    rw [HomeoMod.homologySignature, dif_pos ⟨h ▸ (symplecticShearElem (Fin 1) t).2,
      h ▸ (symplecticShearElem (Fin 1) t).2⟩]
    have h1 := congrArg Units.val h
    exact (congrArg₂ meyerSignature (Subtype.ext h1) (Subtype.ext h1)).trans
      ((meyerSignature_symplecticShear_self (Fin 1) ht).trans (by simp))
  refine ⟨(key one_ne_zero realHomologyMatrix_twist).trans (by simp),
    (key (t := -1) (by norm_num) ?_).trans (by simp)⟩
  rw [map_inv, realHomologyMatrix_twist, ← map_inv]
  refine congrArg _ (inv_eq_of_mul_eq_one_right (Subtype.ext ?_))
  simp [symplecticShearElem, symplecticShear, fromBlocks_multiply]

end FurtherNotions.PantsBundle
