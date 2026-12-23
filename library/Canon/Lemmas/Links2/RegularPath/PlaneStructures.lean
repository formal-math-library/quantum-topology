/-
Two constant paths of almost complex structures on the plane.
-/
import Canon.Lemmas.FloerTheory.StripExamples.SymBigonTransverse
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.NearlySymmetricPlane
import Canon.Published2.NearlySymmetricPaths

/-!
# The complex structure of the plane and its opposite

On the first symmetric product of the plane the complex structure is nearly symmetric, for any two
curves, without marked points and for the empty open set.

A disk that is holomorphic for the complex structure, run through backwards, is holomorphic for the
opposite structure, with the two curves exchanged.  So between the unit circle and the real axis the
moduli spaces of the opposite structure are smoothly cut out, like those of the complex structure
between the real axis and the circle.

## Main results

* `Published2.RegularPath.complexStructurePath_mem_pathSpace`: the complex structure is nearly
  symmetric.
* `Published2.RegularPath.isTransverseStripFamily_oppositePath`: the moduli spaces of its opposite.
-/

open HeegaardFloer FloerAnalysis FloerTheory.StripExamples Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.RegularPath

/-- The constant path at the complex structure is a path of nearly symmetric structures. -/
theorem complexStructurePath_mem_pathSpace (a b : Fin 1 → Set ℂ) :
    complexStructurePath (SymmetricProductSpace ℂ 1) ∈
      NearlySymmetricPaths.pathSpace a b ∅ ∅ NearlySymmetricPlane.planeMetric := by
  have hV : SymmetricProductSpace.mk '' {p : Fin 1 → ℂ | ¬ Function.Injective p} ⊆ ∅ := by
    rintro _ ⟨p, hp, -⟩
    exact hp (Function.injective_of_subsingleton p)
  have hJ := ComplexStructurePath.isNearlySymmetricPathFor_smul_I hV
    NearlySymmetricPlane.planeMetric
  refine ⟨hJ, fun _ _ => ⟨⟨finite_empty, empty_disjoint _, isOpen_empty, hV, ?_, empty_disjoint _,
    NearlySymmetricPlane.planeMetric_mul_I⟩, hJ⟩⟩
  rintro _ ⟨p, ⟨k, hk⟩, -⟩
  exact hk

/-- The constant path at the opposite of the complex structure. -/
abbrev oppositePath : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) :=
  fun _ _ => -(Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- The opposite of the complex structure is an almost complex structure. -/
theorem isAlmostComplexPath_oppositePath : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) oppositePath :=
  Conjugation.isAlmostComplexPath_neg ComplexStructurePath.isAlmostComplexPath_smul_I

/-- **Between the circle and the real axis the moduli spaces of the opposite structure are smoothly
cut out.** -/
theorem isTransverseStripFamily_oppositePath :
    IsTransverseStripFamily (d := 1) (fun s _ => oppositePath s) (torus arc) (torus axis) := by
  refine Conjugation.isTransverseStripFamily_of_intertwines (Φ := Diffeomorph.refl _ _ _)
    (fun _ _ _ p v => ?_) isAlmostComplexFamily_symFamily
    (GenericPaths.isAlmostComplexFamily_const_iff.2 isAlmostComplexPath_oppositePath) (image_id _)
    (image_id _) isTransverseStripFamily_symBigon
  have hid : ∀ w : Fin 1 → ℂ, mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      (Diffeomorph.refl 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) ∞) p w = w := fun w =>
    DFunLike.congr_fun mfderiv_id w
  exact (hid _).trans ((neg_neg _).symm.trans
    (congrArg (fun w : Fin 1 → ℂ => -(-(Complex.I • w))) (hid v).symm))

end Published2.RegularPath

end
