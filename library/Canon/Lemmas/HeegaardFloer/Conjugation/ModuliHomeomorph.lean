/-
Conjugation of disks as a homeomorphism of moduli spaces.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Moduli
import Canon.Lemmas.HeegaardFloer.UnparametrizedHomeomorph

/-!
# Conjugate moduli spaces are homeomorphic

Composition with a homeomorphism and with the reflection of the disk is continuous for the
compact-open topology, so conjugation of disks is a homeomorphism.  It respects holomorphic disks
and translates, so it descends to the spaces of unparametrised disks of a class and of its
conjugate.

## Main results

* `HeegaardFloer.Conjugation.nonempty_unparametrizedHomeomorph`: the spaces `M(φ) / ℝ`.
-/

open Metric Set Topology FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X] [IsManifold I ∞ X']
  {Φ : X ≃ₘ^∞⟮I, I⟯ X'} {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {J' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X}
  {Tα' Tβ' : Set X'}

/-- **The spaces of unparametrised disks** of a class and of its conjugate are homeomorphic. -/
theorem nonempty_unparametrizedHomeomorph (h : IntertwinesConjugate Φ J J')
    (hJ : IsAlmostComplexPath I J) (hJ' : IsAlmostComplexPath I J')
    (ha : Φ.toHomeomorph '' Tβ = Tα') (hb : Φ.toHomeomorph '' Tα = Tβ') {x y : X}
    (φ : WhitneyClass Tα Tβ x y) :
    Nonempty (UnparametrizedModuliSpace I J Tα Tβ x y φ ≃ₜ
      UnparametrizedModuliSpace I J' Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
        (classEquiv Φ.toHomeomorph ha hb x y φ)) :=
  HeegaardFloer.nonempty_unparametrizedHomeomorph
    { toEquiv := diskEquiv Φ.toHomeomorph
      continuous_toFun := (ContinuousMap.continuous_postcomp _).comp
        (ContinuousMap.continuous_precomp reflect)
      continuous_invFun := (ContinuousMap.continuous_postcomp _).comp
        (ContinuousMap.continuous_precomp reflect) }
    (diskEquiv_mem_moduliSpace_iff h hJ hJ' ha hb φ) (image_setOf_isTranslate Φ.toHomeomorph)

end HeegaardFloer.Conjugation

end
