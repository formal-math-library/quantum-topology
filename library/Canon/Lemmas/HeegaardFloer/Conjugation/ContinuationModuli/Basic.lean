/-
Continuation moduli spaces under conjugation.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.IntertwiningFamily
import Canon.Lemmas.HeegaardFloer.Conjugation.Moduli

/-!
# Continuation moduli spaces under conjugation

## Main results

* `HeegaardFloer.Conjugation.image_continuationModuli`: the moduli spaces correspond.
-/

open Metric Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis

section Disks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X']

variable {Φ : X ≃ₘ^∞⟮I, I⟯ X'}
  {K : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {K' : ℝ → ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p}
  [IsManifold I ∞ X] [IsManifold I ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- **The moduli spaces of a class and of its conjugate correspond.** -/
theorem image_continuationModuli (h : IntertwinesConjugateFamily Φ K K')
    (hK : IsAlmostComplexFamily I K) (hK' : IsAlmostComplexFamily I K')
    (ha : Φ.toHomeomorph '' Tβ = Tα') (hb : Φ.toHomeomorph '' Tα = Tβ') {x y : X}
    (φ : WhitneyClass Tα Tβ x y) :
    diskEquiv Φ.toHomeomorph '' continuationModuli I K Tα Tβ x y φ =
      continuationModuli I K' Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
        (classEquiv Φ.toHomeomorph ha hb x y φ) := by
  refine subset_antisymm
    (image_subset_iff.2 fun u hu => conjDisk_mem_continuationModuli h hK' ha hb hu) fun u' hu' => ?_
  obtain ⟨-, hw', hq, hsm', heq'⟩ := hu'
  have hmem : u' ∈ continuationModuli I K' Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
      (Quot.mk _ ⟨u', hw'⟩) := ⟨hK', hw', rfl, hsm', heq'⟩
  have ha' : Φ.symm.toHomeomorph '' Tβ' = Tα := by
    rw [← hb, ← image_comp]
    simp [Function.comp_def]
  have hb' : Φ.symm.toHomeomorph '' Tα' = Tβ := by
    rw [← ha, ← image_comp]
    simp [Function.comp_def]
  obtain ⟨-, hw, -, hsm, heq⟩ :=
    conjDisk_mem_continuationModuli (fun t => (h t).symm) hK ha' hb' hmem
  set u := diskEquiv Φ.symm.toHomeomorph u'
  have hu' : diskEquiv Φ.toHomeomorph u = u' := conjDisk_conjDisk Φ.toHomeomorph.symm u'
  have hwu : IsWhitneyDisk Tα Tβ x y u := by
    have h2 := hw
    rwa [show Φ.symm.toHomeomorph (Φ.toHomeomorph x) = x from Φ.symm_apply_apply x,
      show Φ.symm.toHomeomorph (Φ.toHomeomorph y) = y from Φ.symm_apply_apply y] at h2
  refine ⟨u, ⟨hK, hwu, ?_, hsm, heq⟩, hu'⟩
  refine (classEquiv Φ.toHomeomorph ha hb x y).injective (Eq.trans ?_ hq)
  have h1 : IsWhitneyDisk Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
      (conjDisk (Φ.toHomeomorph : C(X, X')) u) := by
    rw [← diskEquiv_apply, hu']
    exact hw'
  exact (classEquiv_mk _ ha hb hwu h1).trans (congrArg (Quot.mk _) (Subtype.ext hu'))

end Disks

end Conjugation
end HeegaardFloer
