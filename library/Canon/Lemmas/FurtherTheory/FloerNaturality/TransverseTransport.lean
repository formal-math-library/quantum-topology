/-
Transversality of all classes of discs under a diffeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths

/-!
# Transversality under a diffeomorphism

A diffeomorphism that carries two tori to two tori and one path of almost complex structures to
another carries the discs of the one path to those of the other together with their linearised
equations.  It is the composite of two maps that exchange the tori and reverse the strip: the
identity, from the path `J_s` to `-J_{1-s}`, and the diffeomorphism itself.

## Main results

* `FurtherTheory.FloerNaturality.isTransverse_of_intertwines`: transversality is carried.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {T T' : Type*} {n : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin n → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X'] {q : (Fin n → T) → X} {q' : (Fin n → T') → X'}
  {A B : Fin n → Set T} {A' B' : Fin n → Set T'}
  {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X'}

/-- **Transversality is carried by a diffeomorphism.** -/
theorem isTransverse_of_intertwines {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ X'}
    (h : ModuliTransport.Intertwines Φ J J')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J)
    (hA : Φ.toHomeomorph '' torus.model q A = torus.model q' A')
    (hB : Φ.toHomeomorph '' torus.model q B = torus.model q' B')
    (ht : GenericPaths.IsTransverse q A B J) : GenericPaths.IsTransverse q' A' B' J' := by
  have hJ' := ModuliTransport.isAlmostComplexPath_of_intertwines h hJ
  have hJ₁ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) fun r x => -J (1 - r) x :=
    isAlmostComplexPath_neg (Duality.isAlmostComplexPath_reversePath 𝓘(ℝ, Fin n → ℂ) hJ)
  refine GenericPaths.isTransverseStripFamily_const_iff.1 (isTransverseStripFamily_of_intertwines
    (Φ := Φ) (K := fun s _ => (fun r x => -J (1 - r) x : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X) s)
    (fun _ r _ x v => ?_) (GenericPaths.isAlmostComplexFamily_const_iff.2 hJ₁)
    (GenericPaths.isAlmostComplexFamily_const_iff.2 hJ') hA hB
    (isTransverseStripFamily_of_intertwines
      (Φ := Diffeomorph.refl 𝓘(ℝ, Fin n → ℂ) X ∞) (K := fun s _ => J s) (fun _ r _ x v => ?_)
      (GenericPaths.isAlmostComplexFamily_const_iff.2 hJ)
      (GenericPaths.isAlmostComplexFamily_const_iff.2 hJ₁) (image_id _) (image_id _)
      (GenericPaths.isTransverseStripFamily_const_iff.2 ht)))
  · exact (map_neg (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Φ x) (J (1 - r) x v)).trans
      (congrArg Neg.neg (h (1 - r) x v))
  · have hid : ∀ w : Fin n → ℂ, (show Fin n → ℂ from mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (Diffeomorph.refl 𝓘(ℝ, Fin n → ℂ) X ∞) x w) = w := fun w =>
      congrArg (fun L : TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x =>
        L w) (mfderiv_id (I := 𝓘(ℝ, Fin n → ℂ)) (x := x))
    have e : J (1 - (1 - r)) x v = J r x v := by rw [sub_sub_cancel]
    refine (hid _).trans (e.symm.trans ((neg_neg (J (1 - (1 - r)) x v : Fin n → ℂ)).symm.trans ?_))
    exact congrArg (fun w : Fin n → ℂ => -(-J (1 - (1 - r)) x w : Fin n → ℂ)) (hid v).symm

end FurtherTheory.FloerNaturality

end
