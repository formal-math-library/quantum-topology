/-
Transversality of one class of disks under diffeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths

/-!
# Carrying a class that is cut out transversally

A diffeomorphism of two models of symmetric products that carries the tori and one path of almost
complex structures to another carries the disks of a class together with their linearised equations.
So does one that exchanges the tori and reverses the strip, and the former is the composite of two
of the latter.

## Main results

* `HeegaardFloer.Conjugation.isTransverseClass_of_intertwines`: with the tori exchanged.
* `HeegaardFloer.Conjugation.isTransverseClass_comp`: with the tori carried.
-/

open Set Metric FloerAnalysis HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff

namespace HeegaardFloer.Conjugation

variable {T T' X X' : Type*} {n : ℕ} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin n → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X'] {q : (Fin n → T) → X} {q' : (Fin n → T') → X'}
  {A B : Fin n → Set T} {A' B' : Fin n → Set T'} {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) X'} {x y : X}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ X'}

/-- The conjugate of a class cut out transversally, in any models of the symmetric products. -/
theorem isTransverseClass_of_intertwines (hint : IntertwinesConjugate Φ J J')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J')
    (ha : Φ.toHomeomorph '' torus.model q B = torus.model q' A')
    (hb : Φ.toHomeomorph '' torus.model q A = torus.model q' B')
    {φ : WhitneyClass (torus.model q A) (torus.model q B) x y}
    (ht : IsKnotFilteredComplex.IsTransverseClass q A B J φ) :
    IsKnotFilteredComplex.IsTransverseClass q' A' B' J'
      (Conjugation.classEquiv Φ.toHomeomorph ha hb x y φ) := by
  intro u' hu'
  obtain ⟨u, rfl⟩ := (diskEquiv Φ.toHomeomorph).surjective u'
  have hu := (diskEquiv_mem_moduliSpace_iff hint hJ hJ' ha hb φ u).1 hu'
  obtain ⟨r, hr, hmap, hlin, hs⟩ := ht u hu
  have hint' : IntertwinesConjugateFamily Φ (fun s _ => J s) fun s _ => J' s := fun _ => hint
  have hlin' := isFamilyLinearization_conjRep (r := r) hint'
    (FloerAnalysis.GenericPaths.isAlmostComplexFamily_const_iff.2 hJ') (u := u)
    (Tα := torus.model q A) (Tβ := torus.model q B) (φ := φ)
    ⟨FloerAnalysis.GenericPaths.isAlmostComplexFamily_const_iff.2 hu.1, hu.2⟩ hr hmap hlin
  have hover := isOver_conjRep (Φ := Φ) ha hb hr
  have hmap' : ∀ p ∈ strip, (conjRep Φ r).map p =
      diskExtension (diskEquiv Φ.toHomeomorph u) (stripPoint p) := fun p hp => by
    show Φ (r.map (reflectStrip p)) = _
    rw [diskEquiv_apply, diskExtension_conjDisk, hmap _ (reflectStrip_mem_strip_iff.2 hp),
      stripPoint_reflectStrip]
    rfl
  have hs' := surjOn_familyOperator_conjRep (r := r) hint' hs
  exact ⟨conjRep Φ r, hover, hmap', hlin', hs'⟩

/-- **A diffeomorphism carries a class that is cut out transversally** to such a class. -/
theorem isTransverseClass_comp (h : Intertwines Φ J J') (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J)
    (ha : Φ.toHomeomorph '' torus.model q A = torus.model q' A')
    (hb : Φ.toHomeomorph '' torus.model q B = torus.model q' B')
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk (torus.model q A) (torus.model q B) x y u)
    (hu' : IsWhitneyDisk (torus.model q' A') (torus.model q' B') (Φ x) (Φ y) (compEquiv Φ u))
    (ht : IsKnotFilteredComplex.IsTransverseClass q A B J (Quot.mk _ ⟨u, hu⟩)) :
    IsKnotFilteredComplex.IsTransverseClass q' A' B' J' (Quot.mk _ ⟨compEquiv Φ u, hu'⟩) := by
  have hJ₁ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) fun r x => -J (1 - r) x :=
    isAlmostComplexPath_neg (Duality.isAlmostComplexPath_reversePath 𝓘(ℝ, Fin n → ℂ) hJ)
  have h1 := isTransverseClass_of_intertwines (q' := q) (A' := B) (B' := A)
    (Φ := Diffeomorph.refl 𝓘(ℝ, Fin n → ℂ) X ∞) (J' := fun r x => -J (1 - r) x)
    (fun r _ x v => ?_) hJ hJ₁ (image_id _) (image_id _) ht
  have h2 := isTransverseClass_of_intertwines (Φ := Φ) (J' := J') (fun r _ x v => ?_) hJ₁
    (isAlmostComplexPath_of_intertwines h hJ) ha hb h1
  · refine (congrArg (IsKnotFilteredComplex.IsTransverseClass (x := Φ x) (y := Φ y) q' A' B' J')
      ?_).mpr h2
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z =>
        congrArg (Φ ∘ u) (reflect_reflect z).symm))
  · exact (map_neg (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) Φ x) (J (1 - r) x v)).trans
      (congrArg Neg.neg (h (1 - r) x v))
  · have hid : ∀ w : Fin n → ℂ, (show Fin n → ℂ from mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (Diffeomorph.refl 𝓘(ℝ, Fin n → ℂ) X ∞) x w) = w := fun w =>
      congrArg (fun L : TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x =>
        L w) (mfderiv_id (I := 𝓘(ℝ, Fin n → ℂ)) (x := x))
    have e : J (1 - (1 - r)) x v = J r x v := by rw [sub_sub_cancel]
    refine (hid _).trans (e.symm.trans ((neg_neg (J (1 - (1 - r)) x v : Fin n → ℂ)).symm.trans ?_))
    exact congrArg (fun w : Fin n → ℂ => -(-J (1 - (1 - r)) x w : Fin n → ℂ)) (hid v).symm

end HeegaardFloer.Conjugation
