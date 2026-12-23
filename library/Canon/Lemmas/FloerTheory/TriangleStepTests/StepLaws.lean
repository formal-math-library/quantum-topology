/-
What a triangle step forbids: bad paths and one-signed domains between equivalent families.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Naturality.StepPairings
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights

/-!
# Data that no triangle step has

The path of a step squares to minus one, so in positive genus the zero path starts no step.  As
the torsion structure pairs to zero, no step has between the moved family and its image a periodic
domain of one sign: two parallel circles on one side of the basepoint make no step.

## Main results

* `FloerTheory.TriangleStepTests.isEmpty_upperStep_zero_path`, `isEmpty_lowerStep_zero_path`.
* `FloerTheory.TriangleStepTests.eq_zero_of_upperStep_middle`, `eq_zero_of_lowerStep_middle`.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set
open Manifold3 (circleSet IsPeriodicDomain)

noncomputable section

namespace FloerTheory.TriangleStepTests

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The zero path squares to zero, so it is almost complex in no positive dimension. -/
theorem not_isAlmostComplexPath_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : 0 < d) (x : SymmetricProductSpace S d) :
    ¬ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun (_ : ℝ) (q : SymmetricProductSpace S d) =>
      (0 : TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)) := fun h => by
  have := congrFun (h.1 0 (left_mem_Icc.2 zero_le_one) x (1 : Fin d → ℂ)) ⟨0, hd⟩
  exact absurd (show (0 : ℂ) = -1 from this) (by norm_num)

/-- No change of the upper circles starts at the zero path. -/
theorem isEmpty_upperStep_zero_path (hg : 0 < D.genus) :
    IsEmpty (UpperTriangleStep f s D (fun _ _ => 0) D' J') :=
  ⟨fun σ => not_isAlmostComplexPath_zero (by omega)
    (SymmetricProductSpace.mk fun _ => D.basepoint) σ.isNearlySymmetric.1.1⟩

/-- No change of the lower circles starts at the zero path. -/
theorem isEmpty_lowerStep_zero_path (hg : 0 < D.genus) :
    IsEmpty (LowerTriangleStep f s D (fun _ _ => 0) D' J') :=
  ⟨fun σ => not_isAlmostComplexPath_zero (by omega)
    (SymmetricProductSpace.mk fun _ => D.basepoint) σ.isNearlySymmetric.1.1⟩

/-- In a step of the upper circles, where the pairing of `s` with the zero domain is zero, a
periodic domain of the upper circles and the third family with no negative multiplicity is zero. -/
theorem eq_zero_of_upperStep_middle (σ : UpperTriangleStep f s D J D' J')
    (h₁ : HasChernPairing X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) (fun _ => 0) s 0)
    (h₃ : HasChernPairing X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ σ.third i) (fun _ => 0) s 0)
    {P : X.carrier → ℤ}
    (hP : IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (circleSet fun i => D.inclusion ∘ D.upper i) (circleSet fun i => D.inclusion ∘ σ.third i)
      {D.inclusion D.basepoint} P)
    (h0 : ∀ p ∈ (D.lowerBody ∩ D.upperBody) \ ((circleSet fun i => D.inclusion ∘ D.lower i) ∪
      (circleSet fun i => D.inclusion ∘ D.upper i) ∪ circleSet fun i => D.inclusion ∘ σ.third i),
      0 ≤ P p)
    {p : X.carrier}
    (hp : p ∈ (D.lowerBody ∩ D.upperBody) \ ((circleSet fun i => D.inclusion ∘ D.lower i) ∪
      (circleSet fun i => D.inclusion ∘ D.upper i) ∪ circleSet fun i => D.inclusion ∘ σ.third i)) :
    P p = 0 := by
  by_contra hne
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · obtain ⟨q, hq, hlt⟩ := (σ.isAdmissibleForPairings _ _ _ SpinAdmissible.isPeriodicDomain_zero
      (isPeriodicDomain_neg hP) SpinAdmissible.isPeriodicDomain_zero
      ⟨p, hp, by simpa using hne⟩ 0 0 0 h₁ rfl h₃).1 hf 0 (by simp)
    have := h0 q hq
    simp only [Nat.cast_zero, zero_add, add_zero] at hlt
    linarith
  · obtain ⟨-, q, hq, hlt⟩ := (σ.isAdmissibleForPairings _ _ _ SpinAdmissible.isPeriodicDomain_zero
      hP SpinAdmissible.isPeriodicDomain_zero ⟨p, hp, by simpa using hne⟩ 0 0 0 h₁ rfl h₃).2 hf
      (by simp)
    have := h0 q hq
    simp only [zero_add, add_zero] at hlt
    linarith

/-- The same for a step of the lower circles, with the third family in the first place. -/
theorem eq_zero_of_lowerStep_middle (σ : LowerTriangleStep f s D J D' J')
    (h₂ : HasChernPairing X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) (fun _ => 0) s 0)
    (h₃ : HasChernPairing X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ σ.third i) (fun i => D.inclusion ∘ D.upper i) (fun _ => 0) s 0)
    {P : X.carrier → ℤ}
    (hP : IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (circleSet fun i => D.inclusion ∘ σ.third i) (circleSet fun i => D.inclusion ∘ D.lower i)
      {D.inclusion D.basepoint} P)
    (h0 : ∀ p ∈ (D.lowerBody ∩ D.upperBody) \ ((circleSet fun i => D.inclusion ∘ σ.third i) ∪
      (circleSet fun i => D.inclusion ∘ D.lower i) ∪ circleSet fun i => D.inclusion ∘ D.upper i),
      0 ≤ P p)
    {p : X.carrier}
    (hp : p ∈ (D.lowerBody ∩ D.upperBody) \ ((circleSet fun i => D.inclusion ∘ σ.third i) ∪
      (circleSet fun i => D.inclusion ∘ D.lower i) ∪ circleSet fun i => D.inclusion ∘ D.upper i)) :
    P p = 0 := by
  by_contra hne
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · obtain ⟨q, hq, hlt⟩ := (σ.isAdmissibleForPairings _ _ _ (isPeriodicDomain_neg hP)
      SpinAdmissible.isPeriodicDomain_zero SpinAdmissible.isPeriodicDomain_zero
      ⟨p, hp, by simpa using hne⟩ 0 0 0 rfl h₂ h₃).1 hf 0 (by simp)
    have := h0 q hq
    simp only [Nat.cast_zero, add_zero] at hlt
    linarith
  · obtain ⟨-, q, hq, hlt⟩ := (σ.isAdmissibleForPairings _ _ _ hP
      SpinAdmissible.isPeriodicDomain_zero SpinAdmissible.isPeriodicDomain_zero
      ⟨p, hp, by simpa using hne⟩ 0 0 0 rfl h₂ h₃).2 hf (by simp)
    have := h0 q hq
    simp only [add_zero] at hlt
    linarith

end FloerTheory.TriangleStepTests

end
