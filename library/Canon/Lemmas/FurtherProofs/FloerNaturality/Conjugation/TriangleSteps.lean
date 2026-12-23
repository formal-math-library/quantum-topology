/-
The conjugates of changes of one family of circles, for any structure.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleCount

/-!
# Conjugate changes of circles

Conjugation exchanges the lower and the upper circles.  So a change of the upper circles with data
for its triangle map, at a structure `s`, gives a change of the lower circles of the conjugate
diagrams with such data at the conjugate of `s`, and conversely.  The two count conjugate triangles,
so their coefficients agree.

## Main definitions

* `FurtherProofs.FloerNaturality.conjugateUpper`,
  `FurtherProofs.FloerNaturality.conjugateLower`: the conjugate changes.

## Main results

* `FurtherProofs.FloerNaturality.coefficient_conjugateUpper`,
  `FurtherProofs.FloerNaturality.coefficient_conjugateLower`: the coefficients agree.
-/

open Set
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {f : Flavour}
  {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier} {J : D.StructurePath} {J' : D'.StructurePath}
  (hs : SmoothEulerStructure.conj s = s')

/-- **The conjugate of a change of the upper circles** is a change of the lower circles. -/
def conjugateUpper (σ : UpperTriangleStep f s D J D' J') :
    LowerTriangleStep f s' (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') where
  toTripleData := σ.toTripleData.conjugate
  surfaceEquiv :=
    conjugateSurfaceMap σ.surfaceEquiv (conjugateHomeomorph D) (conjugateHomeomorph D')
  holomorphic := holomorphic_conjugateSurfaceMap σ.holomorphic
  bodies_eq := ⟨σ.bodies_eq.2, σ.bodies_eq.1⟩
  inclusion_eq := inclusion_conjugateSurfaceMap σ.inclusion_eq
  lower_eq := range_conjugateSurfaceMap σ.upper_eq
  upper_eq := range_conjugateSurfaceMap σ.lower_eq
  isEquivalent := areEquivalentFamilies_map σ.isEquivalent
    (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D))
  isAdmissible :=
    have ⟨K, h₁, h₃, h₂, h⟩ := σ.isAdmissible
    ⟨K.conj, h₁.conjugate hs, h₃.conjugate hs, h₂.conjugate, K.isTriangleAdmissibleFor_conj h⟩
  output := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) σ.output
  intertwines := intertwinesPaths_conjugateSurfaceMap σ.intertwines
  isNearlySymmetric :=
    have h := σ.toTripleData.isConjugateTriple_image D.lower D.upper
    ⟨h.isNearlySymmetricPathFor_conjPath σ.isNearlySymmetric.1,
      h.isNearlySymmetricPathFor_conjPath σ.isNearlySymmetric.2⟩

/-- **The conjugate of a change of the lower circles** is a change of the upper circles. -/
def conjugateLower (σ : LowerTriangleStep f s D J D' J') :
    UpperTriangleStep f s' (conjugateDiagram D)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') where
  toTripleData := σ.toTripleData.conjugate
  surfaceEquiv :=
    conjugateSurfaceMap σ.surfaceEquiv (conjugateHomeomorph D) (conjugateHomeomorph D')
  holomorphic := holomorphic_conjugateSurfaceMap σ.holomorphic
  bodies_eq := ⟨σ.bodies_eq.2, σ.bodies_eq.1⟩
  inclusion_eq := inclusion_conjugateSurfaceMap σ.inclusion_eq
  lower_eq := range_conjugateSurfaceMap σ.upper_eq
  upper_eq := range_conjugateSurfaceMap σ.lower_eq
  isEquivalent := areEquivalentFamilies_map σ.isEquivalent
    (surfaceDiffeomorph (isAntiBiholomorphic_conjugateHomeomorph D))
  isAdmissible :=
    have ⟨K, h₁, h₃, h₂, h⟩ := σ.isAdmissible
    ⟨K.conj, h₁.conjugate hs, h₃.conjugate hs, h₂.conjugate, K.isTriangleAdmissibleFor_conj h⟩
  output := conjPath (isAntiBiholomorphic_conjugateHomeomorph D) σ.output
  intertwines := intertwinesPaths_conjugateSurfaceMap σ.intertwines
  isNearlySymmetric :=
    have h := σ.toTripleData.isConjugateTriple_image D.lower D.upper
    ⟨h.isNearlySymmetricPathFor_conjPath σ.isNearlySymmetric.1,
      h.isNearlySymmetricPathFor_conjPath σ.isNearlySymmetric.2⟩

variable {K : EndomorphismFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
  (hK : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e)
  {x : D.spinGenerators s} {y : D'.spinGenerators s} {x' : (conjugateDiagram D).spinGenerators s'}
  {y' : (conjugateDiagram D').spinGenerators s'}
  (hx : Carries (conjugateHomeomorph D) x.1.1 x'.1.1)
  (hy : Carries (conjugateHomeomorph D') y.1.1 y'.1.1)
include hK hx hy

/-- **The coefficients of the conjugate of a change of the upper circles**, with the conjugate
family and the relabelled chain, are those of the change at conjugate generators. -/
theorem coefficient_conjugateUpper (σ : UpperTriangleStep f s D J D' J')
    (θ : ↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2)
    (i : ℤ) :
    (conjugateUpper hs σ).coefficient
        (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph D) K)
        (σ.toTripleData.isConjugateCurves_upper.chainMap _ θ) x' y' i =
      σ.coefficient K θ x y i := by
  classical
  refine (finsum_eq_of_bijective σ.toTripleData.isConjugateCurves_lower.generatorEquiv
    (Equiv.bijective _) fun v => ?_).symm
  refine if_congr (carries_conjugateSurfaceMap_iff
    ((carries_iff_eq (conjugateHomeomorph D) v.1 _).2 rfl) hy).symm ?_ rfl
  refine ((σ.toTripleData.isConjugateCurves_upper.sum_chainMap _ θ _).trans ?_).symm
  refine Finsupp.sum_congr fun q _ => congrArg (θ q * ·) ?_
  rw [← (carries_iff_eq (conjugateHomeomorph D) x.1.1 x'.1.1).1 hx]
  exact triangleLevelCount_eq σ.toTripleData.isConjugateTriangleCurves_upper D.basepoint hK
    x.1.1 q.1.1 v.1 _

/-- **The coefficients of the conjugate of a change of the lower circles**, with the conjugate
family and the relabelled chain, are those of the change at conjugate generators. -/
theorem coefficient_conjugateLower (σ : LowerTriangleStep f s D J D' J')
    (θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2)
    (i : ℤ) :
    (conjugateLower hs σ).coefficient
        (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph D) K)
        (σ.toTripleData.isConjugateCurves_third_lower.chainMap _ θ) x' y' i =
      σ.coefficient K θ x y i := by
  classical
  refine (finsum_eq_of_bijective σ.toTripleData.isConjugateCurves_third_upper.generatorEquiv
    (Equiv.bijective _) fun v => ?_).symm
  refine if_congr (carries_conjugateSurfaceMap_iff
    ((carries_iff_eq (conjugateHomeomorph D) v.1 _).2 rfl) hy).symm ?_ rfl
  refine ((σ.toTripleData.isConjugateCurves_third_lower.sum_chainMap _ θ _).trans ?_).symm
  refine Finsupp.sum_congr fun q _ => congrArg (θ q * ·) ?_
  rw [← (carries_iff_eq (conjugateHomeomorph D) x.1.1 x'.1.1).1 hx]
  exact triangleLevelCount_eq σ.toTripleData.isConjugateTriangleCurves_lower D.basepoint hK
    q.1.1 x.1.1 v.1 _

end FurtherProofs.FloerNaturality

end
