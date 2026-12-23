import Canon.Lemmas.FloerApplications.Based.HatComplex
import Canon.Lemmas.FloerApplications.Based.Moves
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge

/-!
# Based diagrams and pointed Heegaard diagrams

A based diagram `FarFloer.Based.BasedDiagram` has two families of `d` circles and `k` basepoints on
a closed Riemann surface of genus `g`, in any numbers; a pointed Heegaard diagram
`FloerAnalysis.PointedDiagram` is one with `d + 1 = g + k`. For these diagrams all notions of the
two agree: the generators, the relative Maslov grading, the diffeomorphisms, the data for almost
complex structures, the hat complex and the equivalence of hat complexes.

## Main results

* `Published2.Links.BasedDiagram.equiv`: pointed diagrams are the based diagrams with the count.
* `generator_eq`, `hasDegreeDifference_iff`, `isAdmissible_iff`, `isPointedDiffeomorphism_iff`.
* `nearlySymmetricDataEquiv`, `isPath_iff`, `holdsForGenericPath_iff`, `analyticDataEquiv`.
* `hatDifferential_eq`, `areEquivalent_iff`, `areEquivalentForGenericPaths_iff`.
-/

open scoped Manifold ContDiff
open FloerAnalysis FarFloer.Signs

noncomputable section

namespace Published2.Links.BasedDiagram

/-- Pointed Heegaard diagrams are the based diagrams in which the number `d` of the circles of a
family is the genus plus the number of basepoints less one: surface, circles and basepoints are
kept. -/
def equiv : PointedDiagram ≃ {D : FarFloer.Based.BasedDiagram // D.d + 1 = D.genus + D.k} where
  toFun D := ⟨toBasedDiagram D, D.d_add_one⟩
  invFun D :=
    { genus := D.1.genus
      k := D.1.k
      d := D.1.d
      d_add_one := D.2
      d_pos := D.1.d_pos
      Surface := D.1.Surface
      isOfType := D.1.isOfType
      lower := D.1.lower
      upper := D.1.upper
      w := D.1.w
      lower_isSmoothEmbedding := D.1.lower_isSmoothEmbedding
      upper_isSmoothEmbedding := D.1.upper_isSmoothEmbedding
      lower_disjoint := D.1.lower_disjoint
      upper_disjoint := D.1.upper_disjoint
      transverse := D.1.transverse
      w_injective := D.1.w_injective
      w_notMem := D.1.w_notMem
      lower_component := D.1.lower_component
      upper_component := D.1.upper_component }
  left_inv _ := rfl
  right_inv _ := rfl

variable (D D' : PointedDiagram)

/-- The generators of a pointed Heegaard diagram, the common points of its two tori, are those of
the based diagram. -/
theorem generator_eq : (equiv D).1.Generator = D.Generator :=
  rfl

/-- A pointed Heegaard diagram is admissible exactly when the based diagram is. -/
theorem isAdmissible_iff : (equiv D).1.IsAdmissible ↔ D.IsAdmissible :=
  Iff.rfl

/-- The relative Maslov grading of a pointed Heegaard diagram is that of the based diagram. -/
theorem hasDegreeDifference_iff (x y : D.Generator) (m : ℤ) :
    (equiv D).1.HasDegreeDifference x y m ↔ D.HasDegreeDifference x y m :=
  Iff.rfl

/-- A diffeomorphism of the surfaces of two pointed Heegaard diagrams is a diffeomorphism of the
pointed diagrams exactly when it is one of the based diagrams. -/
theorem isPointedDiffeomorphism_iff (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) :
    (equiv D).1.IsPointedDiffeomorphism (equiv D').1 e ↔ D.IsPointedDiffeomorphism D' e :=
  Iff.rfl

/-- The data for nearly symmetric almost complex structures on a pointed Heegaard diagram are those
on the based diagram: the marked points, the open set `V` and the metric are kept. -/
def nearlySymmetricDataEquiv :
    NearlySymmetricData D ≃ FarFloer.Based.NearlySymmetricData (equiv D).1 where
  toFun A := ⟨A.marked, A.nearDiagonal, A.metric, A.isData, A.meetsEveryRegion⟩
  invFun A := ⟨A.marked, A.nearDiagonal, A.metric, A.isData, A.meetsEveryRegion⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The analytic data of a pointed Heegaard diagram are those of the based diagram. -/
def analyticDataEquiv : AnalyticData D ≃ FarFloer.Based.AnalyticData (equiv D).1 where
  toFun A := ⟨nearlySymmetricDataEquiv D A.toNearlySymmetricData, A.disjoint_closure, A.w_mem⟩
  invFun A :=
    ⟨(nearlySymmetricDataEquiv D).symm A.toNearlySymmetricData, A.disjoint_closure, A.w_mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Path

variable {D D'}

/-- The nearly symmetric paths for corresponding data are the same. -/
theorem isPath_iff (A : NearlySymmetricData D)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    (nearlySymmetricDataEquiv D A).IsPath J ↔ A.IsPath J :=
  Iff.rfl

/-- A property holds for a generic path of corresponding data at the same time. -/
theorem holdsForGenericPath_iff (A : NearlySymmetricData D)
    (P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) :
    (nearlySymmetricDataEquiv D A).HoldsForGenericPath P ↔ A.HoldsForGenericPath P :=
  Iff.rfl

/-- The differential of the hat complex of a pointed Heegaard diagram is that of the based diagram,
for every path of almost complex structures. -/
theorem hatDifferential_eq (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    (equiv D).1.hatDifferential J = D.hatDifferential J :=
  rfl

/-- Two pointed Heegaard diagrams with paths and filtering points have equivalent filtered hat
complexes exactly when the based diagrams do. -/
theorem areEquivalent_iff
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (z : Finset D.Surface)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z' : Finset D'.Surface) :
    FarFloer.Based.AreEquivalent (equiv D).1 J z (equiv D').1 J' z' ↔
      AreEquivalent D J z D' J' z' :=
  Iff.rfl

/-- Two pointed Heegaard diagrams with analytic data have equivalent hat complexes for generic paths
exactly when the based diagrams with the corresponding data do. -/
theorem areEquivalentForGenericPaths_iff (A : AnalyticData D) (z : Finset D.Surface)
    (A' : AnalyticData D') (z' : Finset D'.Surface) :
    FarFloer.Based.AreEquivalentForGenericPaths (analyticDataEquiv D A) z
        (analyticDataEquiv D' A') z' ↔
      AreEquivalentForGenericPaths A z A' z' :=
  Iff.rfl

end Path

end Published2.Links.BasedDiagram
