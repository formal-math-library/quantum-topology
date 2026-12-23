/-
Contact structures whose distinguished generators are not null-homologous.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.HeegaardFloer.Contact

/-!
# Contact structures with non-zero class

The class of a contact structure is represented by the distinguished generator of each of its
contact diagrams.

## Main definitions

* `FurtherProofs.ContactClass.HasOneClass`: the generators are null-homologous together.
* `FurtherProofs.ContactClass.HasNonzeroClass`: none of them is null-homologous.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)

/-- If the distinguished generator of one contact diagram of `α` is null-homologous for one generic
path, then so is that of every other one for every generic path. -/
def HasOneClass : Prop :=
  ∀ (D D' : AnalyticDiagram (-o)) (x : D.Generator) (x' : D'.Generator),
    IsContactDiagram o α D x → IsContactDiagram o α D' x' →
      ∀ J ∈ GenericPaths D, ∀ J' ∈ GenericPaths D',
        IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x →
          IsBoundaryGenerator (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' x'

/-- The distinguished generator of a contact diagram of `α` is never null-homologous. -/
def HasNonzeroClass : Prop :=
  ∀ (D : AnalyticDiagram (-o)) (x : D.Generator), IsContactDiagram o α D x →
    ∀ J ∈ GenericPaths D,
      ¬ IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x

variable {o α}

/-- One diagram and one path are enough. -/
theorem HasOneClass.hasNonzeroClass (h : HasOneClass o α) {D : AnalyticDiagram (-o)}
    {x : D.Generator} (hx : IsContactDiagram o α D x) {J : D.StructurePath}
    (hJ : J ∈ GenericPaths D)
    (h0 : ¬ IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x) :
    HasNonzeroClass o α :=
  fun D' x' hx' J' hJ' hb => h0 (h D' D x' x hx' hx J' hJ' J hJ hb)

end FurtherProofs.ContactClass
