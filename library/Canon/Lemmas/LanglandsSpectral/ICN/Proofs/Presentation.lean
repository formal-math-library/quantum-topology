import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramMaps
import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram

/-!
# Local systems in the zero locus of the polar part

On two charts with fields, that of the first divisible by `h`, the maps out of the diagram of
connections with poles give the stack of bundles with connections with poles along `h`, those out
of its parts the stacks of bundles and of bundles with a polar part.  The polar part maps the first
to the last, forgetting it and the zero polar part relate the last two, and a local system
restricts strictly to a point of the zero locus of the polar part.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main definitions

* `LanglandsSpectral.PoleChart.bundleStack`, `polarStack`, `poleStack`: the three stacks.
* `forgetPolar`, `zeroPolar`, `polarPart`: the maps between them, with
  `zeroPolar_forgetPolar`.
* `LanglandsSpectral.PoleChart.toZeroLocus`: local systems into the zero locus of the polar part.
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsSpectral.PoleChart

open AlgebraicGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) (Z : Prestack k)

/-- The stack of bundles on the two charts. -/
abbrev bundleStack : Prestack k :=
  diagramStack P.bundleDiagram Z

/-- The stack of bundles with a polar part along `h`. -/
abbrev polarStack : Prestack k :=
  diagramStack P.polarDiagram Z

/-- The stack of bundles with a connection with poles along `h`. -/
abbrev poleStack : Prestack k :=
  diagramStack P.poleDiagram Z

/-- Forgetting the polar part. -/
def forgetPolar : (P.polarStack Z).obj ⟶ (P.bundleStack Z).obj :=
  diagramRestrict Z bundleToPolar P.bundleToPolar_polarDiagram

/-- The zero polar part. -/
def zeroPolar : (P.bundleStack Z).obj ⟶ (P.polarStack Z).obj :=
  diagramRestrict Z polarToBundle P.polarToBundle_bundleDiagram

/-- The polar part of a connection with poles. -/
def polarPart : (P.poleStack Z).obj ⟶ (P.polarStack Z).obj :=
  diagramRestrict Z IsPolarVertex.ι rfl

omit [CharZero k] in
/-- **The zero polar part is a section.** -/
theorem zeroPolar_forgetPolar : P.zeroPolar Z ≫ P.forgetPolar Z = 𝟙 _ := by
  rw [zeroPolar, forgetPolar, diagramRestrict_comp]
  exact (diagramRestrict_congr Z bundleToPolar_polarToBundle _).trans (diagramRestrict_id Z)

omit [CharZero k] in
/-- The two restrictions of a local system agree in the stack of polar parts, strictly. -/
theorem restrictToDiagram_zeroPolar :
    restrictToDiagram P.bundleDiagram Z ≫ P.zeroPolar Z =
      restrictToDiagram P.poleDiagram Z ≫ P.polarPart Z :=
  (restrictToDiagram_diagramRestrict Z _ _).trans (restrictToDiagram_diagramRestrict Z _ _).symm

/-- **Local systems lie in the zero locus of the polar part.** -/
def toZeroLocus : (localSystems X Z).obj ⟶ pathFibreProduct (P.zeroPolar Z) (P.polarPart Z) :=
  pathFibreProduct.lift (restrictToDiagram P.bundleDiagram Z)
    (restrictToDiagram P.poleDiagram Z) (P.restrictToDiagram_zeroPolar Z)

end LanglandsSpectral.PoleChart

end
