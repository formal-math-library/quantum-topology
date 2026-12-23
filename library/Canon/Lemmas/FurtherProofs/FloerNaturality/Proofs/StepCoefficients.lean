/-
Lemmas only: homotopies of the coefficients of a change of circles, read on the triple diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.CornerMaps
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.CarriedRecord
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.HomotopicCoefficients

/-!
# Homotopies of the coefficients of a step

The coefficients of a change of circles are the counts of triangles of its triple diagram with a
chain in the corner, the generators of the output pair being read on the second diagram.  So
homotopies on the triple diagram are homotopies between the complexes of the two diagrams.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_upper`: changes of the upper circles.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_lower`: changes of the lower circles.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges
open FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {D' : AnalyticDiagram X.orientation}
  {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1)

/-- **Changes of the upper circles.** -/
theorem areHomotopicCoefficients_upper (σ : UpperTriangleStep f s D J D' J')
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) J')
    {K K' : (triple σ.toTripleData hd).FamilyOn}
    {θ θ' : (triple σ.toTripleData hd).Generator 1 2 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h : AreHomotopicCoefficients f
      (restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 0) (j := 1) 0 J)
        (D.spinGenerators s) (D.spinGenerators s))
      (restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 0) (j := 2) 0 σ.output)
        ((upperOutput hd σ).spinGenerators s) ((upperOutput hd σ).spinGenerators s))
      (restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) 0 K θ)
        (D.spinGenerators s) ((upperOutput hd σ).spinGenerators s))
      (restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) 0 K' θ')
        (D.spinGenerators s) ((upperOutput hd σ).spinGenerators s))) :
    AreHomotopicCoefficients f
      (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
      (fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D'.lower)
        (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1)
      (σ.coefficient K θ) (σ.coefficient K' θ') := by
  have ht := isTransport_upperOutput hd σ
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators
    (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1
  have hcoef : ∀ K θ x v n, σ.coefficient K θ x (e v) n =
      rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0 K θ x.1 v.1 n :=
    fun K θ x v n => (finsum_eq_single _ v.1 fun w hw => if_neg fun hvy => hw
      (Subtype.ext (hvy.symm.unique (he v).symm))).trans (if_pos (he v))
  exact h.congr_right e (fun v w n => FurtherTheory.Naturality.levelCount_eq ht
    σ.isNearlySymmetric.2.1 hJ' (he v) (he w) n) (hcoef K θ) (hcoef K' θ')

/-- **Changes of the lower circles.** -/
theorem areHomotopicCoefficients_lower (σ : LowerTriangleStep f s D J D' J')
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) J')
    {K K' : (triple σ.toTripleData hd).FamilyOn}
    {θ θ' : (triple σ.toTripleData hd).Generator 2 0 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (h : AreHomotopicCoefficients f
      (restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 0) (j := 1) 0 J)
        (D.spinGenerators s) (D.spinGenerators s))
      (restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 2) (j := 1) 0 σ.output)
        ((lowerOutput hd σ).spinGenerators s) ((lowerOutput hd σ).spinGenerators s))
      (restrictCoeff (leftProduct (D := triple σ.toTripleData hd) (l := 1) 0 K θ)
        (D.spinGenerators s) ((lowerOutput hd σ).spinGenerators s))
      (restrictCoeff (leftProduct (D := triple σ.toTripleData hd) (l := 1) 0 K' θ')
        (D.spinGenerators s) ((lowerOutput hd σ).spinGenerators s))) :
    AreHomotopicCoefficients f
      (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
      (fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D'.lower)
        (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1)
      (σ.coefficient K θ) (σ.coefficient K' θ') := by
  have ht := isTransport_lowerOutput hd σ
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators
    (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1
  have hcoef : ∀ K θ x v n, σ.coefficient K θ x (e v) n =
      leftProduct (D := triple σ.toTripleData hd) (i := 2) (j := 0) (l := 1) 0 K θ x.1 v.1 n :=
    fun K θ x v n => (finsum_eq_single _ v.1 fun w hw => if_neg fun hvy => hw
      (Subtype.ext (hvy.symm.unique (he v).symm))).trans (if_pos (he v))
  exact h.congr_right e (fun v w n => FurtherTheory.Naturality.levelCount_eq ht
    σ.isNearlySymmetric.2.1 hJ' (he v) (he w) n) (hcoef K θ) (hcoef K' θ')

end FurtherProofs.FloerNaturality
