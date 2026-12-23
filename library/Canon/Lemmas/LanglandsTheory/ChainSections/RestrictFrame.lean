import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Frame
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# Restricting frame sections to fewer labels

On a chain of trivial bundles the restriction of sections to fewer labels takes each frame
section to the frame section of the same vector, and multiples to the multiples by the restricted
functions.

## Main results

* `LanglandsTheory.ChainSections.sectionsRestrict_frameSection`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat

namespace LanglandsTheory.ChainSections

open LanglandsStatement FactorisationOperation LanglandsTheory.DiscSections ChainPoint.Sanity
open HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- Restriction to fewer labels keeps the frame sections of trivial bundles and takes their
multiples to those by the restricted functions, for any group. -/
theorem sectionsRestrict_frameSection {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
    (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)
    {L L' : Set (Label ρ)} {n n' : ChainNode ρ} (hL : L' ⊆ L)
    (h : n.around L ≤ n'.around L')
    (r : PuncturedDiscData.functionsFunctor.obj
      ((trivialPoint (G := hopfGroup k H) ρ x hx).discOn L))
    (v : adjointComodule k H) :
    (trivialPoint (G := hopfGroup k H) ρ x hx).sectionsRestrict (n := n) (n' := n') hL h
        (r • (frameSection (P := trivialTorsor H
          ((trivialPoint (G := hopfGroup k H) ρ x hx).discOn L)) (snd _ _) act_snd_trivialTorsor v :
          (trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L n)) =
      (PuncturedDiscData.functionsFunctor.map
          ((trivialPoint (G := hopfGroup k H) ρ x hx).discOnHom hL)).hom r •
        (frameSection (P := trivialTorsor H
          ((trivialPoint (G := hopfGroup k H) ρ x hx).discOn L')) (snd _ _) act_snd_trivialTorsor v :
          (trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L' n') := by
  refine ((DiscSections.pullback _
    ((trivialPoint (G := hopfGroup k H) ρ x hx).restrict h)).map_smulₛₗ r _).trans
      (congrArg (_ • ·) (pullback_frameSection _ _
        ((trivialPoint (G := hopfGroup k H) ρ x hx).restrict h) _ ?_ v))
  exact lift_snd _ _

end LanglandsTheory.ChainSections
