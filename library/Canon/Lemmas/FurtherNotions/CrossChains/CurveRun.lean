import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsSpectral.HK.CrossRestriction
import Canon.Lemmas.LanglandsStatement.HeckePointCrossing

/-!
# One step at a point of a curve

A bundle on a smooth projective curve over an algebra has a chain with one step at a point, and this
step is seen on the disc at the point.

## Main result

* `FurtherNotions.CrossChains.exists_run`: chains over any algebra with a point of the curve.
-/

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory.ColourChains (constantChain)
open LanglandsSpectral.CrossChain (toRestrict)

namespace FurtherNotions.CrossChains

/-- A bundle and a point on a curve over an algebra give a map of chains over it with a run. -/
theorem exists_run {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X) (P : SchemeTorsor G (X ⊗ testScheme R)) :
    ∃ (A : GlobalChain.{u, w} X G) (B : ColourChain.{u, w} X G) (_ : CrossChain A B)
      (_ : RootSet B.chain.operation), Nonempty (R ≃+* A.algebra) ∧
        Nonempty (R ≃+* B.chain.algebra) :=
  ⟨_, _, toRestrict (constantChain GlobalCutFixtures.oneStep (fun _ => x) P)
    HeckePointCrossing.part (𝟙 R), HeckePointCrossing.run, ⟨.refl _⟩, ⟨.refl _⟩⟩

end FurtherNotions.CrossChains
