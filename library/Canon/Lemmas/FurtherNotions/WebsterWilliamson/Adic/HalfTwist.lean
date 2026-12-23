import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOne
import Canon.StatementNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.StatementNotions.WebsterWilliamson.HalfTwist

/-!
# Half twists of complexes of `ℓ`-adic systems and of Weil systems

The inclusion of the complexes of `ℓ`-adic systems into those of Weil systems commutes with the half
twists.
-/

open CategoryTheory Functor FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k) (d : ℤ)

instance : (halfTwist S F r d).Additive :=
  inferInstanceAs (ScalarExtension.mapKaroubi _ _ _).Additive

instance : (halfTwist S F r d).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs ((ScalarExtension.mapKaroubi _ _ _).Linear _)

instance : (Weil.halfTwist S F r d).Additive :=
  inferInstanceAs (Weil.complexTwist S F _).Additive

instance : (Weil.halfTwist S F r d).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs ((Weil.complexTwist S F _).Linear _)

/-- On a complex with a lattice, the half twist is that of the lattice. -/
def ofLatticeTwistIso : ofLattice S F E ⋙ halfTwist S F r d ≅
    latticeTwist S F r d ⋙ ofLattice S F E :=
  ScalarExtension.ofKaroubiIso _ _

/-- On lattices, the inclusion commutes with the half twists. -/
def latticeTwistIso : latticeTwist S F r d ⋙ toWeilLattice S F E ≅
    toWeilLattice S F E ⋙ Weil.latticeTwist S F (r.1 ^ (-d)) :=
  ((Weil.latticeComplex S F E).fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (constructibleComplex S F E).ι
      (((sheafTwist S F r d).mapDerivedPlusComp (adicι S F E)).symm ≪≫
        (adicι S F E).mapDerivedPlusComp (Weil.unitTwist S F (r.1 ^ (-d)))))

/-- The inclusion commutes with the half twists. -/
def halfTwistIso : halfTwist S F r d ⋙ toWeilRational S F E ≅
    toWeilRational S F E ⋙ Weil.halfTwist S F r d :=
  have i₁ : ofLattice S F E ⋙ halfTwist S F r d ⋙ toWeilRational S F E ≅
      latticeTwist S F r d ⋙ toWeilLattice S F E ⋙ Weil.ofLattice S F E :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (ofLatticeTwistIso S F r d) _ ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (ofLatticeWeilIso S F)
  have i₂ : ofLattice S F E ⋙ toWeilRational S F E ⋙ Weil.halfTwist S F r d ≅
      toWeilLattice S F E ⋙ Weil.latticeTwist S F (r.1 ^ (-d)) ⋙ Weil.ofLattice S F E :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (ofLatticeWeilIso S F) _ ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (Weil.complexTwistIso S F (r.1 ^ (-d)))
  have i₃ := isoWhiskerRight (latticeTwistIso S F r d) (Weil.ofLattice S F E)
  ScalarExtension.karoubiNatIso (i₁ ≪≫ (Functor.associator _ _ _).symm ≪≫ i₃ ≪≫
    Functor.associator _ _ _ ≪≫ i₂.symm)

end WebsterWilliamson.Adic
