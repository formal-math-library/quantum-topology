import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Isogenies
import Canon.StatementNotions.WebsterWilliamson.Adic.HalfTwist

/-!
# Half twists are equivalences

The half twists by `d` and by `-d` are inverse to each other. So the half twists of complexes and the
functors `⟨d⟩` are equivalences.

## Main definitions

* `WebsterWilliamson.Adic.sheafTwistNegIso`: the inverse of a half twist.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

/-- Endofunctors that preserve a property and are inverse to each other are inverse to each other on
the full subcategory. -/
def liftCompIso {C : Type*} [Category* C] {P : ObjectProperty C} {G G' : C ⥤ C} (e : G ⋙ G' ≅ 𝟭 C)
    (h : ∀ X, P ((P.ι ⋙ G).obj X)) (h' : ∀ X, P ((P.ι ⋙ G').obj X)) :
    P.lift _ h ⋙ P.lift _ h' ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ P.isoMk (e.app X.obj)) fun f ↦
    ObjectProperty.hom_ext _ (e.hom.naturality f.hom)

section

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (r : SquareRoot E k) (d : ℤ)

/-- The half twists by `d` and by `-d` are inverse to each other. -/
def sheafTwistNegIso : sheafTwist S F r d ⋙ sheafTwist S F r (-d) ≅ 𝟭 _ :=
  liftCompIso (Weil.unitTwistComp S F (w := 1) (by simp) ≪≫ Weil.unitTwistOne S F) _ _

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k) (d : ℤ)

instance : (latticeTwist S F r d).IsEquivalence := by
  have : (constructibleComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  refine ObjectProperty.isEquivalence_lift (sheafTwist S F r d).mapDerivedPlus (le_antisymm
    (fun K hK ↦ ?_) fun K hK ↦ constructibleComplex_sheafTwist S F r d ⟨K, hK⟩) _
  let e := ((sheafTwist S F r d).mapDerivedPlusComp (sheafTwist S F r (-d))).symm ≪≫
    NatIso.mapDerivedPlus (sheafTwistNegIso S F r d) ≪≫ Functor.mapDerivedPlusId _
  exact (constructibleComplex S F E).prop_of_iso (e.app K)
    (constructibleComplex_sheafTwist S F r (-d) ⟨_, hK⟩)

instance : (halfTwist S F r d).IsEquivalence :=
  inferInstanceAs (ScalarExtension.mapKaroubi _ _ _).IsEquivalence

instance : (twistShift S F r d).IsEquivalence :=
  inferInstanceAs (halfTwist S F r d ⋙ shiftFunctor _ d).IsEquivalence

end WebsterWilliamson.Adic
