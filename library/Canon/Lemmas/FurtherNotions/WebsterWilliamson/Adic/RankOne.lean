import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneSystem
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistSystem

/-!
# Constant `ℓ`-adic sheaves of rank one

## Main definitions

* `WebsterWilliamson.Adic.rankOneSheaf S F u`: the constant `ℓ`-adic sheaf of rank one on which
  the geometric Frobenius automorphism acts by the unit `u`, as a complex.
* `WebsterWilliamson.Adic.toWeilRankOneIso`: the comparison with Weil systems.

## Main results

* `WebsterWilliamson.Adic.nonempty_twist_rankOneSheaf_iso`: the twists of these sheaves.
-/

open CategoryTheory DerivedCategory Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson
  StatementNotions.WebsterWilliamson

noncomputable section

/-- On a complex with a lattice, the inclusion into the complexes of Weil systems is that of the
lattice. -/
def FurtherNotions.WebsterWilliamson.ofLatticeWeilIso {k : Type} [Field k] [Fintype k]
    (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] :
    Adic.ofLattice S F E ⋙ toWeilRational S F E ≅ toWeilLattice S F E ⋙ Weil.ofLattice S F E :=
  ScalarExtension.ofKaroubiIso _ (toWeilComplex S F E)

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (u : (IntegerRing E)ˣ)
  [FiniteDimensional ℚ_[ℓ] E] [S.IsAlgebraic] [NeZero (ℓ : k)]

/-- The constant `ℓ`-adic sheaf of rank one in degree zero on which the geometric Frobenius
automorphism acts by the unit `u`. -/
def rankOneSheaf : RationalComplex S F E :=
  (ofLattice S F E).obj ⟨_, constructibleComplex_rankOneSystem S F u⟩

/-- The constant sheaf of rank one, as a Weil sheaf. -/
def toWeilRankOneIso :
    (toWeilRational S F E).obj (rankOneSheaf S F u) ≅ Weil.rankOneSheaf S F u :=
  (ofLatticeWeilIso S F).app _ ≪≫ (Weil.ofLattice S F E).mapIso
    (ObjectProperty.isoMk _ ((singlePlusIso (adicι S F E)).app (rankOneSystem S F u)))

variable {S F u} in
/-- If a functor of `ℓ`-adic systems multiplies the isomorphism `F_q^*` by a unit `v`, then it takes
constant sheaves of rank one to such sheaves. -/
theorem nonempty_twist_rankOneSheaf_iso {v u' : (IntegerRing E)ˣ} (h : v * u = u')
    {G : ModuleSystem S F E ⥤ ModuleSystem S F E} [G.Additive] [Limits.PreservesFiniteLimits G]
    [Limits.PreservesFiniteColimits G]
    (hG : G ⋙ adicι S F E = adicι S F E ⋙ Weil.unitTwist S F v)
    {T : (constructibleComplex S F E).FullSubcategory ⥤
      (constructibleComplex S F E).FullSubcategory} [T.Additive] [T.Linear (IntegerRing E)]
    (hT : T ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ G.mapDerivedPlus)
    {H : RationalComplex S F E ⥤ RationalComplex S F E}
    (hH : H = ScalarExtension.mapKaroubi _ _ T) :
    Nonempty (H.obj (rankOneSheaf S F u) ≅ rankOneSheaf S F u') := by
  subst hH
  have i : G.obj (rankOneSystem S F u) ≅ rankOneSystem S F u' :=
    (adicι S F E).preimageIso (eqToIso (Functor.congr_obj hG _) ≪≫
      Weil.constantSystemTwistIso S F _ h)
  have j : (T.obj ⟨_, constructibleComplex_rankOneSystem S F u⟩).obj ≅
      (Plus.singleFunctor _ 0).obj (rankOneSystem S F u') :=
    eqToIso (Functor.congr_obj hT ⟨_, constructibleComplex_rankOneSystem S F u⟩) ≪≫
      (singlePlusIso G).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso i
  exact ⟨(ScalarExtension.ofKaroubiIso (AlgebraicClosure ℚ_[ℓ]) T).app
    ⟨_, constructibleComplex_rankOneSystem S F u⟩ ≪≫
      (ofLattice S F E).mapIso (ObjectProperty.isoMk _ j)⟩

end WebsterWilliamson.Adic
