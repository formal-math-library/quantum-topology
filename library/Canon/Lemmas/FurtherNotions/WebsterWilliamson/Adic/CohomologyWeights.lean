import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeightTwists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.IntegralSummands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves

/-!
# The weights of a complex and of its cohomology sheaves

The cohomology sheaves of a complex with coefficients in the algebraic closure of the `ℓ`-adic
numbers are sheaves with the same coefficients. The complex has weights at most `v` if and only if
the pointwise weights of its cohomology sheaf in degree `j` are at most `v + j`, for every `j`.

## Main definitions

* `WebsterWilliamson.Adic.RationalSheaf S F E`: the sheaves with coefficients in the algebraic
  closure.
* `WebsterWilliamson.Adic.RationalSheaf.HasPointwiseWeights M U`: the sheaf `M` is mixed with
  pointwise weights in the set `U`.
* `WebsterWilliamson.Adic.cohomologySheaf S F E j`: the cohomology sheaf in degree `j` of a complex.

## Main results

* `WebsterWilliamson.Adic.RationalSheaf.hasPointwiseWeights_iff`: for an `ℓ`-adic sheaf, the weights
  are those of the eigenvalues of the Frobenius automorphisms on its stalks.
* `WebsterWilliamson.Adic.hasWeightLE_iff_cohomologySheaf`: the weights of a complex.
-/

open CategoryTheory Idempotents DerivedCategory FurtherNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack ScalarExtension

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The Weil sheaves with coefficients in the algebraic closure of the `ℓ`-adic numbers: the
idempotent completion of the extension of scalars of the category of `ℓ`-adic Weil sheaves. -/
abbrev RationalSheaf : Type _ :=
  Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (WeilSystem S F (IntegerRing E)))

/-- The sheaf with coefficients in the algebraic closure of an `ℓ`-adic sheaf. -/
abbrev RationalSheaf.of : WeilSystem S F (IntegerRing E) ⥤ RationalSheaf S F E :=
  ScalarExtension.of _ _ _ ⋙ toKaroubi _

variable {S F E}

/-- A sheaf with coefficients in the algebraic closure is mixed with pointwise weights in the set
`U`: it is a direct summand of an `ℓ`-adic sheaf with this property. -/
def RationalSheaf.HasPointwiseWeights (M : RationalSheaf S F E) (U : Set ℤ) : Prop :=
  ∃ V, WebsterWilliamson.HasPointwiseWeights V U ∧ Nonempty (Retract M ((of S F E).obj V))

variable [FiniteDimensional ℚ_[ℓ] E]

/-- The weights of an `ℓ`-adic sheaf do not change if the scalars are extended. -/
theorem RationalSheaf.hasPointwiseWeights_iff {V : WeilSystem S F (IntegerRing E)} {U : Set ℤ}
    (hU : U.Nonempty) : HasPointwiseWeights ((of S F E).obj V) U ↔
      WebsterWilliamson.HasPointwiseWeights V U :=
  ⟨fun ⟨_, hW, ⟨r⟩⟩ ↦ .of_isSummandUpTo (Fact.out : ℓ.Prime).ne_zero (isSummandUpTo_of_retract r) hW
    hU, fun h ↦ ⟨V, h, ⟨.refl _⟩⟩⟩

variable [S.IsAlgebraic] [NeZero (ℓ : k)] (S F E)

/-- The cohomology sheaf in degree `j` of a lattice. -/
abbrev latticeSheaf (j : ℤ) :
    (constructibleComplex S F E).FullSubcategory ⥤ WeilSystem S F (IntegerRing E) :=
  ObjectProperty.ι _ ⋙ Plus.homologyFunctor _ j ⋙ adicι S F E

/-- The cohomology sheaf in degree `j` of a complex. -/
abbrev cohomologySheaf (j : ℤ) : RationalComplex S F E ⥤ RationalSheaf S F E :=
  mapKaroubi (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (latticeSheaf S F E j)

/-- A shift of a complex shifts the degrees of its cohomology sheaves. -/
def latticeSheafShiftIso (j : ℤ) :
    shiftFunctor _ (-1 : ℤ) ⋙ latticeSheaf S F E j ≅ latticeSheaf S F E (-1 + j) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((constructibleComplex S F E).ι.commShiftIso (-1 : ℤ)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (homologyShiftIso _ (-1) j) (adicι S F E))

variable {S F E} {K : RationalComplex S F E} {v : ℤ}

/-- A complex has weights at most `v` if and only if the pointwise weights of its cohomology sheaf
in degree `j` are at most `v + j`, for every `j`. -/
theorem hasWeightLE_iff_cohomologySheaf : HasWeightLE v K ↔
    ∀ j, ((cohomologySheaf S F E j).obj K).HasPointwiseWeights (Set.Iic (v + j)) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 h
    exact ⟨_, hX j, ⟨(r.map _).trans (.ofIso ((ofKaroubiIso (R := IntegerRing E) _
      (latticeSheaf S F E j)).app X))⟩⟩
  · obtain ⟨L, ⟨r⟩, hL⟩ := exists_lattice (latticeSheaf S F E) (latticeSheafShiftIso S F E)
      (P := fun j V ↦ WebsterWilliamson.HasPointwiseWeights V (Set.Iic (v + j)))
      (fun _ _ _ hV hW ↦
        (HasFiniteFiltration (hasPureWeight S F (IntegerRing E) _)).prop_biprod hV hW)
      (fun _ _ hV ↦ hV.mono (Set.Iic_subset_Iic.2 (by lia))) K h
    exact hasLattice_iff.2 ⟨L, fun j ↦ (RationalSheaf.hasPointwiseWeights_iff Set.nonempty_Iic).1
      (hL j), ⟨r⟩⟩

end WebsterWilliamson.Adic
