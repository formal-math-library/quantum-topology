import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantIsogenies

/-!
# Constant `ℓ`-adic sheaves on the closures of the strata

The entries of the matrices of some crossings of a closed braid vanish on the closure of a stratum.

## Main definitions

* `WebsterWilliamson.Adic.stratumSheaf k F u S`: the constant sheaf of rank one on the closure of a
  stratum, as a complex.

## Main results

* `WebsterWilliamson.Adic.not_isZero_stratumSheaf`: it is not zero.
* `WebsterWilliamson.Adic.hasLattice_stratumSheaf`: the lattices in its shifts.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  {V : ModuleSystem S F E}

private theorem nsmul_id_obj_eq_zero {m : ℕ} (h : m • 𝟙 V = 0) : m • 𝟙 V.obj = 0 :=
  congr(($h).hom)

private theorem nsmul_id_eq_zero_of_system_iso {X : WeilSystem S F (IntegerRing E)}
    {Y : Charts.WeilSheaf S F (IntegerRing E)} (e : X ≅ (toSystem S F (IntegerRing E)).obj Y)
    {m : ℕ} (h : m • 𝟙 X = 0) : m • 𝟙 Y = 0 :=
  (toSystem S F (IntegerRing E)).map_injective (by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact nsmul_id_eq_zero_of_iso (G := 𝟭 _) e h)

/-- If a number kills an `ℓ`-adic sheaf, then it kills the sheaf on the charts. -/
theorem nsmul_id_eq_zero_of_toSystem {X : Charts.WeilSheaf S F (IntegerRing E)}
    (e : V.obj ≅ (toSystem S F (IntegerRing E)).obj X) {m : ℕ} (h : m • 𝟙 V = 0) : m • 𝟙 X = 0 :=
  nsmul_id_eq_zero_of_system_iso e (nsmul_id_obj_eq_zero h)

/-- The complex of Weil systems of an `ℓ`-adic sheaf on the charts. -/
theorem nonempty_singleFunctor_iso {X : Charts.WeilSheaf S F (IntegerRing E)}
    (e : V.obj ≅ (toSystem S F (IntegerRing E)).obj X) :
    Nonempty ((adicι S F E).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj V) ≅
      (toSystem S F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj X)) :=
  ⟨(singlePlusIso (adicι S F E)).app V ≪≫ (Plus.singleFunctor _ 0).mapIso e ≪≫
    ((singlePlusIso (toSystem S F _)).app X).symm⟩

/-- If the complex of an `ℓ`-adic sheaf vanishes, then a power of `ℓ` kills the sheaf. -/
theorem exists_nsmul_id_eq_zero [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
    {hV : constructibleComplex S F E ((Plus.singleFunctor _ 0).obj V)}
    (h : IsZero ((ofLattice S F E).obj ⟨_, hV⟩)) : ∃ m : ℕ, ℓ ^ m • 𝟙 V = 0 := by
  obtain ⟨m, hm⟩ := ScalarExtension.isZero_iff.1 h
  let e : ((constructibleComplex S F E).ι ⋙ Plus.homologyFunctor _ 0).obj ⟨_, hV⟩ ≅ V :=
    (singleFunctorCompHomologyFunctorIso _ 0).app V
  exact ⟨m, nsmul_id_eq_zero_of_iso e hm⟩

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (u : (IntegerRing E)ˣ) (S : Finset (Fin w.length))

variable (k F) in
/-- The constant `ℓ`-adic sheaf of rank one on the closed substack of the stack of a closed braid
where the entries below the diagonal of the matrices of the crossings in `S` vanish. The Frobenius
automorphism acts by the unit `u`. -/
def stratumSheaf : RationalComplex (braidStack w k) F E :=
  (ofLattice _ F E).obj ⟨_, constructibleComplex_constant u (braidStack.letter w k '' S)⟩

theorem not_isZero_stratumSheaf : ¬ IsZero (stratumSheaf k F u S) := fun h ↦
  have ⟨m, hm⟩ := exists_nsmul_id_eq_zero h
  pow_smul_id_locallyConstantSheaf_ne_zero (k := k) (F := F) (ℓ := ℓ) u S m
    (nsmul_id_eq_zero_of_toSystem (Iso.refl _) hm)

variable {u S} in
/-- A shift of this sheaf has a lattice with a property, if the shift of the `ℓ`-adic sheaf has this
property. -/
theorem hasLattice_stratumSheaf {P : ObjectProperty (Plus (ModuleSystem (braidStack w k) F E))}
    {a : ℤ} (h : P (((Plus.singleFunctor _ 0).obj
      (closedConstant F u (braidStack.letter w k '' S)))⟦a⟧)) :
    HasLattice P ((stratumSheaf k F u S)⟦a⟧) := by
  let L : (constructibleComplex (braidStack w k) F E).FullSubcategory :=
    ⟨_, constructibleComplex_constant u (braidStack.letter w k '' S)⟩
  let A := constructibleComplex (braidStack w k) F E
  let M : A.FullSubcategory := ⟨_, A.le_shift a _ L.property⟩
  let e : L⟦a⟧ ≅ M := ObjectProperty.isoMk _ ((A.ι.commShiftIso a).app L)
  exact ⟨_, ⟨M, h, ⟨Iso.refl _⟩⟩,
    ⟨.ofIso (((ofLattice _ F E).commShiftIso a).symm.app L ≪≫ (ofLattice _ F E).mapIso e)⟩⟩

end WebsterWilliamson.Adic
