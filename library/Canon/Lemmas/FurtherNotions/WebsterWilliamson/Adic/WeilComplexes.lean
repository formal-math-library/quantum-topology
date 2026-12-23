import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AdicExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.GeneratedFullness
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.RationalSystem

/-!
# Complexes of `ℓ`-adic systems and complexes of Weil systems

A constructible complex of `ℓ`-adic systems is a constructible complex of Weil systems. With
coefficients in the algebraic closure of the `ℓ`-adic numbers, both have the same maps.

## Main definitions

* `FurtherNotions.WebsterWilliamson.toWeilLattice S F E`: the functor of the complexes.
* `FurtherNotions.WebsterWilliamson.toWeilComplex S F E`: the same in the derived category of Weil
  sheaves.
* `FurtherNotions.WebsterWilliamson.toWeilRational S F E`: the same with coefficients in the algebraic
  closure.

## Main results

* `FurtherNotions.WebsterWilliamson.full_toWeilRational`,
  `FurtherNotions.WebsterWilliamson.faithful_toWeilRational`: the maps.
-/

open CategoryTheory Abelian DerivedCategory Limits WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The inclusion of the `ℓ`-adic systems into the Weil systems. -/
abbrev adicι : Adic.ModuleSystem S F E ⥤ WeilSystem S F (IntegerRing E) := ObjectProperty.ι _

theorem isTorsionBijective_mapDerivedPlus_adicι {V W : Adic.ModuleSystem S F E}
    (hW : Weil.IsConstructible ℓ W.obj.obj.a) (n : ℤ) :
    IsTorsionBijective (adicι S F E).mapDerivedPlus ℓ ((Plus.singleFunctor _ 0).obj V)
      (((Plus.singleFunctor _ 0).obj W)⟦n⟧) := by
  have : HasExt.{1} (WeilSystem S F (IntegerRing E)) := hasExt_of_enoughInjectives _
  have : HasExt.{1} (Adic.ModuleSystem S F E) := hasExt_of_enoughInjectives _
  exact isTorsionBijective_mapDerivedPlus (isExtBijective_of_isConstructible (fun _ ↦
    ⟨fun ⟨X, ⟨e⟩⟩ ↦ ObjectProperty.prop_of_iso _ e X.property, fun h ↦ ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩⟩)
      (fun x hx ↦ (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans hx)).resolve_left
        (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) V hW) n

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The constructible `ℓ`-adic sheaves without torsion, as complexes. -/
abbrev adicSheaves : ObjectProperty (Plus (Adic.ModuleSystem S F E)) :=
  ObjectProperty.map (fun V : Adic.ModuleSystem S F E ↦
    Weil.IsConstructible ℓ V.obj.obj.a ∧ Adic.IsTorsionFree V) (Plus.singleFunctor _ 0)

instance : (Adic.constructibleComplex S F E).IsStableUnderRetracts :=
  inferInstanceAs (adicSheaves S F E).triangEnvelope.IsStableUnderRetracts

theorem latticeComplex_mapDerivedPlus (X : (Adic.constructibleComplex S F E).FullSubcategory) :
    Weil.latticeComplex S F E ((adicι S F E).mapDerivedPlus.obj X.obj) := by
  have : ((Weil.latticeComplex S F E).inverseImage
      (adicι S F E).mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (Weil.latticeComplex S F E).prop_of_retract (r.map _) h⟩
  have key : adicSheaves S F E ≤
      (Weil.latticeComplex S F E).inverseImage (adicι S F E).mapDerivedPlus := by
    rintro K ⟨V, hV, ⟨e⟩⟩
    exact (Weil.latticeComplex S F E).prop_of_iso
      (((_root_.StatementNotions.WebsterWilliamson.singlePlusIso (adicι S F E)).app V).symm ≪≫
        (adicι S F E).mapDerivedPlus.mapIso e)
      (ObjectProperty.le_triangEnvelope _ _ ⟨V.obj, hV.1, ⟨Iso.refl _⟩⟩)
  exact (ObjectProperty.triangEnvelope_le_iff _).2 key _ X.property

/-- The lattice of Weil systems of a constructible complex of `ℓ`-adic systems. -/
def toWeilLattice : (Adic.constructibleComplex S F E).FullSubcategory ⥤
    (Weil.latticeComplex S F E).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (adicι S F E).mapDerivedPlus)
    (latticeComplex_mapDerivedPlus S F E)

instance : (toWeilLattice S F E).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

instance : (toWeilLattice S F E).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

instance : (toWeilLattice S F E).Linear (IntegerRing E) where
  map_smul f r := ObjectProperty.hom_ext _ ((adicι S F E).mapDerivedPlus.map_smul r f.hom)

theorem isTorsionBijective_toWeilLattice {X Y : (Adic.constructibleComplex S F E).FullSubcategory}
    (hX : adicSheaves S F E X.obj) (hY : adicSheaves S F E Y.obj) (n : ℤ) :
    IsTorsionBijective (toWeilLattice S F E) ℓ X (Y⟦n⟧) := by
  obtain ⟨V, hV, ⟨e⟩⟩ := hX
  obtain ⟨W, hW, ⟨e'⟩⟩ := hY
  have h := (isTorsionBijective_mapDerivedPlus_adicι S F E (V := V) hW.1 n).of_iso e
    ((shiftFunctor _ n).mapIso e' ≪≫ ((ObjectProperty.ι _).commShiftIso n).symm.app Y)
  exact ((IsTorsionBijective.comp_left (G := (Adic.constructibleComplex S F E).ι)
    (Y := Y⟦n⟧) h).of_natIso (ObjectProperty.liftCompιIso _ _ _).symm).of_comp_right

theorem isTorsionBijective_constructibleOfLattice
    (X Y : (Weil.latticeComplex S F E).FullSubcategory) :
    IsTorsionBijective (Weil.constructibleOfLattice S F E) ℓ X Y := by
  have h ⦃N⦄ (f : X.obj ⟶ N) (hN : cohomologyProperty (nullSystem S F _) N) :
    ∃ m : ℕ, ℓ ^ m • f = 0 := exists_smul_eq_zero_of_nullSystem X.property f hN
  refine ⟨fun hf ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_smul_eq_zero_of_map_eq_zero (AdicComplex.of S F _) h congr(($hf).hom)
    exact ⟨m, ObjectProperty.hom_ext _ hm⟩
  · obtain ⟨m, f, hf⟩ := exists_map_eq_smul (AdicComplex.of S F _) h g.hom
    exact ⟨m, ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩

/-- The complex of Weil systems of a constructible complex of `ℓ`-adic systems. -/
def toWeilComplex : (Adic.constructibleComplex S F E).FullSubcategory ⥤
    (Weil.constructibleComplex S F E).FullSubcategory :=
  toWeilLattice S F E ⋙ Weil.constructibleOfLattice S F E

instance : (toWeilComplex S F E).CommShift ℤ := inferInstanceAs ((_ ⋙ _).CommShift ℤ)

instance : (toWeilComplex S F E).IsTriangulated := inferInstanceAs (_ ⋙ _).IsTriangulated

instance : (toWeilComplex S F E).Additive := inferInstanceAs (_ ⋙ _).Additive

instance : (toWeilComplex S F E).Linear (IntegerRing E) :=
  inferInstanceAs ((toWeilLattice S F E ⋙ Weil.constructibleOfLattice S F E).Linear _)

theorem isTorsionBijective_toWeilComplex {X Y : (Adic.constructibleComplex S F E).FullSubcategory}
    (hX : adicSheaves S F E X.obj) (hY : adicSheaves S F E Y.obj) (n : ℤ) :
    IsTorsionBijective (toWeilComplex S F E) ℓ X (Y⟦n⟧) :=
  (isTorsionBijective_toWeilLattice S F E hX hY n).comp
    (isTorsionBijective_constructibleOfLattice S F E _ _)

/-- A complex of `ℓ`-adic systems as a complex of Weil systems, with coefficients in the algebraic
closure of the `ℓ`-adic numbers. -/
abbrev toWeilRational : Adic.RationalComplex S F E ⥤ Weil.RationalComplex S F E :=
  ScalarExtension.mapKaroubi (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (toWeilComplex S F E)

theorem full_and_faithful_toWeilRational :
    (toWeilRational S F E).Full ∧ (toWeilRational S F E).Faithful :=
  full_and_faithful_mapKaroubi (toWeilComplex S F E) (Fact.out : ℓ.Prime).ne_zero
    (P := (adicSheaves S F E).inverseImage (ObjectProperty.ι _))
    (fun Q _ _ hQ X ↦ prop_of_le_triangEnvelope (G := adicSheaves S F E)
      (P := Adic.constructibleComplex S F E) (ObjectProperty.le_triangEnvelope _) le_rfl Q
        (fun _ hX ↦ hQ _ hX) X)
        (isTorsionBijective_toWeilComplex S F E)

instance full_toWeilRational : (toWeilRational S F E).Full :=
  (full_and_faithful_toWeilRational S F E).1

instance faithful_toWeilRational : (toWeilRational S F E).Faithful :=
  (full_and_faithful_toWeilRational S F E).2

end FurtherNotions.WebsterWilliamson
