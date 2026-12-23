import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Perverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Summands

/-!
# Perverse complexes and their lattices

A complex with a lattice is perverse if and only if the lattice has the degrees of a perverse
complex, up to torsion. So these degrees do not depend on the lattice. The complex on a quotient is
perverse if and only if the complex on the variety is.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_ofLattice_iff`,
  `FurtherNotions.WebsterWilliamson.isPerverse_ofLattice_iff_isZero`: the lattices.
* `FurtherNotions.WebsterWilliamson.isPerverse_forget_ofLattice_iff`: the complex on the variety.
-/

open CategoryTheory DerivedCategory Idempotents Limits WebsterWilliamson QuotientStack

noncomputable section

namespace WebsterWilliamson

/-- An object is torsion if it is a direct summand of a torsion object up to a power of `ℓ`. -/
theorem IsTorsion.of_isSummandUpTo {C : Type*} [Category* C] [Preadditive C] {X Y : C} {ℓ : ℕ}
    (hY : IsTorsion ℓ Y) (h : IsSummandUpTo ℓ X Y) : IsTorsion ℓ X := by
  obtain ⟨n, hn⟩ := hY
  obtain ⟨m, hm⟩ := h (nsmulAddMonoidHom (ℓ ^ n) : (X ⟶ X) →+ (X ⟶ X)).ker fun f g ↦ by
    change ℓ ^ n • (f ≫ g) = 0
    rw [← Category.id_comp g, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, hn,
      zero_comp, comp_zero]
  exact ⟨n + m, by rw [pow_add, mul_smul]; exact hm⟩

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k]

/-- The degrees of a perverse complex, for a direct summand up to a power of `ℓ`. -/
theorem HasPerverseDegrees.of_isSummandUpTo {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ} {X Y : Plus (WeilSystem S F R)}
    (hY : HasPerverseDegrees ℓ Y) (h : IsSummandUpTo ℓ X Y) : HasPerverseDegrees ℓ X := by
  have (U : OpenPart S) (b : Bool) : (Weil.closedPart F R U b).Additive := by
    cases b <;> exact inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive
  exact fun U d hU hd ↦ (hY U d hU hd).imp fun V hV ↦ ⟨hV.1,
    fun j hj ↦ (hV.2.1 j hj).of_isSummandUpTo (h.map _),
    fun j hj ↦ (hV.2.2 j hj).of_isSummandUpTo (h.map _)⟩

variable {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {L : (Adic.constructibleComplex S F E).FullSubcategory}

/-- A complex with a lattice is perverse if and only if the lattice has the degrees of a perverse
complex on the variety. -/
theorem isPerverse_ofLattice_iff : Adic.IsPerverse ((Adic.ofLattice S F E).obj L) ↔
    HasPerverseDegrees ℓ
      ((adicι _ F E).mapDerivedPlus.obj ((Adic.forgetGroup S F E).obj L).obj) := by
  rw [hasPerverseDegrees_forgetGroup_iff]
  refine ⟨fun h ↦ ?_, isPerverse_ofLattice⟩
  rw [isPerverse_eq] at h
  obtain ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ := h
  exact HasPerverseDegrees.of_isSummandUpTo hX ((ScalarExtension.isSummandUpTo_of_retract
    (r.trans (.ofIso e.symm))).map (ObjectProperty.ι _ ⋙ (adicι S F E).mapDerivedPlus ⋙
      (Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E)).mapDerivedPlus))

/-- A complex `L` with a lattice is perverse if and only if every irreducible closed subvariety, of
dimension `d` and with the inclusion `i`, has a nonempty open part where the cohomology sheaves of
`i^* For L` with coefficients in the algebraic closure vanish in the degrees above `-d`, and those
of `i^! For L` vanish in the degrees below `-d`. -/
theorem isPerverse_ofLattice_iff_isZero : Adic.IsPerverse ((Adic.ofLattice S F E).obj L) ↔
    ∀ (U : OpenPart S.spaceStack) (d : ℕ), Adic.IsIrreducibleComplement U →
      Adic.IsComplementDim U d → ∃ V : OpenPart S.spaceStack, ¬ V.1 ≤ U.1 ∧
        (∀ j > -(d : ℤ), IsZero ((ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ ⋙
          toKaroubi _).obj ((Adic.closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙
            Adic.closedImage F E U ⋙ Adic.restriction F E V).obj
              ((Adic.forgetGroup S F E).obj L).obj))) ∧
        ∀ j < -(d : ℤ), IsZero ((ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ ⋙
          toKaroubi _).obj ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙
            Adic.closedImage F E U ⋙ Adic.restriction F E V).obj
              ((Adic.forgetGroup S F E).obj L).obj)) :=
  isPerverse_ofLattice_iff.trans (hasPerverseDegrees_adicι_iff.trans (forall₄_congr fun _ _ _ _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr
      (forall₂_congr fun _ _ ↦ ScalarExtension.isZero_iff.symm)
      (forall₂_congr fun _ _ ↦ ScalarExtension.isZero_iff.symm)))

/-- A complex with a lattice on the quotient of a variety is perverse if and only if the complex on
the variety is. -/
theorem isPerverse_forget_ofLattice_iff :
    Adic.IsPerverse ((complexInverseImage F S.isSmooth_fromSpace E).obj
        ((Adic.ofLattice S F E).obj L)) ↔ Adic.IsPerverse ((Adic.ofLattice S F E).obj L) := by
  let G := Weil.inverseImage F S.spaceStack.isSmooth_fromSpace (IntegerRing E)
  let e : adicInverseImage F S.isSmooth_fromSpace E ⋙ adicι _ F E ≅
    adicι S F E ⋙ Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E) := .refl _
  obtain ⟨i⟩ := nonempty_mapDerivedPlus_inverseImage_comp_iso (F := F) (R := IntegerRing E)
    S.spaceStack.isSmooth_fromSpace S.isSmooth_fromSpace S.isSmooth_fromSpace
      (Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl) ((adicι S F E).mapDerivedPlus.obj L.obj)
  refine (Adic.IsPerverse.prop_iff_of_iso
    ((ofLatticeInverseImageIso F S.isSmooth_fromSpace E).app L)).trans ?_
  refine isPerverse_ofLattice_iff.trans (.trans ?_ isPerverse_ofLattice_iff.symm)
  refine hasPerverseDegrees_forgetGroup_iff.trans
    (.trans ?_ hasPerverseDegrees_forgetGroup_iff.symm)
  exact (HasPerverseDegrees ℓ).prop_iff_of_iso
    (G.mapDerivedPlus.mapIso ((derivedSquare e).app L.obj) ≪≫ i)

/-- The complex on the variety is perverse, if the complex on the quotient is. -/
theorem isPerverse_forget {K : Adic.RationalComplex S F E} (h : Adic.IsPerverse K) :
    Adic.IsPerverse ((complexInverseImage F S.isSmooth_fromSpace E).obj K) := by
  obtain ⟨X, ⟨L, hL, e⟩, ⟨r⟩⟩ := h
  have hX : Adic.IsPerverse ((Adic.ofLattice S F E).obj L) :=
    ObjectProperty.le_retractClosure _ _ ⟨L, hL, ⟨.refl _⟩⟩
  exact (ObjectProperty.retractClosure _).prop_of_retract ((r.trans (.ofIso e.some.symm)).map _)
    (isPerverse_forget_ofLattice_iff.2 hX)

end FurtherNotions.WebsterWilliamson
