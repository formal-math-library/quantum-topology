import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ContravariantExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VerdierShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RationalWeights

/-!
# The weights of the Verdier dual, with coefficients in the algebraic closure

The Verdier dual on a chart extends to the complexes with coefficients in the algebraic closure of
the `ℓ`-adic numbers. A complex has weights at least `v` if and only if the cohomology sheaf in
degree `j` of its dual on every chart has a finite filtration, whose quotients are pointwise pure
with weights at most `-v + j`. No lattice has to be chosen.

## Main definitions

* `WebsterWilliamson.Adic.dualSheaf F E hx j`: the cohomology sheaf in degree `j` of the Verdier dual
  on the chart `x`.

## Main results

* `WebsterWilliamson.Adic.hasWeightGE_iff_hasFiniteFiltration`: the lower bounds for the weights.
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack ScalarExtension

attribute [local instance] linearOpposite

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {U : Set ℤ}
  (hU : U.Nonempty)

include hU

theorem hasFiniteFiltration_of_hasPointwiseWeights {V : WeilSystem S F (IntegerRing E)}
    (h : HasPointwiseWeights V U) :
    HasFiniteFiltration (IsPureIn U) ((RationalSheaf.of S F E).obj V) :=
  (hasPointwiseWeights_iff_large hU).1 h

/-- A sheaf with a finite filtration with pure quotients is a direct summand of an `ℓ`-adic sheaf
with the same weights. -/
theorem exists_retract_of_hasFiniteFiltration {M : RationalSheaf S F E}
    (h : HasFiniteFiltration (IsPureIn U) M) :
    ∃ V, HasPointwiseWeights V U ∧ Nonempty (Retract M ((RationalSheaf.of S F E).obj V)) :=
  (RationalSheaf.hasPointwiseWeights_iff_hasFiniteFiltration hU).2 h

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)
  (j : ℤ)

instance : (chartImage F E hx).Linear (IntegerRing E) where

instance : (verdierDual F E hx j).Additive :=
  inferInstanceAs (_ ⋙ (extSystem (affineStack k B) F E j).flip.obj _).Additive

instance : (verdierDual F E hx j).rightOp.Linear (IntegerRing E) where
  map_smul f r := congrArg Quiver.Hom.op <| (congrArg ((extSystem (affineStack k B) F E j).flip.obj
    ((Plus.singleFunctor _ 0).obj (constantSheaf (affineStack k B) F E))).map
      (congrArg Quiver.Hom.op ((chartImage F E hx).rightDerivedFunctorPlus.map_smul r f))).trans
        (extSystem_map_smul r _)

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The cohomology sheaf in degree `j` of the Verdier dual of a lattice on the chart `x`. -/
abbrev latticeDual : (constructibleComplex S F E).FullSubcategory ⥤
    (WeilSystem (affineStack k B) F (IntegerRing E))ᵒᵖ :=
  ObjectProperty.ι _ ⋙ (verdierDual F E hx j).rightOp

/-- The cohomology sheaf in degree `j` of the Verdier dual of a complex on the chart `x`. -/
abbrev dualSheaf : RationalComplex S F E ⥤ (RationalSheaf (affineStack k B) F E)ᵒᵖ :=
  mapKaroubiOp (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (latticeDual F E hx j)

/-- The Verdier dual of a complex that has a lattice is that of the lattice. -/
def dualSheafIso : ofLattice S F E ⋙ dualSheaf F E hx j ≅
    latticeDual F E hx j ⋙ (RationalSheaf.of (affineStack k B) F E).op :=
  ofKaroubiOpIso (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (latticeDual F E hx j)

variable {F E}

/-- A shift of a lattice shifts the degrees of its Verdier dual. -/
theorem nonempty_shift_latticeDual_iso :
    Nonempty (shiftFunctor _ (1 : ℤ) ⋙ latticeDual F E hx j ≅ latticeDual F E hx (j - 1)) := by
  obtain ⟨i⟩ := nonempty_shift_verdierDual_iso (F := F) (E := E) hx (sub_add_cancel j 1)
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((constructibleComplex S F E).ι.commShiftIso (1 : ℤ)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (NatIso.ofComponents (fun X ↦ (i.app (op X)).op.symm) fun g ↦
          congrArg Quiver.Hom.op (i.inv.naturality g.op).symm)⟩

/-- A complex is a direct summand of one with a lattice, whose Verdier dual has the weights of that
of the complex. -/
theorem exists_lattice_dualSheaf (v : ℤ) (K : Karoubi (ScalarExtension (IntegerRing E)
      (AlgebraicClosure ℚ_[ℓ]) (constructibleComplex S F E).FullSubcategory)) :
    ∃ L, Nonempty (Retract K ((of _ _ _ ⋙ toKaroubi _).obj L)) ∧
      ∀ {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)}
        (hx : IsSmooth x), (∀ j, HasFiniteFiltration (IsPureIn (Set.Iic (-v + j)))
          ((mapKaroubiOp (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
            (latticeDual F E hx j)).obj K).unop) →
          ∀ j, HasPointwiseWeights ((verdierDual F E hx j).obj (op L.obj)) (Set.Iic (-v + j)) := by
  obtain ⟨L, r, hL⟩ := exists_common_lattice_op.{1, 1} K
  refine ⟨L, r, fun {B} _ _ {I x} hx h j ↦ ?_⟩
  obtain ⟨V, hV, s⟩ := exists_retract_of_hasFiniteFiltration Set.nonempty_Iic (h j)
  obtain ⟨W, hW, t⟩ := exists_retract_of_hasFiniteFiltration Set.nonempty_Iic (h (j - 1))
  obtain ⟨i⟩ := nonempty_shift_latticeDual_iso (F := F) (E := E) hx j
  let P := HasFiniteFiltration (hasPureWeight (affineStack k B) F (IntegerRing E)
    (Set.Iic (-v + j)))
  replace hL := hL (D := WeilSystem (affineStack k B) F (IntegerRing E)) _ _ i (P := P)
  obtain ⟨Y, hY, ⟨u⟩⟩ := hL (fun _ _ hV hW ↦ P.prop_biprod hV hW) hV
    (hW.mono (Set.Iic_subset_Iic.2 (by lia))) s t
  have h' : IsSummandUpTo ℓ ((latticeDual F E hx j).obj L).unop Y := fun N hN ↦
    isSummandUpTo_of_retract u (N.comap (unopHom _ _)) fun f g ↦ hN g.unop f.unop
  exact .of_isSummandUpTo (Fact.out : ℓ.Prime).ne_zero h' hY Set.nonempty_Iic

/-- A complex has weights at least `v` if and only if the cohomology sheaf in degree `j` of its
Verdier dual on every chart has a finite filtration, whose quotients are pointwise pure with weights
at most `-v + j`. -/
theorem hasWeightGE_iff_hasFiniteFiltration {K : RationalComplex S F E} {v : ℤ} :
    HasWeightGE v K ↔ ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
      (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
        HasFiniteFiltration (IsPureIn (Set.Iic (-v + j))) ((dualSheaf F E hx j).obj K).unop := by
  refine ⟨fun h B _ _ _ I x hx j ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨L, hL, ⟨r⟩⟩ := hasLattice_iff.1 (hasWeightGE_iff.1 h)
    let s := (r.map (dualSheaf F E hx j)).trans (.ofIso
      (eqToIso (Functor.comp_obj (ofLattice S F E) (dualSheaf F E hx j) L).symm ≪≫
        (dualSheafIso F E hx j).app L))
    have : Mono s.r.unop := (SplitMono.mk s.i.unop congr($(s.retract).unop)).mono
    exact (HasFiniteFiltration _).prop_of_mono s.r.unop
      (hasFiniteFiltration_of_hasPointwiseWeights Set.nonempty_Iic (hL B I x hx j))
  · obtain ⟨L, ⟨r⟩, hL⟩ := exists_lattice_dualSheaf v K
    exact hasWeightGE_iff.2 (hasLattice_iff.2 ⟨L, fun B _ _ _ I x hx j ↦ hL hx (h B I x hx) j, ⟨r⟩⟩)

end WebsterWilliamson.Adic
