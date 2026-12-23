/-
The cells of nets with signs on the top identity.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.SectorSigns
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.NegatedUnit

/-!
# The cells of nets with signs on the top identity

Multiplying the top identity of vertical fusion with the signs of sectors keeps it natural and
monoidal, so the result is again the data of a dicategory object in symmetric monoidal categories.
For the vacuum sector of a net with two summands it is no unitor.

## Main definitions

* `FurtherNotions.ConformalNets.signedTop`: the cells.

## Main results

* `FurtherNotions.ConformalNets.not_isTopUnitMap_signHom`: they contain a map that is no unitor.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc)
open FieldTheoryResults.ConformalNets.SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A signed isomorphism over an identity of upper defects is over it. -/
theorem isEqToHom_upper {X Y : SectorObj} (e : X ≅ Y) (he : IsEqToHom (upperFunctor.map e.hom)) :
    IsEqToHom (upperFunctor.map (e ≪≫ signIso.app Y).hom) := by
  show IsEqToHom (upperFunctor.map (e.hom ≫ signHom Y))
  rwa [Functor.map_comp, upper_signHom, Category.comp_id]

/-- A signed isomorphism over an identity of lower defects is over it. -/
theorem isEqToHom_lower {X Y : SectorObj} (e : X ≅ Y) (he : IsEqToHom (lowerFunctor.map e.hom)) :
    IsEqToHom (lowerFunctor.map (e ≪≫ signIso.app Y).hom) := by
  show IsEqToHom (lowerFunctor.map (e.hom ≫ signHom Y))
  rwa [Functor.map_comp, lower_signHom, Category.comp_id]

/-- **The cells of nets with signs on the top identity.** -/
abbrev signedTop (C : LawfulChoices) : Dicategory.Transformations smc.{1, 0} :=
  { C.transformations with
    topId := fun h => C.op.topIdIso h ≪≫ signIso.app h
    topId_source := fun h => isEqToHom_upper _ (C.op.topIdIso_boundary h).1
    topId_target := fun h => isEqToHom_lower _ (C.op.topIdIso_boundary h).2
    topId_isTwoIso := C.transformations.topId_isTwoIso.trans_app signIso isMonoidal_signIso }

/-- The vacuum sector of a defect with a nonzero algebra is nonzero. -/
theorem nontrivial_vacuum (O : Operations) {A B : FiniteNet} (D : Defect A B)
    [Nontrivial (D.net.alg BiInterval.standard).Elements] :
    Nontrivial (O.vacuum D).sector.space := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.1 h
  have : Subsingleton (O.standard D).space := (O.vacuumIso D).injective.subsingleton
  exact zero_ne_one ((O.standard D).rep_injective (Subsingleton.elim ((O.standard D).rep 0) _))

/-- **A unitor of a nonzero sector with the sign `-1` is no unitor.** -/
theorem not_isTopUnitMap_signHom (O : Operations) {A B : FiniteNet} {D E : Defect A B}
    (H : DefectSector D E) [Nontrivial H.sector.space] (hA : ¬Even (exponent A.net))
    {e : (⟨A, B, D, E, O.vertical (O.vacuum D) H⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩}
    (he : O.IsTopUnit H e) : ¬IsTopUnitMap O H (e.hom ≫ signHom ⟨A, B, D, E, H⟩) := by
  rw [signHom, if_neg hA, comp_negHom, Category.comp_id]
  exact not_isTopUnitMap_negHom O H he

end FurtherNotions.ConformalNets
