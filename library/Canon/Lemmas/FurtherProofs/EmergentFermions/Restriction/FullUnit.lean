/-
1-morphisms between extended half-braided objects commute with the trivialisations at the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitTrivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.FullHoms

/-!
# Trivialisations at the unit, among all 1-morphisms

Let half-braided objects among the marked objects of a restriction extend to all 1-morphisms between
marked objects, so that the trivialisations at two marks of the unit are joined. Then these multiply
as the unit does, and every 1-morphism of the centre between the extended objects commutes with
them.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Restriction.fullUnitMul`: the product of the unit with itself.
* `FurtherProofs.EmergentFermions.Restriction.multiply_fullIso_unit`
* `FurtherProofs.EmergentFermions.Restriction.squareComm_evenHom_unit`
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {U : CentreUnit MC} {X X' : HalfBraided R.monoidal}
  {q : (MarkedBraiding.ofHalfBraiding X.braiding).Extension}
  {q' : (MarkedBraiding.ofHalfBraiding X'.braiding).Extension}

set_option backward.isDefEq.lazyWhnfCore false in
/-- Products of trivialisations at the unit, among all 1-morphisms. -/
theorem multiply_fullIso {u₁ u₂ u₃ : R.Mark MC.tensorUnit.unit}
    {h₁ : R.Admits ⟨MC.tensorUnit.unit, u₁⟩ U.braiding}
    {h₂ : R.Admits ⟨MC.tensorUnit.unit, u₂⟩ U.braiding}
    {h₃ : R.Admits ⟨MC.tensorUnit.unit, u₃⟩ U.braiding}
    (he : R.Mem (R.tensorMark u₁ u₂) u₃ (MC.tensorUnit.lApp MC.tensorUnit.unit))
    {t₁ : X.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X.obj ≅ 𝟙 _}
    {t₂ : X.braiding.app (unitWith h₂).obj ≫ (unitWith h₂).braiding.app X.obj ≅ 𝟙 _}
    {t₃ : X.braiding.app (unitWith h₃).obj ≫ (unitWith h₃).braiding.app X.obj ≅ 𝟙 _}
    (h : Multiply (Y := unitWith h₁) (Y' := unitWith h₂) (W := unitWith h₃)
      (e := ⟨MC.tensorUnit.lApp _, he⟩) (iso (U.left U.braiding X.obj.obj)) t₁ t₂ t₃) :
    Multiply (X := fullBraided q) (Y := fullUnit U u₁) (Y' := fullUnit U u₂) (W := fullUnit U u₃)
      (e := ⟨MC.tensorUnit.lApp _, trivial⟩) (iso (R := R.full) (U.left U.braiding X.obj.obj))
      (fullIso q t₁) (fullIso q t₂) (fullIso q t₃) := by
  obtain ⟨T, h, h'⟩ := h
  let e : R.full.monoidal.tensorObj (fullUnit U u₁).obj (fullUnit U u₂).obj ⟶ (fullUnit U u₃).obj :=
    ⟨MC.tensorUnit.lApp _, trivial⟩
  refine ⟨iso (isoBelow (R := R) T), ?_, Cell.ext (congrArg (Cell.val (R := R)) h')⟩
  have i : (fullBraided q).braiding.squares e = _ := fullBraiding_squares q e he
  change SquareComm (pasteNat ((fullBraided q).braiding.squares e) _) _ _ _
  rw [i]
  exact Cell.ext (congrArg (Cell.val (R := R)) h)

variable (U) in
/-- The product of the unit with itself, with any marks. -/
def fullUnitMul (L : TensorLaws R.full.monoidal) (u₁ u₂ u₃ : R.Mark MC.tensorUnit.unit) :
    L.tensor.obj (fullUnit U u₁, fullUnit U u₂) ⟶ fullUnit U u₃ where
  hom := ⟨MC.tensorUnit.lApp MC.tensorUnit.unit, trivial⟩
  cell y := iso (R := R.full) (U.left U.braiding y.obj)
  natural f := Cell.ext (U.left_natural U.braiding (Hom.hom f))
  monoidal y z := Cell.ext (U.left_monoidal U.braiding y.obj z.obj)

/-- The product of the unit with itself is an equivalence. -/
theorem isEquivalence_fullUnitMul (L : TensorLaws R.full.monoidal)
    (u₁ u₂ u₃ : R.Mark MC.tensorUnit.unit) :
    Bicategory.IsEquivalence (fullUnitMul U L u₁ u₂ u₃) := by
  refine isEquivalence_of_below _ ?_
  let E := R.full.equivalence (X := ⟨_, R.tensorMark u₁ u₂⟩) (Y := ⟨_, u₃⟩)
    (appEquivalence MC.tensorUnit.leftUnitor MC.tensorUnit.unit) trivial trivial
  exact ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

/-- The product of the unit with itself does not depend on the marks. -/
def fullUnitMulIso (L : TensorLaws R.full.monoidal)
    (u₁ u₂ u₃ u₁' u₂' u₃' : R.Mark MC.tensorUnit.unit) :
    L.tensor.map (changeUnitMark U u₁ u₁' ×ₘ changeUnitMark U u₂ u₂') ≫
        fullUnitMul U L u₁' u₂' u₃' ≅ fullUnitMul U L u₁ u₂ u₃ ≫ changeUnitMark U u₃ u₃' :=
  HalfBraided.isoMk (iso (R := R.full) (MC.tensorUnit.lNat (𝟙 MC.tensorUnit.unit)))
    fun y => Cell.ext (U.left_square (𝟙 (⟨_, U.braiding⟩ : HalfBraided MC)) y.obj)

variable (U) in
/-- The identities between two marks of the unit are inverse to each other. -/
def changeUnitMarkIso (u u' : R.Mark MC.tensorUnit.unit) :
    changeUnitMark U u u' ≫ changeUnitMark U u' u ≅ 𝟙 _ :=
  HalfBraided.isoMk (iso (R := R.full) (λ_ (𝟙 MC.tensorUnit.unit)))
    fun y => Cell.ext ((λ_ (𝟙 (⟨_, U.braiding⟩ : HalfBraided MC))).hom.2 y.obj)

variable {u : R.Mark MC.tensorUnit.unit} {h₀ : R.Admits R.unitObj U.braiding}
  {h₁ : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding}
  {t₀ : X.braiding.app (unitWith h₀).obj ≫ (unitWith h₀).braiding.app X.obj ≅ 𝟙 _}
  {t₁ : X.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X.obj ≅ 𝟙 _}
  {t₀' : X'.braiding.app (unitWith h₀).obj ≫ (unitWith h₀).braiding.app X'.obj ≅ 𝟙 _}
  {t₁' : X'.braiding.app (unitWith h₁).obj ≫ (unitWith h₁).braiding.app X'.obj ≅ 𝟙 _}

/-- Joined trivialisations at the unit multiply as the unit does. -/
theorem multiply_fullIso_unit (L : TensorLaws R.full.monoidal) (hq : q.Joins t₀ t₁)
    (h : Multiply (Y := unitWith h₀) (Y' := unitWith h₁) (W := unitWith h₁)
      (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩) (iso (U.left U.braiding X.obj.obj)) t₀ t₁ t₁) :
    Multiply (X := fullBraided q) (Y := fullUnit U R.unitMark) (Y' := fullUnit U R.unitMark)
      (W := fullUnit U R.unitMark) (e := ⟨MC.tensorUnit.lApp _, trivial⟩)
      (iso (R := R.full) (U.left U.braiding X.obj.obj))
      (fullIso q t₀) (fullIso q t₀) (fullIso q t₀) := by
  have h' := multiply_fullIso (q := q) _ h
  have h₁ : SquareComm (squareAfter (fullBraided q) (changeUnitMark U R.unitMark u)) (idNat _)
    (fullIso q t₀).hom (fullIso q t₁).hom := Cell.ext hq
  have h₂ : SquareComm (squareAfter (fullBraided q) (changeUnitMark U u R.unitMark)) (idNat _)
      (fullIso q t₁).hom (fullIso q t₀).hom :=
    Pseudofunctor.StrongTrans.commutes_of_comp
      (θ := braidingBack (fullBraided q) ≫ braidingAt _ (fullBraided q).obj) (θ' := 𝟙 _)
      ⟨changeUnitMark U u R.unitMark, ⟨(changeUnitMarkIso U R.unitMark u).symm⟩,
        ⟨changeUnitMarkIso U u R.unitMark⟩⟩ _ h₁
      (Pseudofunctor.StrongTrans.commutes_of_retract (changeUnitMarkIso U R.unitMark u).retract
        (Pseudofunctor.StrongTrans.commutes_id _))
  refine Multiply.of_retract (X := fullBraided q) L (isEquivalence_fullUnitMul L R.unitMark u u)
    (isEquivalence_fullUnitMul L R.unitMark R.unitMark R.unitMark)
    (f := changeUnitMark U R.unitMark R.unitMark) (g := changeUnitMark U u R.unitMark)
    (changeUnitMarkRetraction U u R.unitMark)
    (fullUnitMulIso L R.unitMark u u R.unitMark R.unitMark R.unitMark).symm.retract ?_ ?_ ?_ h'
  · exact Pseudofunctor.StrongTrans.commutes_id
      (θ := braidingBack (fullBraided q) ≫ braidingAt _ (fullBraided q).obj) (θ' := 𝟙 _)
      (fullIso q t₀).hom
  · exact h₂
  · exact h₂

/-- **1-morphisms between extended half-braided objects commute with the trivialisations at the
unit.** -/
theorem squareComm_fullIso (L : TensorLaws R.full.monoidal) (hq : q.Joins t₀ t₁)
    (hq' : q'.Joins t₀' t₁')
    (h : Multiply (Y := unitWith h₀) (Y' := unitWith h₁) (W := unitWith h₁)
      (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩) (iso (U.left U.braiding X.obj.obj)) t₀ t₁ t₁)
    (h' : Multiply (Y := unitWith h₀) (Y' := unitWith h₁) (W := unitWith h₁)
      (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩) (iso (U.left U.braiding X'.obj.obj)) t₀' t₁' t₁')
    (g : fullBraided q ⟶ fullBraided q') :
    SquareComm (doubleSquare g (fullUnit U R.unitMark)) (idNat _) (fullIso q t₀).hom
      (fullIso q' t₀').hom :=
  squareComm_unitTrivialisation (V := (fullUnit U R.unitMark).braiding)
    (c := fun y => iso (R := R.full) (U.left U.braiding y.obj))
    (fun f => Cell.ext (U.left_natural U.braiding (Hom.hom f)))
    (multiply_fullIso_unit L hq h) (multiply_fullIso_unit L hq' h') g

/-- The 1-morphisms between the given half-braided objects that come from extended ones commute with
the trivialisations at the unit. -/
theorem squareComm_evenHom_unit (L : TensorLaws R.full.monoidal) (hq : q.Joins t₀ t₁)
    (hq' : q'.Joins t₀' t₁')
    (h : Multiply (Y := unitWith h₀) (Y' := unitWith h₁) (W := unitWith h₁)
      (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩) (iso (U.left U.braiding X.obj.obj)) t₀ t₁ t₁)
    (h' : Multiply (Y := unitWith h₀) (Y' := unitWith h₁) (W := unitWith h₁)
      (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩) (iso (U.left U.braiding X'.obj.obj)) t₀' t₁' t₁')
    {g : fullBraided q ⟶ fullBraided q'}
    (hg : R.Mem X.obj.mark X'.obj.mark (Hom.hom (R := R.full) (TwoHalfBraiding.Hom.hom g))) :
    SquareComm (doubleSquare (evenHom g hg) (unitWith h₀)) (idNat _) t₀.hom t₀'.hom :=
  Cell.ext (congrArg (Cell.val (R := R.full)) (squareComm_fullIso L hq hq' h h' g))

end FurtherProofs.EmergentFermions.Restriction

end
