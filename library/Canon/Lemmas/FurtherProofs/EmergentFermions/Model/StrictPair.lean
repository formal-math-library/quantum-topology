/-
The strict half-braidings of an element of order two.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.AbsorbedFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CompositeValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictValues

/-!
# Strict odd pairs

In the delooping of a fermion a central element of order two at which the associator is trivial is
an odd object with a strict half-braiding. Its square is the unit.

* `FurtherProofs.EmergentFermions.FermionDelooping.strictPair`
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c}
  {u u' z : K}

/-- The product of two elements as a 1-morphism. -/
def strictMul (h : u * u' = z) :
    (tensorAssociator P x).tensorObj (⟨u⟩ : FermionDelooping F c) ⟨u'⟩ ⟶ ⟨z⟩ :=
  (⟨𝟙_ M, isStep_unit h⟩ : Hom _ _)

instance (h : u * u' = z) : IsLine (strictMul P (x := x) h) :=
  ⟨0, F.unit⟩

@[simp] theorem charge_strictMul (h : u * u' = z) : IsLine.charge (strictMul P (x := x) h) = 0 :=
  rfl

variable [InverseLines P x]

/-- The product of two strict half-braidings is strict. -/
def strictMulCell (hu : x.IsTrivialAt u) (hu' : x.IsTrivialAt u') (hz : x.IsTrivialAt z)
    (h : u * u' = z) : CellOver (tensorAssociator P x)
      (tensorFamily (strictCells P hu).app (strictCells P hu').app) (strictCells P hz).app
      (strictMul P h) := fun k =>
  lineIso (by simp [charge_comp, charge_tensorHom, charge_tensorFamily, hu.left, hu'.right]) 1

/-- **The odd pair of an element of order two**, with the fermion for given signs. -/
def strictPair (h₁ : x.IsTrivialAt 1) (hu : x.IsTrivialAt u) (h : u * u = 1) (b : K → ZMod 2) :
    OddCells (tensorAssociator P x) where
  unit := ⟨1⟩
  odd := ⟨u⟩
  unitCells := strictCells P h₁
  oddCells := strictCells P hu
  act := strictMul P (one_mul u)
  actCell := strictMulCell P h₁ hu hu (one_mul u)
  mul := strictMul P h
  mulCell := strictMulCell P hu hu h₁ h
  loop := loop F (⟨u⟩ : FermionDelooping F c)
  loopCell := loopCell P hu b

end FurtherProofs.EmergentFermions.FermionDelooping
