/-
The crossed half-braiding of an element of order two.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LoopValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictPair

/-!
# Crossed odd pairs

In the delooping of a fermion the product of a central element of order two with the involution is
an odd object with a crossed half-braiding. Its square is the unit: two lines of a mark pass the
square by a power of the imaginary unit.

* `FurtherProofs.EmergentFermions.FermionDelooping.crossedPair`
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion StatementNotions
open StatementNotions.Supercocycle StatementNotions.Supersimplex

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c}
  {u : K} {b : K → ZMod 2}

/-- The square of the product of an element of order two with the involution. -/
theorem involution_mul_mul_self (hu : x.IsTrivialAt u) (h : u * u = 1) :
    c.elt * u * (c.elt * u) = 1 := by
  rw [mul_assoc, hu.comm, mul_assoc, h, mul_one, c.mul_self]

/-- The charges of an associator that is trivial at `u` are trivial at its product with the
involution. -/
theorem _root_.FurtherProofs.EmergentFermions.AssociatorCochain.IsTrivialAt.charge_involution_mul
    (hu : x.IsTrivialAt u) (k l : K) : x.charge (c.elt * u) k l = 0 ∧
      x.charge k (c.elt * u) l = 0 ∧ x.charge k l (c.elt * u) = x.twist k l := by
  have h₁ := x.charge_shift 1 0 0 u k l
  have h₂ := x.charge_shift 0 1 0 k u l
  have h₃ := x.charge_shift 0 0 1 k l u
  simp only [CentralInvolution.shift_zero, CentralInvolution.shift_one, mul_zero, mul_one,
    add_zero, hu.left, hu.middle, hu.right, zero_add] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

variable [InverseLines P x]

/-- **The odd pair of the product of an element of order two with the involution.** -/
def crossedPair (h₁ : x.IsTrivialAt 1) (hb : x.IsMark b) (hu : x.IsTrivialAt u) (h : u * u = 1) :
    OddCells (tensorAssociator P x) where
  unit := ⟨1⟩
  odd := ⟨c.elt * u⟩
  unitCells := strictCells P h₁
  oddCells := crossedCells P hb hu
  act := strictMul P (one_mul _)
  actCell k := lineIso (by
    simp [charge_comp, charge_tensorHom, charge_tensorFamily, h₁.left, h₁.middle]) 1
  mul := strictMul P (involution_mul_mul_self hu h)
  mulCell k := lineIso (by
    simp [charge_comp, charge_tensorHom, charge_tensorFamily, hu.charge_involution_mul,
      CharTwo.add_self_eq_zero]) (root (-(2 * lift (b k.elt))))
  loop := loop F ⟨c.elt * u⟩
  loopCell k := lineIso (by simp [add_comm]) 1

end FurtherProofs.EmergentFermions.FermionDelooping
