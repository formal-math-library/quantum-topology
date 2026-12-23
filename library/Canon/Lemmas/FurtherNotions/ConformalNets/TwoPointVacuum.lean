/-
The vacuum sector of the two-point net.
-/
import Canon.Lemmas.ConformalNet.TwistedTwoPoint
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# The vacuum sector of the two-point net

The two-point net has the diagonal operators on `ℂ²` on every interval. On the vacuum sector of its
identity defect, which is `ℂ²`, every interval acts by these operators. The exchange of the two
coordinates is an automorphism of this sector over the exchange of the two points.

## Main definitions

* `FurtherNotions.TwoPoints.finiteNet`: the net.
* `FurtherNotions.TwoPoints.sector`: the vacuum sector, as an object of the category of sectors.
* `FurtherNotions.TwoPoints.exchange`: the exchange of the coordinates.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.SmallNets FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.TwoPoints

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The two-point net as a finite conformal net. -/
def finiteNet : FiniteNet :=
  ⟨twoPointNet, SmallExamples.isConformal_twoPointNet, SmallExamples.isFinite_twoPointNet⟩

/-- The diagonal operators acting on `ℂ²`. -/
abbrev act : Plane.diag.toStarSubalgebra →⋆ₐ[ℂ] (Plane.Space →L[ℂ] Plane.Space) :=
  Plane.diag.toStarSubalgebra.subtype

/-- `ℂ²` as a sector of the identity defect: all intervals act by diagonal operators. -/
def vacuum : Sector (BicolouredNet.identity twoPointNet) (BicolouredNet.identity twoPointNet) where
  space := Plane.Space
  white _ _ := act
  black _ _ := act
  upper _ _ := act
  lower _ _ := act
  white_normal _ _ := Plane.isNormalMap_subtype
  black_normal _ _ := Plane.isNormalMap_subtype
  upper_normal _ _ := Plane.isNormalMap_subtype
  lower_normal _ _ := Plane.isNormalMap_subtype
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ _ := rfl
  upper_black _ _ _ _ := rfl
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  black_black_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  white_black_comm _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  white_upper_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  black_upper_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  white_lower_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  black_lower_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  upper_lower_comm _ _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)

/-- **It is the vacuum sector.** -/
theorem isVacuum_vacuum : vacuum.IsVacuum :=
  ⟨Plane.diagStandard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The vacuum sector as an object of the category of sectors. -/
def sector : SectorObj :=
  ⟨finiteNet, finiteNet, Defect.identity finiteNet, Defect.identity finiteNet,
    ⟨vacuum, inferInstanceAs (TopologicalSpace.SeparableSpace Plane.Space)⟩⟩

/-- The exchange of the two points as an automorphism of the net. -/
def exchangeNet : NetIso twoPointNet twoPointNet where
  hom _ := TwistedTwoPoint.exchange
  bijective _ := ⟨Plane.diagPower_injective _, diagPower_surjective _⟩
  natural _ _ := rfl

/-- The exchange of the two coordinates. -/
def swapOp : Plane.Space →L[ℂ] Plane.Space := Plane.op Plane.swapMatrix

/-- It carries an operator to the exchanged one. -/
theorem swapOp_mul (x : Plane.Space →L[ℂ] Plane.Space) :
    swapOp * x = Plane.swap x * swapOp := by
  refine Plane.mat_injective (Matrix.ext fun i j => ?_)
  rw [Plane.mat_mul, Plane.mat_mul, swapOp, Plane.mat_op, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Plane.mat_swap]
  fin_cases i <;> fin_cases j <;> simp [Plane.swapMatrix]

/-- The exchange of the coordinates as an automorphism of the vacuum sector, over the exchange of the
two points. -/
def exchange : sector ⟶ sector :=
  { src := exchangeNet
    tgt := exchangeNet
    upper := (identityFunctor.map (show finiteNet ⟶ finiteNet from exchangeNet)).iso
    lower := (identityFunctor.map (show finiteNet ⟶ finiteNet from exchangeNet)).iso
    toCLM := swapOp
    comm_white := fun _ _ x => swapOp_mul x.1
    comm_black := fun _ _ x => swapOp_mul x.1
    comm_upper := fun _ _ x => swapOp_mul x.1
    comm_lower := fun _ _ x => swapOp_mul x.1 : SectorHom sector sector }

end FurtherNotions.TwoPoints

end
