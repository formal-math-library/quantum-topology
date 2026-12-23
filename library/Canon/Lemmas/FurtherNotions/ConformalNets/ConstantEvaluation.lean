/-
Evaluation and coevaluation of the constant net of functions.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.FurtherNotions.ConformalNets.PointAdjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.PointDualizable

/-!
# Evaluation and coevaluation of the constant net

The evaluation and the coevaluation defect of the constant net of functions on a set consist of the
functions on the diagonal. They are adjoint to each other in both orders, for every set. The counit
of the first adjunction and the unit of the second are always dualizable, the other two when the set
is finite.

## Main definitions

* `FurtherNotions.ConformalNets.evaluation`, `FurtherNotions.ConformalNets.coevaluation`: the two defects.
* `FurtherNotions.ConformalNets.evaluationAdjunction`,
  `FurtherNotions.ConformalNets.coevaluationAdjunction`: the two adjunctions.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Adjunction

variable {A B : Net} {X Y S : Type} [DecidableEq S] {a : X → NetPoint A} (hA : IsPointNet a)
  {b : Y → NetPoint B} (hB : IsPointNet b) (w : S → X) (k : S → Y)

omit [DecidableEq S] in
/-- A set has one point over each point of its diagonal. -/
theorem encard_diagonal_le (j : S → X) (r : Pairs j) :
    ((fun s : S => (⟨(s, s), rfl⟩ : Pairs j)) ⁻¹' {r}).encard ≤ (1 : ℕ) :=
  Set.encard_le_one_iff.2 fun _ _ hs ht => congrArg (fun r : Pairs j => r.1.1) (hs.trans ht.symm)

include hB in
/-- The unit of the adjunction is dualizable when the fibres over the second net are bounded. -/
theorem isDualizable_diagonalUnit {n : ℕ} (hk : ∀ y, (k ⁻¹' {y}).encard ≤ n) :
    (diagonalUnit b w k).IsDualizable :=
  isDualizable_pointSector (k := fun s : S => (⟨(s, s), rfl⟩ : Pairs w)) hB.identity
    (isPointDefect_functionPoint _ _) _ _ hk (encard_diagonal_le w)

include hA in
/-- The counit of the adjunction is dualizable when the fibres over the first net are bounded. -/
theorem isDualizable_diagonalCounit {n : ℕ} (hw : ∀ x, (w ⁻¹' {x}).encard ≤ n) :
    (diagonalCounit a w k).IsDualizable :=
  isDualizable_pointSector (j := fun s : S => (⟨(s, s), rfl⟩ : Pairs k))
    (isPointDefect_functionPoint _ _) hA.identity _ _ (encard_diagonal_le k) hw

end Adjunction

variable (ι : Type) [DecidableEq ι]

/-- The evaluation defect of the constant net: the functions on the diagonal. -/
def evaluation : BicolouredNet (constantNet (ι × ι)) Net.trivial :=
  spanDefect constantPoint (fun _ : Unit => trivialPoint) (fun k : ι => (k, k)) fun _ => ()

/-- The coevaluation defect of the constant net: the functions on the diagonal. -/
def coevaluation : BicolouredNet Net.trivial (constantNet (ι × ι)) :=
  spanDefect (fun _ : Unit => trivialPoint) constantPoint (fun _ => ()) fun k : ι => (k, k)

variable {ι}

/-- A function of the first component of a pair, on the diagonal. -/
theorem restrict_diagonal_left (x : (SubsetNet.alg ι).Elements) (K : Interval) :
    restrict (fun k : ι => constantPoint (k, k)) K (productEquiv ι ι (leftFactor _ x)) = x :=
  isCoordinates_value.ext fun k => (value_restrict _ K _ k).trans (value_leftFactor x (k, k))

/-- A function of the second component of a pair, on the diagonal. -/
theorem restrict_diagonal_right (y : (SubsetNet.alg ι).Elements) (K : Interval) :
    restrict (fun k : ι => constantPoint (k, k)) K (productEquiv ι ι (rightFactor _ y)) = y :=
  isCoordinates_value.ext fun k => (value_restrict _ K _ k).trans (value_rightFactor y (k, k))

variable (ι)

/-- The evaluation defect is left adjoint to the coevaluation defect. -/
def evaluationAdjunction : BicolouredNet.Adjunction (evaluation ι) (coevaluation ι) :=
  spanAdjunction isPointNet_constantPoint isPointNet_trivialPoint (fun k : ι => (k, k)) fun _ => ()

/-- The coevaluation defect is left adjoint to the evaluation defect. -/
def coevaluationAdjunction : BicolouredNet.Adjunction (coevaluation ι) (evaluation ι) :=
  spanAdjunction isPointNet_trivialPoint isPointNet_constantPoint (fun _ => ()) fun k : ι => (k, k)

/-- The counit of the first adjunction is always dualizable. -/
theorem isDualizable_counit_evaluationAdjunction : (evaluationAdjunction ι).counit.IsDualizable :=
  isDualizable_diagonalCounit (n := 1) isPointNet_constantPoint (fun k : ι => (k, k)) (fun _ => ())
    fun _ => Set.encard_le_one_iff.2 fun _ _ hs ht => congrArg Prod.fst (hs.trans ht.symm)

/-- The unit of the second adjunction is always dualizable. -/
theorem isDualizable_unit_coevaluationAdjunction : (coevaluationAdjunction ι).unit.IsDualizable :=
  isDualizable_diagonalUnit (n := 1) isPointNet_constantPoint (fun _ => ()) (fun k : ι => (k, k))
    fun _ => Set.encard_le_one_iff.2 fun _ _ hs ht => congrArg Prod.fst (hs.trans ht.symm)

/-- The unit of the first adjunction is dualizable for a finite set. -/
theorem isDualizable_unit_evaluationAdjunction [Finite ι] :
    (evaluationAdjunction ι).unit.IsDualizable :=
  isDualizable_diagonalUnit (n := Nat.card ι) isPointNet_trivialPoint (fun k : ι => (k, k))
    (fun _ => ()) fun _ => Set.encard_le_card.trans (ENat.card_eq_coe_natCard ι).le

/-- The counit of the second adjunction is dualizable for a finite set. -/
theorem isDualizable_counit_coevaluationAdjunction [Finite ι] :
    (coevaluationAdjunction ι).counit.IsDualizable :=
  isDualizable_diagonalCounit (n := Nat.card ι) isPointNet_trivialPoint (fun _ => ())
    (fun k : ι => (k, k)) fun _ => Set.encard_le_card.trans (ENat.card_eq_coe_natCard ι).le

end FurtherNotions.ConformalNets
