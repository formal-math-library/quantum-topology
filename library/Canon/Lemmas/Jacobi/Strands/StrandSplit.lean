/-
Splitting series of diagrams on strands.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.SplitMap
import Canon.RingTheory.GradedCompletion
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Splitting diagrams on strands

Splitting the components of a diagram on strands in two is a map of algebras into the tensor
square.  A series is group-like when it is sent to the product of its two copies; products of
group-like series are group-like.

## Main definitions

* `Jacobi.Strands.splitHom`: the splitting.
* `Jacobi.Strands.groupLikeSeries`: the group-like series.

This file contains lemmas and auxiliary definitions only.
-/

open scoped TensorProduct

noncomputable section

namespace Jacobi.Strands

open TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] (S : Type)

/-- The space of diagrams on the strands `S`. -/
abbrev StrandSpace : Type _ := TangleSpace k (fun _ : S => SiteKind.interval)

/-- Splitting in two. -/
def splitTensor : StrandSpace k S →ₗ[k] StrandSpace k S ⊗[k] StrandSpace k S :=
  splitMap (fun _ h => nomatch h) (TensorProduct.mk k _ _)

variable {k S}

theorem of_mul_of (D E : TangleDiagram S) :
    (of k _ D * of k _ E : StrandSpace k S) = of k _ (TangleDiagram.stack D E) :=
  stack_of_of k _ _ D E

theorem one_eq : (1 : StrandSpace k S) = of k _ (empty S) := rfl

/-- Splitting takes one to one. -/
theorem splitTensor_one : splitTensor k S 1 = 1 := by
  rw [one_eq, splitTensor, splitMap_of, splitSum_empty]
  rfl

/-- Splitting is multiplicative. -/
theorem splitTensor_mul (a b : StrandSpace k S) :
    splitTensor k S (a * b) = splitTensor k S a * splitTensor k S b := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of, splitTensor, splitMap_of, splitMap_of, splitMap_of, splitSum_stack]
      simp only [splitSum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h : D.IsNodeColoring c ∧ E.IsNodeColoring e
      · rw [dif_pos h, dif_pos h.1, dif_pos h.2, TensorProduct.mk_apply, TensorProduct.mk_apply,
          TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul, of_mul_of, of_mul_of]
      · rw [dif_neg h]
        rcases not_and_or.mp h with h | h <;> rw [dif_neg h] <;> simp
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

variable (k S) in
/-- Splitting as a map of algebras. -/
def splitHom : StrandSpace k S →ₐ[k] StrandSpace k S ⊗[k] StrandSpace k S :=
  AlgHom.ofLinearMap (splitTensor k S) splitTensor_one splitTensor_mul

/-- A connected diagram goes to one of the two parts. -/
theorem splitHom_of_connected (D : TangleDiagram S) (hD : D.graph.Connected) :
    splitHom k S (of k _ D) = of k _ D ⊗ₜ 1 + 1 ⊗ₜ of k _ D := by
  rw [splitHom, AlgHom.ofLinearMap_apply, splitTensor, splitMap_of, splitSum_of_connected _ D hD]
  rfl

variable (k S) in
/-- The first copy. -/
abbrev leftCopy : StrandSpace k S →ₐ[k] StrandSpace k S ⊗[k] StrandSpace k S :=
  Algebra.TensorProduct.includeLeft

variable (k S) in
/-- The second copy. -/
abbrev rightCopy : StrandSpace k S →ₐ[k] StrandSpace k S ⊗[k] StrandSpace k S :=
  Algebra.TensorProduct.includeRight

/-- The product of the two copies of a series. -/
def squareSeries (G : PowerSeries (StrandSpace k S)) :
    PowerSeries (StrandSpace k S ⊗[k] StrandSpace k S) :=
  PowerSeries.mapAlgHom (leftCopy k S) G * PowerSeries.mapAlgHom (rightCopy k S) G

/-- The product of the two copies is multiplicative. -/
theorem squareSeries_mul (G H : PowerSeries (StrandSpace k S)) :
    squareSeries (G * H) = squareSeries G * squareSeries H := by
  have hc : Commute (PowerSeries.mapAlgHom (leftCopy k S) H)
      (PowerSeries.mapAlgHom (rightCopy k S) G) := by
    refine PowerSeries.ext fun d => ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [PowerSeries.mapAlgHom_apply]
  simp only [squareSeries, map_mul]
  exact hc.mul_mul_mul_comm _ _

theorem squareSeries_one : squareSeries (1 : PowerSeries (StrandSpace k S)) = 1 := by
  rw [squareSeries, map_one, map_one, one_mul]

variable (k S) in
/-- The series that splitting takes to the product of their two copies. -/
def groupLikeSeries :
    Submonoid (GradedCompletion (degreePart k (fun _ : S => SiteKind.interval))) where
  carrier := {G | PowerSeries.mapAlgHom (splitHom k S) G.1 = squareSeries G.1}
  one_mem' := (map_one _).trans squareSeries_one.symm
  mul_mem' {G H} hG hH := by
    change PowerSeries.mapAlgHom (splitHom k S) (G.1 * H.1) = squareSeries (G.1 * H.1)
    rw [map_mul, hG, hH, squareSeries_mul]

end Jacobi.Strands

end
