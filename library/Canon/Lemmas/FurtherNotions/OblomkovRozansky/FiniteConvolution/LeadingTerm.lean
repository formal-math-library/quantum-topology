import Canon.Lemmas.FurtherTheory.EquivariantResolution.Objects
import Canon.Lemmas.OblomkovRozansky.FrameChange
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.FlagRestriction

/-!
# The leading term of a convolution

In the kernel of the convolution of two factorizations we leave out the differentials of the second
factor and restrict what remains to the points of the middle copy over the origin.  This is the
leading term of the differential of the convolution, if the second factor is unipotent.

## Main definitions

* `FurtherNotions.OblomkovRozansky.leadingObj F K`: this factorization of zero.

## Main results

* `FurtherNotions.OblomkovRozansky.isNullScalar_leadingObj`: the entries of `Y` act on it by zero up to
  homotopy.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantResolution (moduleOf)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} (F K : MixedFactorization (configurationSpace n 2) (potential n))

/-- The kernel of the convolution without the differentials of the second factor. -/
def leadingKernel : MixedFactorization (configurationSpace n 3)
    ((fun z => potential n ((proj12 n).toFun z)) + 0) :=
  EquivariantFactorization.tensorObj ((proj12 n).pullbackObj F)
    (moduleOf ((proj23 n).pullbackObj K))

theorem potential_flagPoint (y : (flagSpace n).Point) :
    ((fun z => potential n ((proj12 n).toFun z)) + 0 : (configurationSpace n 3).Point → ℂ)
      (flagPoint 1 (origin n 2) y) = 0 := by
  show Matrix.trace ((0 : Matrix (Fin n) (Fin n) ℂ) * _) + 0 = 0
  simp

/-- Its restriction to the middle copy. -/
def leadingObj : MixedFactorization (flagSpace n) fun _ => 0 :=
  flagObj (leadingKernel F K) 1 potential_flagPoint

theorem frameGap_one {x : ConfigPoint n 2} (h : x.Y 0 = 0) : frameGap 1 x = -x.Y 1 := by
  simp [frameGap, h, Matrix.mul_assoc]

theorem isNullScalar_leadingKernel (i j : Fin n) :
    (leadingKernel F K).IsNullScalar fun z => frameGap 1 ((proj12 n).toFun z) i j :=
  ((isNullScalar_frameGap_self F 1 j i).pullback (proj12 n)).tensor_left

theorem isNullScalar_leadingObj (i j : Fin n) :
    (leadingObj F K).IsNullScalar fun y => y.1.Y 0 i j := by
  obtain ⟨L, hreg, -, hsum⟩ := isNullScalar_leadingKernel F K i j
  let φ := flagPoint 1 (origin n 2)
  refine EquivariantFactorization.isNullScalar_of_trivial (M := leadingObj F K)
    (fun y => -L (φ y)) (fun w => ?_) fun y w => ?_
  · exact neg_mem (comp_mem_regularMaps φ (fun _ ha => comp_flagPoint_mem n 1 _ ha) (hreg w))
  · have h : frameGap 1 ((proj12 n).toFun (φ y)) i j = -y.1.Y 0 i j :=
      congrFun (congrFun (frameGap_one rfl) i) j
    show (leadingKernel F K).diff ∅ (φ y) (-L (φ y) w) +
      -L (φ y) ((leadingKernel F K).diff ∅ (φ y) w) = _
    rw [map_neg, ← neg_add]
    exact (congrArg Neg.neg ((hsum (φ y) w).trans (congrArg (· • w) h))).trans
      ((neg_smul _ w).symm.trans (congrArg (· • w) (neg_neg _)))

end FurtherNotions.OblomkovRozansky
