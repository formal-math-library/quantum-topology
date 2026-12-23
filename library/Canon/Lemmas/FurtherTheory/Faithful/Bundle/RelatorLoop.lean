/-
The loops of block matrices of a representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.FreeFamily
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Line
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The loop of a representation

A representation of a surface group with central holonomy gives a path of homomorphisms from the
free group on the generators to block matrices: the generators `aᵢ` and `bᵢ` act on two lines of the
plane, which are equal at first and orthogonal at the end.  The inverse of the value of the relator
is a scalar block at first and `1` at the end, so that it closes to a loop by a path of scalars.

## Main definitions

* `FurtherTheory.Faithful.pathRep`: the path of homomorphisms.
* `FurtherTheory.Faithful.relatorLoop`: the loop.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ}

/-- The matrix that acts by `x` on the image of `p` and by `1` on its kernel. -/
def blockEmbed (p : Matrix (Fin 2) (Fin 2) ℂ) (x : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  x ⊗ₖ p + 1 ⊗ₖ (1 - p)

/-- The projection of the plane to the line with the angle `α`. -/
def lineProj (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos α : ℂ) ^ 2, Real.cos α * Real.sin α; Real.cos α * Real.sin α, (Real.sin α : ℂ) ^ 2]

/-- The angle of the line on which a generator acts: it is zero for the generators `aᵢ`, and turns
from zero to a right angle for the generators `bᵢ`. -/
def angle (y : Fin g × Fin 2) (t : ℝ) : ℝ :=
  if y.2 = 0 then 0 else π / 2 * Real.smoothTransition (5 * t - 1)

/-- The path of homomorphisms from a free group to the block matrices that starts at a
representation with given values at the generators. -/
def pathRep (z : (Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ) :
    FreeGroup (Fin g × Fin 2) →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  liftUnits fun y => blockEmbed (lineProj (angle y z.2)) (Matrix.of (z.1 y))

/-- A path of complex numbers from the central holonomy to one. -/
def phase (d : ZMod n) (t : ℝ) : ℂ :=
  Complex.exp ((2 * π * d.val / n : ℝ) * ((1 - Real.smoothTransition (5 * t - 3) : ℝ) : ℂ) *
    Complex.I)

/-- The loop of block matrices of a representation. -/
def relatorLoop (d : ZMod n) (z : (Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  blockEmbed (lineProj 0) (phase d z.2 • 1) * pathRep z (FreeGroup.mk (surfaceWord g))⁻¹

/-- The trace as a continuous linear map. -/
def matrixTraceCLM (ν : Type*) [Fintype ν] : Matrix ν ν ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ν ℂ ℂ)

/-- The real part of the trace as a continuous linear map. -/
def reTrace (ν : Type*) [Fintype ν] [DecidableEq ν] : Matrix ν ν ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((matrixTraceCLM ν).restrictScalars ℝ)

end FurtherTheory.Faithful
