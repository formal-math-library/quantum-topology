/-
Two pieces next to each other.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Order
import Canon.Lemmas.Jacobi.Strands.Sweep.Frame
import Canon.Lemmas.Jacobi.Invariance.InsertBlock

/-!
# Two pieces on one plane of feet

The two components are named one after the other.  The weight of an order of the legs is a linear
function of the class where each component has its legs in the order of their numbers, and zero
elsewhere.

## Main definitions

* `Jacobi.Strands.pairDiagram`, `Jacobi.Strands.pairCol`: the disjoint union.
* `Jacobi.Strands.pairWeight`: the weight of an order.
* `Jacobi.Strands.pairEndValue`: the end value of a pair of pieces.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} (P Q : Piece n)

/-- The union of two pieces, the first one named first. -/
def pairDiagram : Diagram (Fin (P.t + Q.t)) (Fin ((P.s + 1) + (Q.s + 1))) :=
  Invariance.insertBlock finSumFinEquiv finSumFinEquiv P.graph Q.graph

/-- The lines of the legs of the union. -/
def pairCol : Fin ((P.s + 1) + (Q.s + 1)) → Fin n := Fin.append P.col Q.col

/-- A pair of legs of the first piece in the union. -/
def LegPair.inLeft (z : LegPair P.col) : LegPair (pairCol P Q) :=
  ⟨(Fin.castAdd (Q.s + 1) z.1.1, Fin.castAdd (Q.s + 1) z.1.2),
    fun e => z.2.1 (Fin.castAdd_injective _ _ e), by simp [pairCol, z.2.2]⟩

/-- A pair of legs of the second piece in the union. -/
def LegPair.inRight (z : LegPair Q.col) : LegPair (pairCol P Q) :=
  ⟨(Fin.natAdd (P.s + 1) z.1.1, Fin.natAdd (P.s + 1) z.1.2),
    fun e => z.2.1 (Fin.natAdd_injective _ _ e), by simp [pairCol, z.2.2]⟩

variable (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ)

/-- The weight of an order of the legs of the union. -/
def pairWeight (σ : LegPair (pairCol P Q) → SignType) : ℝ :=
  indexOrder P.col (fun z => σ (LegPair.inLeft P Q z)) *
    indexOrder Q.col (fun z => σ (LegPair.inRight P Q z)) *
      orderWeight (pairDiagram P Q) (pairCol P Q) f σ

variable (p v w : Feet n) (ψ' : (Fin 2 → ℝ) → ℝ)

/-- The end value of two pieces, divided by their numbers of namings. -/
def pairEndValue : ℝ :=
  ((P.namingCount * Q.namingCount : ℕ) : ℝ)⁻¹ *
    endValue p v w (pairCol P Q) (pairDiagram P Q) (pairDiagram P Q).edgeTails (pairWeight P Q f)
      fun x => ψ' (planeParameter x)

end Jacobi.Strands

end
