import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.ClassicalLanglands.ChernClass.Dual
import Canon.Lemmas.LanglandsSatake.CocycleLineFrames

/-!
# The line of the subspaces of a window

A point of a factor of the lattice ambient is a subspace `V` of the window. The lines `det V` make up
the line bundle whose transition functions are the quotients of the Plücker coordinates, inverse to
those of the determinant line. So it has the class of the dual of the determinant line.

## Main definitions

* `LanglandsStatement.MatrixRealisation.subspaceLine`: the line with fibre `det V`.

## Main results

* `LanglandsStatement.MatrixRealisation.determinantClass_eq`: its class is the determinant class.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ)

/-- The line bundle with fibre `det V` at the subspace `V`, glued by `determinantCocycle`. -/
def subspaceLine : (ρ.latticeAmbient N k).left.Modules :=
  cocycleLine (ρ.ambientChart j N) (ρ.determinantCocycle j N)

/-- The lines `det V` make up a line bundle. -/
theorem hasFrames_subspaceLine : HasFrames (ρ.subspaceLine j N) :=
  hasFrames_cocycleLine (X := ρ.latticeAmbient N k) (ρ.iSup_ambientChart j N)
    (ρ.determinantCocycle_self j N) (ρ.determinantCocycle_mul j N)

variable {j N} in
/-- On the common part of two charts the two quotients of the coordinates are inverse. -/
theorem determinantCocycle_mul_swap (a b : ρ.ChartIndex j N) :
    ρ.determinantCocycle j N a b *
      restrictFun (le_inf inf_le_right inf_le_left) (ρ.determinantCocycle j N b a) = 1 := by
  have h := ρ.determinantCocycle_mul j N a b a _ inf_le_left inf_le_right inf_le_left
  rw [ρ.determinantCocycle_self, map_one, restrictFun_self, mul_comm] at h
  exact h.symm

variable [CharZero k]

/-- **The determinant class is the first Chern class of the lines `det V`.** -/
theorem determinantClass_eq : ρ.determinantClass j N =
    chernClass (ρ.latticeAmbient N k) (ρ.subspaceLine j N) (ρ.hasFrames_subspaceLine j N) := by
  refine (chernClass_dual (ρ.hasFrames_determinantLine j N)).trans (neg_eq_of_add_eq_zero_left ?_)
  refine chernClass_cocycleLine_add_eq_zero (X := ρ.latticeAmbient N k) (ρ.iSup_ambientChart j N)
    (ρ.determinantCocycle_self j N) (ρ.determinantCocycle_mul j N)
    (fun a => (congrArg _ (ρ.determinantCocycle_self j N a)).trans (map_one _))
    (fun a b c T ha hb hc => ?_) ρ.determinantCocycle_mul_swap _ _
  rw [restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun, mul_comm]
  exact ρ.determinantCocycle_mul j N c b a T hc hb ha

end LanglandsStatement.MatrixRealisation

end
