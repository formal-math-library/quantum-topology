/-
The Cartan matrix of the Chevalley generators from a hyperbolic frame.
-/
import Canon.Lemmas.LieSuper.Kac.OspChevalley
import Canon.Published2.LieSuper.Chevalley

/-!
# The Cartan matrix of a chain with an end

In the proofs a hyperbolic frame of rank `r` and an end of its chain give Chevalley generators of an
orthosymplectic Lie superalgebra. Their matrix `LieSuper.HypFrame.End.cartan` is the official Cartan
matrix `Published2.LieSuper.cartanMatrix` of the weights of the raising operators and of the
supercommutators `[e_i, f_i]`, which are elements of the torus.

## Main results

* `Published2.Links.LieSuper.cartan_eq_cartanMatrix`: the two matrices are equal.
* `Published2.Links.LieSuper.superCommutator_superCommutator_genE`: the entries are the eigenvalues
  of `[e_i, f_i]` on the raising operators.
-/

open LieSuper Matrix

namespace Published2.Links.LieSuper

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2}
  {G : Matrix ι ι K} {r : ℕ} {F : HypFrame ε G r} (En : F.End)

/-- **The Cartan matrix of a chain with an end is the official one**, of the weights of the raising
operators and of the coordinates in the torus of the supercommutators `[e_i, f_i]`. -/
theorem cartan_eq_cartanMatrix :
    En.cartan = Published2.LieSuper.cartanMatrix (K := K) (fun i : Fin r => En.genT i)
      fun j => En.genA j :=
  rfl

/-- The supercommutator `[[e_i, f_i], e_j]` is the multiple of `e_j` by the entry `(i, j)` of the
Cartan matrix. -/
theorem superCommutator_superCommutator_genE (hG : IsSuperForm ε G) (i j : Fin r) :
    superCommutator (parityPart (R := K) ε)
        (superCommutator (parityPart (R := K) ε) (En.genE i) (En.genF i)) (En.genE j) =
      Published2.LieSuper.cartanMatrix (K := K) (fun i : Fin r => En.genT i)
        (fun j => En.genA j) i j • En.genE j := by
  rw [En.superCommutator_genE_genF hG, En.superCommutator_T_genE hG]
  rfl

end Published2.Links.LieSuper
