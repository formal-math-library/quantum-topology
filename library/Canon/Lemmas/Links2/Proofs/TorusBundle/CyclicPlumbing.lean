/-
The products of shears that present the monodromy of a torus bundle: the notion of the proofs and
the official one.
-/
import Canon.Lemmas.TorusBundle.Word
import Canon.Published2.TorusBundle.CyclicPlumbing

/-!
# Products of shears and cyclic plumbings

`Canon.shearProd a` is the product of the matrices `T ^ (a i) * S`.  It is the official monodromy
`Published2.TorusBundle.cyclicPlumbingMonodromy` of the plumbing along a cycle whose vertices have
the Euler numbers `a i` and whose edges are all negative.

## Main result

* `Published2.Links.CyclicPlumbing.shearProd_eq`: the two agree.
-/

open scoped MatrixGroups

namespace Published2.Links.CyclicPlumbing

/-- **The two products agree.**  The product of shears of a list of framings is the monodromy of the
cyclic plumbing with these Euler numbers in which every edge is negative. -/
theorem shearProd_eq {n : ℕ} (a : Fin n → ℤ) : Canon.shearProd a =
    Published2.TorusBundle.cyclicPlumbingMonodromy (List.ofFn fun i => ((-1 : ℤˣ), a i)) := by
  induction n with
  | zero =>
    rw [Canon.shearProd_zero]
    exact Subtype.ext (by simp [Published2.TorusBundle.cyclicPlumbingMonodromy])
  | succ n ih =>
    rw [Canon.shearProd_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Canon.coe_T_zpow_mul_S]
    simp [Published2.TorusBundle.cyclicPlumbingMonodromy, List.ofFn_succ, Fin.tail]

end Published2.Links.CyclicPlumbing
