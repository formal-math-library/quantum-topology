import Canon.KLR.RedStrandInduction

/-!
# Values of the homomorphism that adds a red strand

The homomorphism `KLR.TensorProductAlgebra.redStrandFunctors.hom : T^{λ⁻}_ν → T^λ_ν` sends the
class of a diagram of `T̃^{λ⁻}` to the class of the diagram with one more red strand on the
right, and the idempotent of a triple to the idempotent of the triple with one more red strand.
-/

universe u v

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

/-- The homomorphism that adds a red strand sends the class of a diagram of `T̃^{λ⁻}` to the
class of the diagram with one more red strand. -/
@[simp]
theorem redStrandFunctors.hom_mk (x : StendhalAlgebra Q (Fin.init lam) ν) :
    redStrandFunctors.hom Q lam ν (mk Q (Fin.init lam) x) =
      mk Q lam (StendhalAlgebra.addRed Q lam x) :=
  KLRAlgebra.quotLift_mk (Rel Q (Fin.init lam) ν) _ _ x

/-- The homomorphism that adds a red strand sends the idempotent `e(s)` to the idempotent of
the triple with one more red strand. -/
@[simp]
theorem redStrandFunctors.hom_idem (s : StendhalTriple (Fin.init lam) ν) :
    redStrandFunctors.hom Q lam ν (idem Q (Fin.init lam) s) = idem Q lam (s.addRed lam) := by
  rw [idem, redStrandFunctors.hom_mk, StendhalAlgebra.addRed_idem]
  rfl

end TensorProductAlgebra

end KLR
