import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Field

/-!
# Large surgeries and `A⁺ₛ`

The quotient complex `A⁺ₛ` has over each generator `v` one basis element for each `n ≥ 0`, at the
place `a = n + min 0 (s - A v)`.  A map of bounded level from a complex on as many generators
lowers this `n`, and its part that keeps it is given by the coefficients of `U ^ max 0 (A v - s)`,
the map onto the hook.  When that is bijective so is the map onto `A⁺ₛ`: this is the large surgery
isomorphism for the plus flavour.
-/

noncomputable section

namespace FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

open Finsupp

variable {G X : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {A : G → ℤ} {s : ℤ} {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)}

/-- The part of `f` onto the hook of `s`: over `v` the coefficient of `U ^ max 0 (A v - s)`. -/
def hookPart (f : (X →₀ FU) →ₗ[FU] (G →₀ FU)) (A : G → ℤ) (s : ℤ) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun x => (f (single x 1)).sum fun v p =>
    single v (p.coeff (single 0 (A v - s).toNat))

/-- The entries of the part onto the hook. -/
theorem hookPart_single (x : X) (v : G) :
    hookPart f A s (single x 1) v = (f (single x 1) v).coeff (single 0 (A v - s).toNat) := by
  classical
  rw [hookPart, linearCombination_single, one_smul, Finsupp.sum_apply]
  refine (Finsupp.sum_eq_single v (fun w _ hw => ?_) fun _ => ?_).trans single_eq_same
  · exact single_eq_of_ne hw.symm
  · simp

end FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

end
