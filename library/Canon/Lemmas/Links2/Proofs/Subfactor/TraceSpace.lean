import Canon.Other.Proofs.Subfactor.L2
import Canon.Published2.GNS
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Hilbert space of the trace of a finite von Neumann algebra

The proofs on subfactors take the Hilbert space `L²(M)` of a finite von Neumann algebra `M`, given
without a space as a C*-algebra with a trace. The trace is an official tracial state, and `L²(M)`
with its map from `M` and with the left and the right action of `M` is the official
Gelfand–Naimark–Segal space of this state.

## Main definitions and results

* `Published2.Links.Subfactor.traceState M`: the trace of `M` as an official tracial state.
* `Published2.Links.Subfactor.l2Equiv M`: the isomorphism of the two Hilbert spaces.
* `l2Equiv_toL2`, `l2Equiv_leftMul`, `l2Equiv_rightMul`: it respects the map from `M` and both
  actions.
* `Published2.Links.Subfactor.existsUnique_l2Equiv`: it is the only isomorphism that respects the
  maps from `M`.
-/

open scoped ComplexOrder InnerProductSpace
open Canon FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.Subfactor

variable (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

private theorem tr_star_mul_self_eq (a : M) : tr (star a * a) = ((‖toL2 a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_toL2, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The trace of a finite von Neumann algebra as an official tracial state of its `*`-algebra. -/
def traceState : TracialState M where
  toLinearMap := tr
  nonneg := tr_star_mul_self_nonneg
  bounded a := ⟨‖a‖ ^ 2, fun b ↦ by
    rw [tr_star_mul_self_eq, tr_star_mul_self_eq, ← Complex.ofReal_mul, Complex.real_le_real,
      ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toL2_mul_le a b) 2⟩
  map_one := tr_one
  map_mul_comm := tr_mul_comm

@[simp]
theorem traceState_apply (a : M) : traceState M a = tr a :=
  rfl

private theorem norm_toL2_eq (a : M) : ‖(traceState M).toL2 a‖ = ‖toL2 a‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    AdmissibleFunctional.inner_toL2, inner_toL2, traceState_apply]

/-- The Hilbert space `L²(M)` of the proofs is the official Gelfand–Naimark–Segal space of the
trace. -/
noncomputable def l2Equiv : L2 M ≃ₗᵢ[ℂ] (traceState M).L2 :=
  (LinearEquiv.refl ℂ M).extendOfIsometry toL2 (traceState M).toL2 denseRange_toL2
    (traceState M).denseRange_toL2 (norm_toL2_eq M)

/-- The isomorphism of the two Hilbert spaces sends the vector of an element to the official vector
of this element. -/
@[simp]
theorem l2Equiv_toL2 (a : M) : l2Equiv M (toL2 a) = (traceState M).toL2 a :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ a

/-- The isomorphism of the two Hilbert spaces carries left multiplication by an element to the
official left multiplication. -/
theorem l2Equiv_leftMul (a : M) (ξ : L2 M) :
    l2Equiv M (leftMul a ξ) = (traceState M).leftMul a (l2Equiv M ξ) :=
  denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by simp

/-- The isomorphism of the two Hilbert spaces carries right multiplication by an element to the
official right multiplication. -/
theorem l2Equiv_rightMul (b : M) (ξ : L2 M) :
    l2Equiv M (rightMul b ξ) = ((traceState M).rightMul b).unop (l2Equiv M ξ) :=
  denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ by simp

/-- There is exactly one isomorphism from the Hilbert space `L²(M)` of the proofs to the official
one that respects the maps from `M`. -/
theorem existsUnique_l2Equiv :
    ∃! e : L2 M ≃ₗᵢ[ℂ] (traceState M).L2, ∀ a, e (toL2 a) = (traceState M).toL2 a :=
  ⟨l2Equiv M, l2Equiv_toL2 M, fun e he ↦ LinearIsometryEquiv.ext fun ξ ↦
    denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ by
      rw [he, l2Equiv_toL2]⟩

end Published2.Links.Subfactor
