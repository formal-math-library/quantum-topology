import Canon.Lemmas.Jacobi.VogelElement

/-!
# Vogel's elements `t` and `x_k`: the proofs' versions and the official ones

Officially the triangle `t` and the ladders `x_k` are elements of the space `X³` of connected
diagrams with three numbered legs modulo AS and IHX. The proofs use them as elements `Lambda.T` and
`Lambda.X k` of Vogel's algebra `Λ`, the antisymmetric part of `X³`. The inclusion of `Λ` in `X³`
sends the second to the first, and so determines them.

## Main results

* `Published2.Links.Vogel.inclusion_T`: the triangle.
* `Published2.Links.Vogel.inclusion_X`: the ladders.
-/

open Jacobi

namespace Published2.Links.Vogel

/-- Vogel's algebra `Λ` is a part of the space `X³` of connected diagrams with three legs. -/
theorem lambda_le_connSubmodule : Lambda ≤ connSubmodule ℚ (Fin 3) := fun _ h => h.1

/-- **The element `t` of Vogel's algebra is the official `t`**: the inclusion of `Λ` in `X³`, which
is injective, sends the one to the other. -/
theorem inclusion_T : Submodule.inclusion lambda_le_connSubmodule Lambda.T = vogelT := rfl

/-- **The element `x_k` of Vogel's algebra is the official `x_k`**: the inclusion of `Λ` in `X³`,
which is injective, sends the one to the other. -/
theorem inclusion_X (k : ℕ) :
    Submodule.inclusion lambda_le_connSubmodule (Lambda.X k) = vogelX k := rfl

end Published2.Links.Vogel
