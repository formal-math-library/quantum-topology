import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Trace

/-!
# The two-dimensional non-abelian Lie algebra

The Lie algebra `aff(1)` over a field `K`, with basis `x`, `y` and bracket `[x, y] = y`. It is not
unimodular: the trace of `ad (a x + b y)` is `a`.

* `LieAlgebra.AffOne`: the Lie algebra, on pairs `(a, b)` standing for `a x + b y`.
* `LieAlgebra.AffOne.trace_ad`: the trace of `ad (a, b)` is `a`.
-/

/-- The two-dimensional non-abelian Lie algebra over `K`: a pair `(a, b)` stands for `a x + b y`,
and `[x, y] = y`. -/
def LieAlgebra.AffOne (K : Type*) : Type _ := K × K

namespace LieAlgebra.AffOne

variable {K : Type*} [Field K]

/-- The additive group of `aff(1)` is that of the pairs `(a, b)`. -/
instance : AddCommGroup (AffOne K) := inferInstanceAs (AddCommGroup (K × K))

/-- The `K`-module structure of `aff(1)` is that of the pairs `(a, b)`. -/
instance : Module K (AffOne K) := inferInstanceAs (Module K (K × K))

/-- The Lie ring structure of `aff(1)`, with bracket `[(a, b), (c, d)] = (0, a d - b c)`. -/
instance : LieRing (AffOne K) where
  bracket u v := ((0 : K), u.1 * v.2 - u.2 * v.1)
  add_lie u v w := Prod.ext (zero_add 0).symm
    (show (u.1 + v.1) * w.2 - (u.2 + v.2) * w.1 = u.1 * w.2 - u.2 * w.1 + (v.1 * w.2 - v.2 * w.1) by
      ring)
  lie_add u v w := Prod.ext (zero_add 0).symm
    (show u.1 * (v.2 + w.2) - u.2 * (v.1 + w.1) = u.1 * v.2 - u.2 * v.1 + (u.1 * w.2 - u.2 * w.1) by
      ring)
  lie_self u := Prod.ext rfl (show u.1 * u.2 - u.2 * u.1 = 0 by ring)
  leibniz_lie u v w := Prod.ext (zero_add 0).symm
    (show u.1 * (v.1 * w.2 - v.2 * w.1) - u.2 * 0 =
      0 * w.2 - (u.1 * v.2 - u.2 * v.1) * w.1 + (v.1 * (u.1 * w.2 - u.2 * w.1) - v.2 * 0) by ring)

/-- The Lie algebra structure of `aff(1)` over `K`: the bracket is `K`-linear. -/
instance : LieAlgebra K (AffOne K) where
  lie_smul t u v := Prod.ext (mul_zero t).symm
    (show u.1 * (t * v.2) - u.2 * (t * v.1) = t * (u.1 * v.2 - u.2 * v.1) by ring)

/-- The bracket of `aff(1)`: `[(a, b), (c, d)] = (0, a d - b c)`. -/
theorem lie_def (u v : AffOne K) : ⁅u, v⁆ = ((0 : K), u.1 * v.2 - u.2 * v.1) := rfl

/-- The basis `x = (1, 0)`, `y = (0, 1)` of `aff(1)`. -/
noncomputable def basis (K : Type*) [Field K] : Module.Basis (Fin 2) K (AffOne K) :=
  Module.Basis.finTwoProd K

/-- The trace of `ad (a, b)` on `aff(1)` is `a`. -/
theorem trace_ad (a b : K) :
    LinearMap.trace K (AffOne K) (LieAlgebra.ad K (AffOne K) (show AffOne K from (a, b))) = a := by
  rw [LinearMap.trace_eq_matrix_trace K (basis K), Matrix.trace_fin_two]
  have h0 : basis K 0 = ((1 : K), (0 : K)) := Module.Basis.finTwoProd_zero K
  have h1 : basis K 1 = ((0 : K), (1 : K)) := Module.Basis.finTwoProd_one K
  have hr : ∀ (v : AffOne K) (i : Fin 2), (basis K).repr v i = ![v.1, v.2] i := fun v i => by
    fin_cases i <;> rfl
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hr, hr, h0, h1]
  change (0 : K) + (a * 1 - b * 0) = a
  ring

end LieAlgebra.AffOne
