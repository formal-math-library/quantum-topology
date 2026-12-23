/-
Multiplicativity on the invariants fixes the even coefficients of a Duflo-type power series.
-/
import Canon.Lemmas.LieSuper.Duflo.DufloMap
import Canon.Lemmas.LieSuper.Duflo.Gl11Multiplicative

/-!
# Multiplicativity of `χ ∘ ∂_{J_a}` fixes the even coefficients of `a`

Let `a` be a power series over a field `k` of characteristic zero and `J_a` the exponential of
`x ↦ ∑ₙ aₙ str ((ad x)ⁿ)`.  If `χ ∘ ∂_{J_a}` is multiplicative on the invariants of `S(s)` for
every finite-dimensional Lie superalgebra `s`, then the even coefficients of `a` from degree two
on are the modified Bernoulli numbers: this is `coeff_eq_modifiedBernoulli_of_mul`, obtained from
the case `s = gl(1|1)`, `coeff_eq_modifiedBernoulli_of_family`.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping

universe u

/-- If, for a power series `a`, the map `χ ∘ ∂_{J_a}` is multiplicative on the invariants of
`S(s)` for every finite-dimensional Lie superalgebra `s` over `k` (it is enough to have this for
`gl(1|1)`), then the even coefficients of `a` from degree two on are the modified Bernoulli
numbers. -/
theorem coeff_eq_modifiedBernoulli_of_mul {k : Type u} [Field k] [CharZero k]
    (a : PowerSeries k)
    (H : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (s : LieSuperalgebraB k W) (x y : Sym s), x ∈ symmetricInvariants s →
      y ∈ symmetricInvariants s →
      dufloMapOf s a (x * y) = dufloMapOf s a x * dufloMapOf s a y)
    {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    PowerSeries.coeff n a = (modifiedBernoulli n : k) := by
  refine coeff_eq_modifiedBernoulli_of_family a
    (fun n => (if n = 0 then (0 : k) else PowerSeries.coeff n a) •
      ((gl11 k).supertrace ∘ₗ adPow (gl11 k) n))
    (fun l => by rw [if_neg (Nat.succ_ne_zero l)]) (by simp) (fun x hx y hy => ?_) hn h2
  have h := H (Fin 4 → k) (gl11 k) x y hx hy
  rw [dufloMapOf, dufloSqrtOf, UniversalEnveloping.ofConv_cexp] at h
  exact h

end Duflo

end LieSuper
