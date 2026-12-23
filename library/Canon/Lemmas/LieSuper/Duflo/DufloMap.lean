import Canon.Lemmas.LieSuper.Duflo.TanExp
import Canon.Lemmas.LieSuper.Duflo.TraceEval
import Canon.KashiwaraVergne.Tder

/-!
# The Duflo-type map of a power series

For a power series `a` in one variable and a Lie superalgebra `g` on a finite-dimensional space,
`dufloLogOf g a` is the functional `x ↦ ∑_{n ≥ 1} aₙ str ((ad x)ⁿ)` on `S(g)`, `dufloSqrtOf g a`
is its convolution exponential `J_a`, and `dufloMapOf g a = χ ∘ ∂_{J_a}` is the composite of the
differential operator of `J_a` with the symmetrization map.  For the power series of the
modified Bernoulli numbers and a metrized `g` this is the Duflo–Kirillov map.

`jacOf s hs D δ` is the functional `-∑ₘ δ ∘ D ^ m / (m + 1)!` attached to an operator `D` that
lowers the degree and a functional `δ`; for the coderivation of a tangential derivation `u` and
minus its divergence it is the value of the Jacobian cocycle of `u`.
-/

namespace LieSuper
namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The functional `-∑ₘ δ ∘ D ^ m / (m + 1)!` of an operator `D` that lowers the degree and a
functional `δ`. -/
noncomputable def jacOf {W : Type*} [AddCommGroup W] [Module k W] (s : LieSuperalgebraB k W)
    (hs : s.bracket = 0) (D : Module.End k (UniversalEnveloping s))
    (δ : UniversalEnveloping s →ₗ[k] k) : UniversalEnveloping s →ₗ[k] k :=
  byDegree s hs fun n => ∑ m ∈ Finset.Iic n, ((m + 1).factorial : k)⁻¹ • ((-δ) ∘ₗ D ^ m)

/-- The logarithm of the Duflo-type power series of a power series `a` in one
variable: `x ↦ ∑_{n ≥ 1} aₙ str ((ad x)ⁿ)`, as a functional on `S(g)`. -/
noncomputable def dufloLogOf (a : PowerSeries k) : Sym g →ₗ[k] k :=
  byDegree (ab g) (ab_bracket g) fun n =>
    (if n = 0 then (0 : k) else PowerSeries.coeff n a) • (g.supertrace ∘ₗ adPow g n)

/-- The Duflo-type functional `J_a` of a power series `a`: the convolution exponential of
`dufloLogOf g a`. -/
noncomputable def dufloSqrtOf (a : PowerSeries k) : Sym g →ₗ[k] k :=
  (cexp (ab g) (ab_bracket g) (WithConv.toConv (dufloLogOf g a))).ofConv

/-- The Duflo-type map `χ ∘ ∂_{J_a}` of a power series `a`. -/
noncomputable def dufloMapOf (a : PowerSeries k) : Sym g →ₗ[k] UniversalEnveloping g :=
  symmetrization g ∘ₗ diffOp g (dufloSqrtOf g a)

end Duflo
end LieSuper
