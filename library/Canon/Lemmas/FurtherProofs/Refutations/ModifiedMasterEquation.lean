/-
The printed modified quantum master equation of BF-like theories, as we read and formalise it, fails in Lean.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Failure
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Failure

/-!
# The printed modified quantum master equation, as we formalise it, fails in Lean

The published claim says: on every compact oriented `d`-manifold, `d ≥ 1`, with boundary split into
two parts, for every interaction `V(A, B)` with the classical master equation and every gauge
fixing, the state solves `(ħ² Δ + Ω₀ + Ω_pert) ψ = 0` as soon as the graphs with a short loop and
the interior faces where more than two bulk vertices meet contribute zero.

It is false for `d = 1`. For `d = 3`, the wider claim is false: it puts the short-loop condition in place of the source's unimodularity.  What is missing is a condition on the faces where *two*
bulk vertices meet that are joined by more than one edge: the classical master equation cancels
those with one edge alone.

**The witness for `d = 1`.**  Take the interval with coordinate `t`, its left end in the
`A`-representation and its right end in the `B`-representation.  There are no residual fields, so
`Δ = 0`, and the propagator is a step function.  For a coefficient space of dimension six let

`V = A⁰ A¹ A² B₃ B₄ + dt B₀ (A¹ B₁ - A³ B₃) (A² B₂ - A⁴ B₄) A⁵`.

It satisfies the classical master equation, and `∑ ∂²V/∂Aⁱ∂Bᵢ = 0`, so a short loop contributes zero
whatever form it carries.  A face where three or more points of the line meet has a fibre of
positive dimension and an integrand of degree zero there, so it contributes zero.  But
`A⁰ A¹ A² B₃ B₄` and `dt B₀ A¹ B₁ A² B₂ A⁵` can be joined by three edges, and the face where these
two vertices meet is not zero.  In the language of quantum mechanics, the two terms of `V` have
Poisson bracket zero, while the commutator of their operators is `± A¹ A² A⁵ B₃ B₄`.

**The witness for `d = 3`.**  On the flat three-torus let `V = A⁰ B₀ A¹ + A⁰ B₀ B₁`, a cubic
interaction as in split Chern-Simons theory.  It satisfies the classical master equation.  A short
loop contributes zero, as its form has differential zero on the torus, and for a propagator
symmetric up to smooth forms so do the faces of three or more vertices.  Changing the propagator by
a closed form keeps all this, but it changes the second order of `Δ ψ` by a number that is not
zero, so for one of the two propagators the equation fails.

With a condition on the faces of two vertices in these two dimensions the claim is true:
`BVBFV.feynmanState_satisfiesModifiedQME_proved`.

## Main results

* `FurtherProofs.not_modifiedQME_as_printed`: **the printed claim, as we read and formalise it, fails in Lean.**
* `FurtherProofs.not_modifiedQME_dimension_one`: as we read it, it fails for `d = 1`.
* `FurtherProofs.not_modifiedQME_dimension_three`: our formalisation of the wider claim, with the short-loop condition in place of unimodularity, fails in Lean for `d = 3`.
-/

open BVBFV QuantisationTheory.BVBFV

namespace FurtherProofs

/-- **For `d = 1` the printed modified quantum master equation, as we formalise it, fails in Lean**, even for unimodular
interactions, where a graph with a short loop contributes zero whatever form the loop carries. -/
theorem not_modifiedQME_dimension_one :
    ¬ ∀ (P : PolarisedManifold 0) {ι : Type} [Fintype ι] [DecidableEq ι]
      (V : Interaction 0 P.M ι), V.SatisfiesCME → V.IsUnimodular →
      ∀ (gf : GaugeFixing P) (c : ResidualBases gf),
        HiddenFacesVanishBeyondTwo V c.gaugeData →
          SolvesModifiedQME V c
            (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) := by
  obtain ⟨P, gf, c, V, hcme, huni, -, hhidden, hfail⟩ :=
    TwoVertexNeeded.exists_not_solvesModifiedQME
  exact fun h => hfail (h P V hcme huni gf c (hiddenFacesVanishBeyondTwo_of_integral hhidden))

/-- **For `d = 3`, with the short-loop condition in place of unimodularity, our formalisation of the modified quantum master equation fails in Lean.** -/
theorem not_modifiedQME_dimension_three :
    ¬ ∀ (P : PolarisedManifold 2) {ι : Type} [Fintype ι] [DecidableEq ι]
      (V : Interaction 2 P.M ι), V.SatisfiesCME →
      ∀ (gf : GaugeFixing P) (c : ResidualBases gf),
        ShortLoopsContributeZero V c.gaugeData → HiddenFacesVanishBeyondTwo V c.gaugeData →
          SolvesModifiedQME V c
            (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) := by
  obtain ⟨P, gf, c, V, hcme, -, hloop, hhidden, hfail⟩ :=
    TwoVertexThree.exists_not_solvesModifiedQME
  exact fun h => hfail (h P V hcme gf c hloop (hiddenFacesVanishBeyondTwo_of_integral hhidden))

/-- **The modified quantum master equation, as we read and formalise it, fails in Lean.**  It is
not true that, for every `d = n + 1 ≥ 1`, every compact oriented `d`-manifold `P` with polarised
boundary, every interaction `V` of a BF-like theory on it with the classical master equation,
every gauge fixing and all coordinates on the residual fields, the state solves
`(ħ² Δ + Ω₀ + Ω_pert) ψ = 0` if (i) the graphs with a short loop contribute zero and (ii) the
faces where more than two bulk vertices collapse in the interior contribute zero. -/
theorem not_modifiedQME_as_printed :
    ¬ ∀ {n : ℕ} (P : PolarisedManifold n) {ι : Type} [Fintype ι] [DecidableEq ι]
      (V : Interaction n P.M ι), V.SatisfiesCME →
      ∀ (gf : GaugeFixing P) (c : ResidualBases gf),
        ShortLoopsContributeZero V c.gaugeData → HiddenFacesVanishBeyondTwo V c.gaugeData →
          SolvesModifiedQME V c
            (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) :=
  fun h => not_modifiedQME_dimension_three fun P => h P

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
