/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.HighestLevel
import Canon.Lemmas.KTheory.Transgression.TwistingMonodromy

/-!
# The level of a twisting whose class is a transgression

## Main results

* `Supplements.hasLevel_of_hasTwistingClass`: the level of a twisting whose class is the
  transgression of a class of the classifying space is given by the coordinates of the latter.
-/

open AlgebraicTopology CategoryTheory KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling
  QuantumGroup TopGSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Supplements

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {k : J → ℤ}

omit [CompactSpace G] in
/-- A homomorphism of the circle to a group of matrices whose matrices are exponentials is
continuous. -/
theorem continuous_of_toMatrix_exp {σ : Circle →* G} {A : Matrix n n ℂ}
    (h : ∀ t : ℝ, toMatrix G (σ (Circle.exp t)) = NormedSpace.exp ((t * Complex.I : ℂ) • A)) :
    Continuous σ := by
  have hq : Topology.IsQuotientMap Circle.exp :=
    (IsOpenQuotientMap.mk Circle.exp_surjective Circle.exp.continuous
      isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap
  refine hq.continuous_iff.2 (continuous_induced_rng.2 (continuous_induced_rng.2 ?_))
  refine Continuous.congr (f := fun t : ℝ => NormedSpace.exp ((t * Complex.I : ℂ) • A)) ?_
    fun t => (h t).symm
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).comp (by fun_prop)

/-- **The level of a twisting whose class is the transgression** of a class with the coordinates `k`
is `k`. -/
theorem hasLevel_of_hasTwistingClass
    (hT : ∀ x, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G))
    {EG : TopGSpace G} (hEG : IsUniversalFree G EG)
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
    (hlam : HasLevelCoordinates φ H C e EG lam k)
    (h : HasTwistingClass τ EG (transgression EG hEG 3 lam)) : HasLevel φ H C e τ k := by
  refine hasLevel_of_highestCircles hlam.isCompactForm hlam.isFactorDecomposition hT
    fun j c hcj S w hw y => ?_
  obtain ⟨σ, hσ, hm⟩ := hlam.exists_circle j
  obtain rfl : c = fun s => σ (Circle.exp (2 * Real.pi * s)) := funext fun s => by
    refine toMatrix_injective ((hcj s).trans (Eq.trans ?_ (hσ (2 * Real.pi * s)).symm))
    push_cast
    convert rfl
  exact monodromy_of_hasTwistingClass hEG h (continuous_of_toMatrix_exp hσ) hm S hw y

end Supplements
