import Canon.Lemmas.Jacobi.MercedesInjective
import Canon.Lemmas.LieSuper.Ladder.Equiv
import Canon.Lemmas.LieSuper.Ladder.DTwoOneKilling
import Canon.Lemmas.LieSuper.Ladder.DTwoOneLadder
import Canon.Lemmas.LieSuper.Ladder.Tensor
import Canon.Lemmas.LieSuper.Ladder.Vanishing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A `D(2,1;α)` on which the character of Vogel's element is not zero

A simple Lie superalgebra `g₀` of finite dimension that is isomorphic to `D(2,1;α)` with
`α ≠ 0, -1` is basic simple. Carrying `g₀` and a form that metrizes it to the lift of the
underlying module to a higher universe keeps all of this and keeps the character of Vogel's
algebra `Λ`. So an element of `Λ` whose character is nonzero on `g₀` has a nonzero character on
a basic simple Lie superalgebra isomorphic to `D(2,1;α)` in every higher universe.

The Killing form of `D(2,1;2)` is zero and its ladder operators with three and five rungs have
the values `-9 s ^ 3` and `-63 s ^ 5` with `s ≠ 0`, so the character of `vogelU` does not
vanish on it.

## Main results

* `LieSuperalgebraB.IsDTwoOneAlpha.isBasicSimple`: a simple finite-dimensional `D(2,1;α)` with
  `α ≠ 0, -1` is basic simple.
* `LieSuperalgebraB.IsDTwoOneAlpha.of_isIsomorphic`: being isomorphic to `D(2,1;α)` passes along
  isomorphisms.
* `LieSuperalgebraB.IsDTwoOneAlpha.exists_ulift_vogelCharacter_ne_zero`: the copy in a higher
  universe.
* `LieSuperalgebraB.exists_isDTwoOneAlpha_vogelCharacter_vogelU_ne_zero`: a basic simple
  `D(2,1;2)` with a metrizing form for which the character of `vogelU` is not zero.
* `Jacobi.Lambda.vogelU_ne_zero`, `Jacobi.mercedesAct_vogelU_ne_zero`: hence `vogelU` is not
  zero in `Λ`, and neither is the closed diagram obtained by inserting it in the Mercedes-Benz
  diagram.
-/

universe u v w

namespace LieSuperalgebraB

/-- A Lie superalgebra isomorphic to one that is isomorphic to `D(2,1;α)` is isomorphic to
`D(2,1;α)`. -/
theorem IsDTwoOneAlpha.of_isIsomorphic {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L]
    [Module R L] {L' : Type*} [AddCommGroup L'] [Module R L'] {g : LieSuperalgebraB R L}
    {g' : LieSuperalgebraB R L'} {α : R} (h : g.IsDTwoOneAlpha α) (hiso : g.IsIsomorphic g') :
    g'.IsDTwoOneAlpha α :=
  IsSubquotientOf.of_isIsomorphic h hiso

variable {K : Type v} [Field K] [IsAlgClosed K] [CharZero K] {L₀ : Type w} [AddCommGroup L₀]
  [Module K L₀] {g₀ : LieSuperalgebraB K L₀} {α : K}

/-- A simple Lie superalgebra of finite dimension that is isomorphic to `D(2,1;α)` with
`α ≠ 0` and `α ≠ -1` is basic simple. -/
theorem IsDTwoOneAlpha.isBasicSimple [FiniteDimensional K L₀] (hD : g₀.IsDTwoOneAlpha α)
    (hs : g₀.IsSimple) (hα0 : α ≠ 0) (hα1 : α ≠ -1) : g₀.IsBasicSimple :=
  ⟨inferInstance, hs, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, hα0, hα1, hD⟩))))⟩

/-- **A copy in a higher universe.** Let `g₀` be a simple Lie superalgebra of finite dimension,
isomorphic to `D(2,1;α)` with `α ≠ 0, -1` and metrized by `B₀`, and let `x` be an element of
Vogel's algebra `Λ` whose character on `g₀` is not zero. Then in every higher universe there
is a basic simple Lie superalgebra isomorphic to `D(2,1;α)`, with a form that metrizes it, on
which the character of `x` is not zero. -/
theorem IsDTwoOneAlpha.exists_ulift_vogelCharacter_ne_zero [Algebra ℚ K]
    [FiniteDimensional K L₀] {B₀ : LinearMap.BilinForm K L₀} (hD : g₀.IsDTwoOneAlpha α)
    (hs : g₀.IsSimple) (hα0 : α ≠ 0) (hα1 : α ≠ -1) (hB : g₀.IsMetrized B₀) {x : Jacobi.Lambda}
    (hx : g₀.vogelCharacter B₀ x ≠ 0) :
    ∃ (L : Type (max u w)) (_ : AddCommGroup L) (_ : Module K L) (g : LieSuperalgebraB K L)
      (B : LinearMap.BilinForm K L) (α : K),
      g.IsBasicSimple ∧ g.IsDTwoOneAlpha α ∧ g.IsMetrized B ∧ g.vogelCharacter B x ≠ 0 := by
  obtain ⟨g', e, hp, hb⟩ := exists_isIsomorphic_ulift.{u} g₀
  have hiso : g₀.IsIsomorphic g' := ⟨e, hp, hb⟩
  refine ⟨ULift.{u} L₀, inferInstance, inferInstance, g',
    B₀.comp (e.symm : ULift.{u} L₀ →ₗ[K] L₀) (e.symm : ULift.{u} L₀ →ₗ[K] L₀), α,
    (hD.isBasicSimple hs hα0 hα1).of_isIsomorphic hiso, hD.of_isIsomorphic hiso,
    hB.of_linearEquiv e hp hb, ?_⟩
  rw [vogelCharacter_comp_symm B₀ e hp hb]
  exact hx

/-- **A `D(2,1;α)` on which the character of Vogel's element is not zero.** Over an
algebraically closed field of characteristic zero, in every universe at least as large as that
of the field, there are a basic simple Lie superalgebra isomorphic to `D(2,1;2)` and a form
that metrizes it for which the character of `vogelU` is not zero. -/
theorem exists_isDTwoOneAlpha_vogelCharacter_vogelU_ne_zero [Algebra ℚ K] :
    ∃ (L : Type (max u v)) (_ : AddCommGroup L) (_ : Module K L) (g : LieSuperalgebraB K L)
      (B : LinearMap.BilinForm K L) (α : K),
      g.IsBasicSimple ∧ g.IsDTwoOneAlpha α ∧ g.IsMetrized B ∧
        g.vogelCharacter B Jacobi.Lambda.vogelU ≠ 0 := by
  obtain ⟨L₀, _, _, _, g₀, B₀, s, hs, hD, hB, hs0, h3, h5⟩ :=
    exists_isDTwoOneAlpha_two_hasLadderValue (K := K)
  have h21 : (2 : K) ≠ -1 := fun h => three_ne_zero (α := K) (by linear_combination h)
  have hX3 : g₀.vogelCharacter B₀ (Jacobi.Lambda.X 3) = -9 * s ^ 3 :=
    h3.vogelCharacter_eq hB hs (Jacobi.Lambda.X 3) fun _ w a => diagramTensor_vogelX hB w 3 a
  have hX5 : g₀.vogelCharacter B₀ (Jacobi.Lambda.X 5) = -63 * s ^ 5 :=
    h5.vogelCharacter_eq hB hs (Jacobi.Lambda.X 5) fun _ w a => diagramTensor_vogelX hB w 5 a
  exact hD.exists_ulift_vogelCharacter_ne_zero.{u} hs two_ne_zero h21 hB
    (vogelCharacter_vogelU_ne_zero hB hs hD.supertrace_bracket_comp_bracket hs0 hX3 hX5)

end LieSuperalgebraB

namespace Jacobi

open LieSuperalgebraB

/-- Vogel's element `vogelU` of `Λ` is not zero: its character on a simple metrized Lie
superalgebra isomorphic to `D(2,1;2)` is not zero. -/
theorem Lambda.vogelU_ne_zero : Lambda.vogelU ≠ 0 := by
  obtain ⟨L₀, _, _, _, g₀, B₀, s, hs, hD, hB, hs0, h3, h5⟩ :=
    exists_isDTwoOneAlpha_two_hasLadderValue (K := AlgebraicClosure ℚ)
  have hX3 : g₀.vogelCharacter B₀ (Lambda.X 3) = -9 * s ^ 3 :=
    h3.vogelCharacter_eq hB hs (Lambda.X 3) fun _ w a => diagramTensor_vogelX hB w 3 a
  have hX5 : g₀.vogelCharacter B₀ (Lambda.X 5) = -63 * s ^ 5 :=
    h5.vogelCharacter_eq hB hs (Lambda.X 5) fun _ w a => diagramTensor_vogelX hB w 5 a
  have hne := vogelCharacter_vogelU_ne_zero hB hs hD.supertrace_bracket_comp_bracket hs0 hX3 hX5
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple hB hs
  intro h0
  rw [h0, ← hχ, map_zero] at hne
  exact hne rfl

/-- The closed diagram obtained from the Mercedes-Benz diagram by inserting Vogel's element
`vogelU` at its trivalent vertex is not zero. -/
theorem mercedesAct_vogelU_ne_zero : mercedesAct Lambda.vogelU ≠ 0 := fun h =>
  Lambda.vogelU_ne_zero (mercedesAct_injective (h.trans (map_zero mercedesAct).symm))

end Jacobi
