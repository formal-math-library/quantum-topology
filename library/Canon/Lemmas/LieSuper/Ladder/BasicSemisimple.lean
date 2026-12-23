import Canon.LieSuper.Classical
import Canon.Lemmas.LieSuper.Ladder.BasicSimple
import Canon.Lemmas.LieSuper.Ladder.DirectSum
import Canon.Lemmas.LieSuper.Ladder.DTwoOneKilling

/-!
# The weight systems of the direct sums of basic simple Lie superalgebras on `u · t₁`

Let `u` be an element of Vogel's algebra `Λ` whose character vanishes for every basic simple Lie
superalgebra other than the `D(2,1;α)`. The weight systems of a direct sum of basic simple Lie
superalgebras vanish on `u · t₁`, the vertex action of `u` on the Mercedes-Benz diagram `t₁`:
the weight system of a direct sum is the sum over the summands of the character at `u` times the
weight system on `t₁`, and the weight systems of `D(2,1;α)` vanish on `t₁` since its Killing
form is zero.

## Main results

* `LieSuperalgebraB.weightSystem_mercedesAct_eq_zero_of_isBasicSemisimple`: the weight systems
  of the zero Lie superalgebra and of the direct sums of basic simple Lie superalgebras vanish on
  `u · t₁`.
* `LieSuperalgebraB.weightSystem_mercedesAct_vogelU`: the case of Vogel's element `vogelU`.
-/

universe u v

namespace LieSuperalgebraB

open Jacobi

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℚ K] {L : Type v}
  [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K}

/-- **The weight systems of the direct sums of basic simple Lie superalgebras on `u · t₁`.** Let
`u` be an element of `Λ` whose character vanishes for every basic simple Lie superalgebra that
is not isomorphic to any `D(2,1;α)`, with every form that metrizes it. Then the weight system of
every representation of a Lie superalgebra `g` of finite dimension that is zero or a direct sum
of basic simple Lie superalgebras, metrized by a form `B`, vanishes on `u · t₁`, the vertex
action of `u` on the Mercedes-Benz diagram: a summand that is not a `D(2,1;α)` contributes the
value of its character at `u`, which is zero, and the weight systems of a summand `D(2,1;α)`
vanish on `t₁` because its Killing form is zero. -/
theorem weightSystem_mercedesAct_eq_zero_of_isBasicSemisimple [FiniteDimensional K L]
    (u : Lambda)
    (hu : ∀ (V : Type v) [AddCommGroup V] [Module K V] (s : LieSuperalgebraB K V)
      (B' : LinearMap.BilinForm K V), s.IsBasicSimple → (¬∃ α : K, s.IsDTwoOneAlpha α) →
      s.IsMetrized B' → s.vogelCharacter B' u = 0)
    (hg : Subsingleton L ∨ g.IsBasicSemisimple) (h : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) : g.weightSystem ℚ B ε ρ (mercedesAct u) = 0 := by
  rcases hg with hsub | ⟨n, V, _, _, s, hs, e, hp, hb⟩
  · exact weightSystem_mercedesAct_of_subsingleton u
  · refine weightSystem_mercedesAct_eq_zero_of_forall s (fun k => (hs k).2.1) e hp hb h hρ u
      fun k => ?_
    by_cases hD : ∃ α : K, (s k).IsDTwoOneAlpha α
    · obtain ⟨α, hα⟩ := hD
      exact Or.inr hα.supertrace_bracket_comp_bracket
    · exact Or.inl (hu (V k) (s k) _ (hs k) hD
        (IsMetrized.comp_symm_single s (fun k => (hs k).2.1) e hp hb h k))

/-- **The weight systems of the direct sums of basic simple Lie superalgebras vanish on
`vogelU · t₁`.** The weight system of every representation of a Lie superalgebra of finite
dimension that is zero or a direct sum of basic simple Lie superalgebras, metrized by a form,
vanishes on the vertex action of Vogel's element `vogelU` on the Mercedes-Benz diagram: the
character of `vogelU` vanishes for every basic simple Lie superalgebra other than the
`D(2,1;α)`. -/
theorem weightSystem_mercedesAct_vogelU [FiniteDimensional K L]
    (hg : Subsingleton L ∨ g.IsBasicSemisimple) (h : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) : g.weightSystem ℚ B ε ρ (mercedesAct Lambda.vogelU) = 0 :=
  weightSystem_mercedesAct_eq_zero_of_isBasicSemisimple Lambda.vogelU
    (fun _ _ _ _ _ hs hD h' => hs.vogelCharacter_vogelU hD h') hg h hρ

end LieSuperalgebraB
