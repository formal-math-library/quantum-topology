import Canon.Jacobi.KnotSeries
import Canon.Lemmas.LieSuper.Ladder.BasicSemisimple
import Canon.Lemmas.LieSuper.Universal.DirectSum

/-!
# The universal weight systems of the direct sums of basic simple Lie superalgebras on `u · t₁`

## Main results

* `LieSuperalgebraB.closedUniversalWeightSystem_eq_zero_of_mercedesAct_eq`: if the character of an
  element `u` of Vogel's algebra `Λ` is zero for every basic simple Lie superalgebra other than the
  `D(2,1;α)`, then the universal weight system of every direct sum of basic simple Lie superalgebras
  is zero on `u · t₁`.
-/

universe u v

namespace LieSuperalgebraB

open Jacobi

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℚ K] {L : Type v}
  [AddCommGroup L] [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- **The universal weight systems of the direct sums of basic simple Lie superalgebras on
`u · t₁`.** Let the character of `u` vanish for every basic simple Lie superalgebra that is not
isomorphic to any `D(2,1;α)`. Then the universal weight system of a Lie superalgebra that is zero or
a direct sum of basic simple ones is zero on each combination of closed diagrams that gives
`u · t₁`: every linear functional on `U(g)` is zero there. -/
theorem closedUniversalWeightSystem_eq_zero_of_mercedesAct_eq (u : Lambda)
    (hu : ∀ (V : Type v) [AddCommGroup V] [Module K V] (s : LieSuperalgebraB K V)
      (B' : LinearMap.BilinForm K V), s.IsBasicSimple → (¬∃ α : K, s.IsDTwoOneAlpha α) →
      s.IsMetrized B' → s.vogelCharacter B' u = 0)
    (hg : Subsingleton L ∨ g.IsBasicSemisimple) (h : g.IsMetrized B) {ι : Type*} [Fintype ι]
    {t s : ι → ℕ} {D : ∀ i, Diagram (Fin (t i)) (Fin (s i))} {a : ι → ℚ}
    (hD : mercedesAct u = ∑ i, a i • (D i).closedClass ℚ) :
    g.closedUniversalWeightSystem B (∑ i, (a i : K) • (D i).closedClass K) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun η => ?_
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_comp_closedUniversalWeightSystem ℚ g B η
  have h0 : Φ (mercedesAct u) = 0 := by
    rcases hg with hsub | ⟨n, V, _, _, s, hs, e, hp, hb⟩
    · let s (k : Fin 0) : LieSuperalgebraB K (Fin 0 → K) := k.elim0
      exact map_mercedesAct_eq_zero_of_closedUniversalWeightSystem s (fun k => k.elim0) 0
        (fun _ _ _ => Submodule.zero_mem _) (fun _ _ => Subsingleton.elim _ _) h hΦ u
        fun k => k.elim0
    · refine map_mercedesAct_eq_zero_of_closedUniversalWeightSystem s (fun k => (hs k).2.1) e hp hb
        h hΦ u fun k => ?_
      by_cases hD : ∃ α : K, (s k).IsDTwoOneAlpha α
      · obtain ⟨α, hα⟩ := hD
        exact Or.inr hα.supertrace_bracket_comp_bracket
      · exact Or.inl (hu (V k) (s k) _ (hs k) hD
          (IsMetrized.comp_symm_single s (fun k => (hs k).2.1) e hp hb h k))
  have h1 : ∀ i, η (g.closedUniversalWeightSystem B ((D i).closedClass K)) =
      Φ ((D i).closedClass ℚ) := fun i => by
    rw [Diagram.closedClass, Diagram.closedClass]
    split_ifs with hi
    · exact (hΦ _).symm
    · rw [map_zero, map_zero, map_zero]
  rw [← h0, hD, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, h1, smul_eq_mul, Algebra.smul_def, eq_ratCast]

end LieSuperalgebraB
