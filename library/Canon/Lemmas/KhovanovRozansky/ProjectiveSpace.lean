/-
The algebra of Khovanov and Rozansky is the cohomology ring of a complex projective space.
-/
import Canon.Lemmas.ComplementaryLemmas.ProjectiveSpace.Truncated
import Canon.Lemmas.KhovanovRozansky.CohomologyRingGrading

/-!
# The cohomology ring of a complex projective space

The graded algebra `ℚ[X]/(Xⁿ)` of Khovanov and Rozansky is the rational singular cohomology ring of
the complex projective space `ℂP^{n-1}` of lines in `ℂⁿ`.
-/

open AlgebraicTopology
open scoped DirectSum LinearAlgebra.Projectivization

namespace KhovanovRozansky.CohomologyRing

/-- **The algebra `A` is the rational cohomology ring** of the space `ℂP^{n-1}` of lines in `ℂⁿ`,
with its grading. -/
theorem exists_algEquiv_singularCohomology {n : ℕ} (hn : 0 < n) :
    ∃ e : (CohomologyRing n).1 ≃ₐ[ℚ] ⨁ d, singularCohomologyB ℚ (ℙ ℂ (Fin n → ℂ)) ℚ d,
      ∀ (d : ℕ) a, a ∈ (CohomologyRing n).2.1.1 d ↔ ∃ c, e a = DirectSum.of _ d c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  obtain ⟨e, he⟩ := ComplementaryLemmas.ProjectiveSpace.exists_algEquiv m ℚ
  obtain ⟨y, hy, hb⟩ := ComplementaryLemmas.ProjectiveSpace.exists_powers m ℚ
  have key (r : ℚ) (i : ℕ) : e (r • X (m + 1) ^ i) = DirectSum.of _ (2 * i) (r • y i) := by
    rw [map_smul, map_pow, DirectSum.of_smul, ← hy, ← he]
    rfl
  refine ⟨e, fun d a => ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · obtain ⟨r, i, hi, rfl⟩ | rfl := eq_smul_X_pow_or_eq_zero h
    · obtain rfl : 2 * i = d := by omega
      exact ⟨_, key r i⟩
    · exact ⟨0, (map_zero e).trans (map_zero _).symm⟩
  · by_cases hd : ∃ i ≤ m, d = 2 * i
    · obtain ⟨i, hi, rfl⟩ := hd
      obtain ⟨r, rfl⟩ := (hb i hi).2 c
      rw [e.injective (hc.trans (key r i).symm), Nat.cast_mul]
      exact Submodule.smul_mem _ r (X_pow_mem (m + 1) i)
    · push Not at hd
      have := ComplementaryLemmas.ProjectiveSpace.subsingleton_of_forall_ne m ℚ hd
      obtain rfl := Subsingleton.elim c 0
      rw [e.injective (hc.trans ((map_zero _).trans (map_zero e).symm))]
      exact Submodule.zero_mem _

end KhovanovRozansky.CohomologyRing
