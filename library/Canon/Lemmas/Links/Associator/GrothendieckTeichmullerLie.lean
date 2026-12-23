import Canon.Published.Associator.GrothendieckTeichmullerLie

/-!
# Homogeneous elements of the Grothendieck–Teichmüller Lie algebra

## Main statements

* `Published.Associator.pair_mem_grt_iff`: the derivations `(0, p)` in the Lie algebra, for a
  homogeneous polynomial `p`.
-/

open KV

namespace Published.Associator

variable {K : Type*} [Field K] [CharZero K]

/-- For a noncommutative polynomial `p`, homogeneous of degree `n`, the derivation `(0, p)` is in the
Grothendieck–Teichmüller Lie algebra exactly when `p` is the polynomial of a Lie polynomial that
satisfies the defining equations. -/
theorem pair_mem_grt_iff {n : ℕ} {p : FreeAlgebra K (Fin 2)}
    (hp : p ∈ FreeAlgebra.gradedPart K (Fin 2) n) :
    ![0, FreeAlgebra.lift K Ass.gen p] ∈ grt K ↔
      ∃ ψ ∈ grtPart K n, FreeLieAlgebra.toFreeAlgebra K (Fin 2) ψ = p := by
  have h (m : ℕ) := Ass.component_lift_gen_of_mem hp m
  constructor
  · rintro ⟨-, ψ, hψ, e⟩
    exact ⟨ψ n, hψ n, (e n).symm.trans ((h n).trans (if_pos rfl))⟩
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨rfl, Pi.single n ψ, fun m => ?_, fun m => (h m).trans ?_⟩
    · rcases eq_or_ne m n with rfl | hm
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hm]
        exact zero_mem _
    · rcases eq_or_ne m n with rfl | hm
      · rw [if_pos rfl, Pi.single_eq_same]
      · rw [if_neg hm, Pi.single_eq_of_ne hm, map_zero]

end Published.Associator
