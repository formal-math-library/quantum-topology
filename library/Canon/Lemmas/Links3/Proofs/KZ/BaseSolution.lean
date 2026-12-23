import Canon.Bridge.Proofs.Export.FiniteType.KZHolonomyValue

/-!
# The solution of the reduced equation that is normalised at zero

`Canon.NilpotentODE.kzBase A B` is the solution on the interval `(0, 1)` of the reduced
Knizhnik–Zamolodchikov equation for two elements `A` and `B` of a nilpotent space that is asymptotic
to `t ^ A` at zero. The official notion `KZ.IsSolutionAtZero` is about the equation for two free
variables, whose solutions are formal power series. The first is the value at `A` and `B` of the
second.

## Main result

* `kzBase_eq_sum`
-/

noncomputable section

open Canon.FiniteType.KZ Canon.NilpotentODE Set

namespace Published3.Links.KZ

/-- There are finitely many short words in two letters. -/
local instance shortWordFintype (N : ℕ) : Fintype (ShortWord N) :=
  (List.finite_length_lt (Fin 2) N).fintype

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {I : Submodule ℂ 𝔸} {n : ℕ} {A B : 𝔸}

/-- A polynomial of degree at least `n` has the value zero at two elements of a space whose `n`-th
power vanishes. -/
theorem lift_eq_zero (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {d : ℕ} (hd : n ≤ d)
    {x : FreeAlgebra ℂ (Fin 2)} (hx : x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) :
    FreeAlgebra.lift ℂ ![A, B] x = 0 := by
  have hm : (FreeAlgebra.gradedPart ℂ (Fin 2) d).map (FreeAlgebra.lift ℂ ![A, B]).toLinearMap ≤
      I ^ d := by
    rw [FreeAlgebra.gradedPart, Submodule.map_pow]
    refine pow_le_pow_left' ?_ d
    rw [Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    rw [AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
    fin_cases i <;> assumption
  have h0 : I ^ d = ⊥ := by
    rw [← Nat.add_sub_cancel' hd, pow_add, h.pow_eq_bot, Submodule.bot_mul]
  rw [h0] at hm
  exact (Submodule.mem_bot ℂ).1 (hm ⟨x, hx, rfl⟩)

/-- **The normalised solutions agree**: for two elements `A` and `B` of a nilpotent space the
solution `Canon.NilpotentODE.kzBase` is the value at `A` and `B` of the official solution
`KZ.IsSolutionAtZero` for free variables, that is, the sum of the values of its terms of all degrees
below `n`, the terms of higher degree having the value zero. -/
theorem kzBase_eq_sum [CompleteSpace 𝔸] (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I)
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hG : _root_.KZ.IsSolutionAtZero G) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kzBase A B t = ∑ d ∈ Finset.range n,
      FreeAlgebra.lift ℂ ![A, B] (GradedCompletion.component _ d (G t)) := by
  have hN : n < n + 2 := by omega
  have hz : ∀ l : List (Fin 2), n + 2 ≤ l.length → (l.map ![A, B]).prod = 0 := fun l hl =>
    prod_map_eq_zero h hA hB (by omega)
  have e1 := map_kzBase (e := evaluation (n + 2) A B) (isNilpotentSpace_lengthRaising (n + 2))
    (letterOperator_mem _ 0) (letterOperator_mem _ 1) h hA hB (evaluation_one A B (by omega))
    (evaluation_letterOperator_mul h hA hB hN 0) (evaluation_letterOperator_mul h hA hB hN 1) ht
  have e2 : Bridge.KZ.seriesValue (n + 2) (G t) = _ :=
    Bridge.KZ.eqOn_seriesValue_atZero (n + 2) hG (by omega) ht
  have e3 (T : WordOperator (n + 2)) :
      evaluation (n + 2) A B T = Export.shortValue (n + 2) A B T := by
    simp [evaluation_apply, Export.shortValue]
  rw [← e1, ← e2, e3, Export.shortValue_seriesValue hz, Finset.sum_range_succ,
    Finset.sum_range_succ, lift_eq_zero h hA hB le_rfl (GradedCompletion.component_mem n _),
    lift_eq_zero h hA hB n.le_succ (GradedCompletion.component_mem (n + 1) _), add_zero, add_zero]

end Published3.Links.KZ

end
