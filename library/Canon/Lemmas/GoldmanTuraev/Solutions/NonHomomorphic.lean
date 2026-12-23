/-
The first equation in two letters without a Duflo function.
-/
import Canon.Lemmas.GoldmanTuraev.Centre.Duflo
import Canon.Lemmas.GoldmanTuraev.Solutions.BchList
import Canon.Lemmas.KashiwaraVergne.FirstEquationOnly

/-!
# A special tuple without a Duflo function

In two letters some tuple of Lie series sends `x₁ + x₂` to `log (e^{x₁} e^{x₂})` while no change
by multiples of the letters gives it a Duflo function.  So the special expansion it gives on the
disc with two holes is not homomorphic.

## Main result

* `GoldmanTuraev.exists_tanExp_sum_not_hasDufloFunction`.
-/

noncomputable section

namespace GoldmanTuraev

open KV

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] [CharZero K]

/-- **Two letters, the first equation and no Duflo function.** -/
theorem exists_tanExp_sum_not_hasDufloFunction :
    ∃ u : Fin 2 → Ass K (Fin 2), (∀ i, u i ∈ lie K (Fin 2)) ∧
      tanExp u (∑ i, Ass.gen i) = bchList 2 ∧
      ∀ c : Fin 2 → K, ¬HasDufloFunction fun i => u i + c i • Ass.gen i := by
  obtain ⟨u, hu, hsum, hne⟩ := exists_first_equation_not_duflo K
  have hlie : ∀ i, u i ∈ lie K (Fin 2) := fun i => (mem_tder_iff.1 hu i).1
  refine ⟨u, hlie, by
    rw [Fin.sum_univ_two, hsum]
    simp [bchList, ch, List.ofFn_succ], fun c hd => ?_⟩
  have hv : ∀ i, u i + c i • Ass.gen i ∈ lie K (Fin 2) := fun i =>
    add_mem (hlie i) ((lie K (Fin 2)).smul_mem _ (gen_mem_lie i))
  have hc : c = 0 := funext fun i => by
    have e := (mem_tder_iff.1 (mem_tder_of_hasDufloFunction hv hd) i).2
    simpa [(mem_tder_iff.1 hu i).2, Ass.coeff_gen] using e
  subst hc
  obtain ⟨h, hh⟩ := hd
  simp only [Pi.zero_apply, zero_smul, add_zero] at hh
  rw [jacobian_eq_cyclicClass_jacRep, dufloSeries, Fin.sum_univ_two, Fin.sum_univ_two] at hh
  exact hne h ((jac_eq_mk_jacRep _).trans (tr.mk_eq_of_cyclicClass_eq hh))

end GoldmanTuraev

end
