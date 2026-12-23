import Canon.Bridge.Proofs.KZ.Phi
import Canon.KZ.DrinfeldAssociator

/-!
# The associator of the KZ equation at nilpotent arguments

For two elements `A` and `B` of a nilpotent space of a complex Banach algebra, the arguments for
which it is used, `Canon.NilpotentODE.phi A B` is the value at `A` and `B` of the official
Drinfeld associator `KZ.drinfeldAssociator`, a series in two noncommuting variables.

## Main results

* `Published2.Links.KZ.phi_eq_sum_coeff_eval`
* `Published2.Links.KZ.hasSum_coeff_eval`
-/

open Canon.NilpotentODE (IsNilpotentSpace phi)
open Finset

namespace Published2.Links.KZ

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {I : Submodule ℂ 𝔸} {n : ℕ} {A B : 𝔸}

/-- The parts of degree at least `n` of the Drinfeld associator vanish at two elements of a space
whose `n`-fold products are zero. -/
theorem coeff_eval_eq_zero (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {d : ℕ}
    (hd : n ≤ d) :
    PowerSeries.coeff d (Associator.eval _root_.KZ.drinfeldAssociator A B) = 0 := by
  refine (Bridge.KZ.coeff_eval_phi A B d).trans (sum_eq_zero fun f _ => ?_)
  have := Canon.FiniteType.KZ.prod_map_eq_zero h hA hB (w := List.ofFn f) (by simpa using hd)
  rw [List.map_ofFn] at this
  exact (congrArg _ this).trans (smul_zero _)

variable [CompleteSpace 𝔸]

/-- For two elements `A` and `B` of a space whose `n`-fold products are zero, the ratio `phi A B` of
the normalised solutions of the KZ equation is the sum of the parts of degree less than `n` of the
Drinfeld associator at `A` and `B`. -/
theorem phi_eq_sum_coeff_eval (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    phi A B = ∑ d ∈ range n,
      PowerSeries.coeff d (Associator.eval _root_.KZ.drinfeldAssociator A B) :=
  (Canon.FiniteType.KZ.phi_eq_sum h hA hB).trans
    (sum_congr rfl fun d _ => (Bridge.KZ.coeff_eval_phi A B d).symm)

/-- For two elements `A` and `B` of a nilpotent space the parts of the Drinfeld associator at `A`
and `B` in all degrees add up to `phi A B`. -/
theorem hasSum_coeff_eval (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    HasSum (fun d => PowerSeries.coeff d (Associator.eval _root_.KZ.drinfeldAssociator A B))
      (phi A B) := by
  rw [phi_eq_sum_coeff_eval h hA hB]
  exact hasSum_sum_of_ne_finset_zero fun d hd =>
    coeff_eval_eq_zero h hA hB (not_lt.1 (mem_range.not.1 hd))

end Published2.Links.KZ
