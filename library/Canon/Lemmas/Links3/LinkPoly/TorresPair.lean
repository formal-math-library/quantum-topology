/-
Torres's formula for two components and the linking number.
-/
import Canon.Lemmas.Links3.LinkPoly.FirstOrderExpansion
import Canon.Published3.LinkPoly.TorresFamily
import Mathlib.Tactic.Module

/-!
# The linking number in Torres's formula

## Main result

* `Published3.sum_eq_of_torres_pair`: the value at one of the potential function of two components
  is the number in Torres's formula.
-/

open scoped DualNumber

namespace Published3

variable {ι : Type*} [DecidableEq ι]

/-- By Torres's formula, the value at one of the potential function `p` of two components is their
linking number `a`.  Here `q` is the numerator of one of the components. -/
theorem sum_eq_of_torres_pair {i j : ι} {a : ℤ} {p q : AddMonoidAlgebra ℤ (ι → ℤ)}
    (hq : (q.coeff.sum fun _ c => c) = 1)
    (h : setVariableOne i p * oddBinomial (Pi.single j 1) = oddBinomial (Pi.single j a) * q) :
    (p.coeff.sum fun _ c => c) = a := by
  have hodd : ∀ v : ι → ℤ, firstOrderExpansion j (oddBinomial v) = (2 * v j) • ε := fun v => by
    rw [oddBinomial, map_sub, firstOrderExpansion_single, firstOrderExpansion_single, Pi.neg_apply]
    module
  have hset : ((setVariableOne i p).coeff.sum fun _ c => c) = p.coeff.sum fun _ c => c :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
  have h1 := congrArg (firstOrderExpansion j) h
  rw [map_mul, map_mul, hodd, hodd, Pi.single_eq_same, Pi.single_eq_same] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp [fst_firstOrderExpansion, hset, hq] at h2
  rw [show (2 : ℤ[ε]).fst = 2 from rfl] at h2
  omega

end Published3
