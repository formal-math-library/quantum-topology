import Canon.Lemmas.FurtherTheorems.PointedHopf.PowerFamily
import Mathlib.RingTheory.Flat.Basic

/-!
# The values of the elements of a power family

The coefficients of the coproducts of the elements of a power family are unique.  They give a
recursion for values of the elements in the group algebra, which has exactly one solution.

## Main statements

* `PowerFamily.coeff_eq`: the coefficients are unique.
* `PowerFamily.existsUnique_value`: the values.
-/

noncomputable section

open Coalgebra
open scoped TensorProduct

namespace FurtherTheorems.PointedHopf.PowerFamily

variable {k U Γ : Type*} [Field k] [Ring U] [HopfAlgebra k U] [CommGroup Γ] {m : ℕ}
  (F : PowerFamily k U Γ m)

/-- **The coefficients of the coproduct are unique.** -/
theorem coeff_eq {r : Fin m} {t : (Fin m → ℕ) × (Fin m → ℕ) →₀ k}
    (h : comul (F.z r) = F.z r ⊗ₜ[k] 1 + F.K (F.g r) ⊗ₜ F.z r + t.sum fun p c => c •
      (skewMonomial F.K F.z (p.1, ∏ s, F.g s ^ p.2 s) ⊗ₜ[k] skewMonomial F.K F.z (p.2, 1))) :
    F.coeff r = t :=
  ((F.linearIndependent.tmul_of_flat_left F.linearIndependent).comp
    (fun p : (Fin m → ℕ) × (Fin m → ℕ) => ((p.1, ∏ s, F.g s ^ p.2 s), (p.2, (1 : Γ))))
      fun _ _ e => Prod.ext (congrArg (fun q => q.1.1) e) (congrArg (fun q => q.2.1) e) :)
        (add_left_cancel ((F.comul_z r).symm.trans h))

/-- **The values of the elements in the group algebra.** -/
theorem existsUnique_value {μ : Fin m → k} (hμ : ∀ r, μ r ≠ 0 → F.χ r = 1) :
    ∃! u : Fin m → MonoidAlgebra k Γ, ∀ r, u r = μ r • (1 - MonoidAlgebra.of k Γ (F.g r)) -
      (F.coeff r).sum fun p c => (c * ∏ s, (-μ s) ^ p.1 s) • ∏ s, u s ^ p.2 s := by
  obtain ⟨φ, -, hφ⟩ := F.exists_bialgHom hμ
  refine ⟨fun r => φ (F.subz r), hφ, fun u hu => funext fun r => ?_⟩
  induction hn : F.ht r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
  rw [hφ, hu]
  congr 1
  refine Finsupp.sum_congr fun p hp => congrArg _ (Finset.prod_congr rfl fun s _ => ?_)
  by_cases hs : p.2 s = 0
  · rw [hs, pow_zero, pow_zero]
  · rw [ih _ (hn ▸ F.ht_lt r p hp s (Or.inr hs)) s rfl]

end FurtherTheorems.PointedHopf.PowerFamily

end
