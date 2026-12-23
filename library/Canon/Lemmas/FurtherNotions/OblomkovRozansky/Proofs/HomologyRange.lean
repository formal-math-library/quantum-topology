/-
The indices in which the homology of a braid can be non-zero.
-/
import Canon.Lemmas.OblomkovRozansky.Proofs.NormalisedInvariance
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.TwoStrandUnlink

/-!
# The range of the homology of a braid

The bundle `ℬ` on the free flag Hilbert scheme of `n` points has rank `n`, so its exterior powers
above `n` are zero, and with them the homology of a braid on `n` strands.

## Main results

* `FurtherNotions.OblomkovRozansky.subsingleton_normalisedBraidHomology`
-/

open Braid OblomkovRozansky FurtherTheory
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- There is no hypercohomology with coefficients in an exterior power above the rank. -/
theorem subsingleton_hypercohomology_tensorExteriorDual (P : PeriodicComplex n) {m : ℕ} (hm : n < m)
    (q t : ℤ) (ε : ZMod 2) : Subsingleton ((P.tensorExteriorDual m).Hypercohomology q t ε) := by
  have : Subsingleton (⋀[ℂ]^m (Module.Dual ℂ (Fin n → ℂ))) :=
    Module.finrank_zero_iff.1 <| by
      rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun,
        Nat.choose_eq_zero_of_lt hm]
  have : Subsingleton (P.tensorExteriorDual m).carrier :=
    inferInstanceAs (Subsingleton (P.carrier ⊗[ℂ] _))
  exact subsingleton_hypercohomology _ q t ε

/-- **The normalised homology `𝓗^k` of a braid on `n` strands of writhe `w` is zero** unless
`(k - w + n - 1) / 2` is an integer between `0` and `n`. -/
theorem subsingleton_normalisedBraidHomology {β : BraidGroup n} {k : ℤ}
    (hk : ∀ m ≤ n, k - Multiplicative.toAdd (BraidGroup.exponentSum n β) + n - 1 ≠ 2 * m)
    (i j : ℤ) (ε : ZMod 2) : Subsingleton (normalisedBraidHomology β k i j ε) := by
  by_cases h : ∃ m : ℕ, k - Multiplicative.toAdd (BraidGroup.exponentSum n β) + n - 1 = 2 * m
  · obtain ⟨m, hm⟩ := h
    obtain ⟨e⟩ := nonempty_normalised_piece rfl hm (i := i) (j := j) ε rfl rfl
    exact @Equiv.subsingleton _ _ e.toEquiv <|
      subsingleton_hypercohomology_tensorExteriorDual (braidComplex β)
        (not_le.1 fun h => hk m h hm) _ _ ε
  · exact subsingleton_normalised_piece rfl (not_exists.1 h) i j ε

end FurtherNotions.OblomkovRozansky
