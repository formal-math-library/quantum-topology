/-
The values of rational functions whose expansions have vectors as coefficients.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.RationalExpansion

/-!
# Rational functions with values in a vector space

A rational function given by an expansion at infinity with vectors or operators as coefficients has
as its coordinates the elements of Mathlib's field `RatFunc ℂ` with the expansions of the
coordinates.

## Main results

* `FurtherNotions.IsExpansion.map_value_eq`
-/

open Polynomial
open LinearRecurrence (IsGeneratingPoly starProd)

namespace FurtherNotions

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℕ → V} {f : RatFunc ℂ} {u : ℂ}

/-- Agreement with Mathlib, for coefficients in any vector space.  Off the poles a coordinate `L` of
the value of the rational function with expansion `c` is the value of the element of `RatFunc ℂ`
with the expansion `L (c 0), L (c 1), …`. -/
theorem IsExpansion.map_value_eq {L : V →ₗ[ℂ] ℂ} (h : IsExpansion (fun r => L (c r)) f)
    (hu : u ∉ RationalSeries.poles c) :
    L (RationalSeries.value c u) = f.eval (RingHom.id ℂ) u := by
  have hex : ∃ g : ℂ[X], IsGeneratingPoly g c ∧ g.eval u ≠ 0 := by
    simpa [RationalSeries.poles] using hu
  obtain ⟨hg, hgu⟩ := hex.choose_spec
  have hg' : IsGeneratingPoly hex.choose fun r => L (c r) := fun i => by
    simpa [starProd, Polynomial.sum] using congrArg L (hg i)
  have hf : f.denom.eval u ≠ 0 := fun h0 =>
    hgu ((h.poles_eq ▸ h0 : u ∈ RationalSeries.poles fun r => L (c r)) _ hg')
  have hn : L (RationalSeries.numerator c hex.choose u) =
      RationalSeries.numerator (fun r => L (c r)) hex.choose u := by
    simp [RationalSeries.numerator, Polynomial.sum]
  rw [RationalSeries.value, dif_pos hex, map_smul, hn, smul_eq_mul, inv_mul_eq_div, RatFunc.eval,
    eval₂_id, eval₂_id, div_eq_div_iff hgu hf, ← h.eval_mul_num hg', mul_comm]

end FurtherNotions
