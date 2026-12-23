/-
The class of a loop of a lens space from its exponent.
-/
import Canon.Lemmas.FurtherTheorems.BergeKnots.CoreLoop
import Canon.FurtherTheorems.BergeKnots

/-!
# The class of a loop of a lens space

A loop of `L(p, q)` whose exponent is `a` is homologous to `q a` times the core.

## Main results

* `hasCoreClass_of_hasExponent`: the class from the exponent.
* `exists_hasCoreClass`: every loop has a class.
-/

open scoped Real

namespace FurtherTheorems.BergeKnots

open Manifold3 FloerLinks.Greene

variable {p : ℕ} {q : ℤ} {γ : ℝ → LensSpace p q}

/-- **The class of a loop from its exponent.** -/
theorem hasCoreClass_of_hasExponent (hp : 0 < p) (hper : ∀ t, γ (t + 2 * π) = γ t) {a c : ℤ}
    (h : HasExponent (LensSpace.mk p q) p q γ a) (hc : c ≡ q * a [ZMOD p]) : HasCoreClass γ c :=
  exists_homotopy_core (fun _ => rfl) hp hper h hc

/-- **Every loop of a lens space has a class.** -/
theorem exists_hasCoreClass (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) (hγ : Continuous γ)
    (hper : ∀ t, γ (t + 2 * π) = γ t) : ∃ c : ℤ, HasCoreClass γ c := by
  obtain ⟨a, ha⟩ := exists_hasExponent (f := LensSpace.mk p q) isQuotientMap_quotient_mk' hp hq
    (LensSpace.mk_eq_mk_iff p q) hγ (by rw [← hper 0, zero_add])
  exact ⟨q * a, hasCoreClass_of_hasExponent hp hper ha rfl⟩

end FurtherTheorems.BergeKnots
