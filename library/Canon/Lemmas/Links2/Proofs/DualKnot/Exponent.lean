import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.FurtherTheorems.BergeKnots.CoreClass
import Canon.Lemmas.FurtherTheorems.BergeKnots.HomologyClass

/-!
# The class of a closed curve in a lens space

The proofs describe a closed curve in the lens space `L(p, q)` by its exponent `a`: the power of the
generator of the deck group that carries the start of a lift to its end.  The official homology
class of the curve is then `q a`.

## Main result

* `Published2.Links.DualKnot.hasExponent_iff`
-/

open FloerLinks.Greene Manifold3 FurtherTheorems.BergeKnots
open scoped Real

namespace Published2.Links.DualKnot

/-- **The class of a closed curve.**  A closed curve in the lens space `L(p, q)` has the exponent
`a` in the sense of the proofs exactly when its official homology class is `q a`. -/
theorem hasExponent_iff {p : ℕ} {q : ℤ} (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {γ : ℝ → LensSpace p q} (hγ : Continuous γ) (hper : ∀ t, γ (t + 2 * π) = γ t) {a : ℤ} :
    HasExponent (LensSpace.mk p q) p q γ a ↔ HasCoreClass γ (q * a) := by
  refine ⟨fun h => hasCoreClass_of_hasExponent hp hper h rfl, fun h => ?_⟩
  obtain ⟨Γ, b, hΓ, e, hb⟩ := exists_line hp hq hγ hper
  obtain rfl : (fun t => LensSpace.mk p q (Γ t)) = γ := funext e
  refine HasExponent.congr ⟨⟨Γ, hΓ⟩, fun t _ => rfl, by simpa using hb 0⟩ (Int.modEq_iff_dvd.2 ?_)
  have h1 := Int.modEq_iff_dvd.1 ((hasCoreClass_iff_of_line hp hq hΓ hb _).1 h)
  rw [← mul_sub] at h1
  exact hq.dvd_of_dvd_mul_left h1

end Published2.Links.DualKnot
