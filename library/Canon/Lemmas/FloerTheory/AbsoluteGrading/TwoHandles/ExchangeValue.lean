/-
The degree of a generator of a diagram with a diffeomorphism that exchanges its two systems.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws

/-!
# The value at a pair of systems that a diffeomorphism exchanges

A degree with the differences of the classes, carried by pointed diffeomorphisms and negated by
the interchange of the two systems, is determined at a torsion generator `x` as soon as a pointed
diffeomorphism exchanges the systems: it is half the drop from `x` to its image.

## Main results

* `FloerTheory.AbsoluteGrading.isTorsionAt_of_hasDegreeDifference`: torsion passes along classes.
* `FloerTheory.AbsoluteGrading.two_mul_eq_of_exchange`: the value.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- Torsion passes to generators joined by a class. -/
theorem isTorsionAt_of_hasDegreeDifference {E : PointedDiagram} {x y : E.Generator} {m : ℤ}
    (hx : IsTorsionAt E x) (h : E.HasDegreeDifference x y m) : IsTorsionAt E y := fun k hk => by
  have := hx _ ((h.trans hk).trans h.symm)
  linarith

/-- **The value.**  If the pointed diffeomorphism `e` exchanges the systems of `E` and carries the
generator `x` to `x'`, then twice the degree of `x` is the drop from `x` to `x'`. -/
theorem two_mul_eq_of_exchange {δ : PointedDegree} {E : PointedDiagram}
    (hclasses : ∀ (x y : E.Generator) (m : ℤ),
      IsTorsionAt E x → E.HasDegreeDifference x y m → δ E x - δ E y = m)
    (hdiffeo : ∀ e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface,
      E.IsPointedDiffeomorphism (Duality.dual E) e → ∀ (x : E.Generator)
        (y : (Duality.dual E).Generator) (q : Fin E.d → E.Surface),
        x.1 = SymmetricProductSpace.mk q → y.1 = SymmetricProductSpace.mk (fun i => e (q i)) →
          IsTorsionAt E x → δ (Duality.dual E) y = δ E x)
    (hdual : ∀ x : (Duality.dual E).Generator, IsTorsionAt E (Duality.dualGenerator E x) →
      δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (he : E.IsPointedDiffeomorphism (Duality.dual E) e) {x x' : E.Generator}
    {q : Fin E.d → E.Surface} (hq : x.1 = SymmetricProductSpace.mk q)
    (hq' : x'.1 = SymmetricProductSpace.mk (fun i => e (q i))) (ht : IsTorsionAt E x) {m : ℤ}
    (hm : E.HasDegreeDifference x x' m) : 2 * δ E x = m := by
  set y := (Duality.dualGenerator E).symm x' with hy
  have hyx : Duality.dualGenerator E y = x' := Equiv.apply_symm_apply _ _
  have h₁ := hdiffeo e he x y q hq hq' ht
  have h₂ := hdual y (by rw [hyx]; exact isTorsionAt_of_hasDegreeDifference ht hm)
  rw [hyx] at h₂
  have h₃ := hclasses x x' m ht hm
  linarith

end FloerTheory.AbsoluteGrading
