/-
The conormal of a knot shifted along a one-form of the knot.
-/
import Canon.Geometry.Conifold.CotangentSphere

/-!
# Shifts of the conormal of a knot

The conormal of a knot in the three-sphere is shifted along a closed one-form of the knot: one adds
a field of covectors that restricts to the form.  Any such field gives the same set.

* `ConifoldTransition.displacedConormal_eq_image`.
-/

open scoped RealInnerProductSpace

namespace ConifoldTransition

/-- The conormal of the curve `γ` shifted along the one-form `f(t) dt` is the conormal translated by
any field `η` of covectors whose value on the velocity at `γ t` is `f t`. -/
theorem displacedConormal_eq_image {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {f : ℝ → ℝ}
    {η : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (h₀ : ∀ t, ⟪γ t, η (γ t)⟫ = 0)
    (h₁ : ∀ t, ⟪η (γ t), deriv γ t⟫ = f t) :
    displacedConormal γ f = (fun x => (x.1, x.2 + η x.1)) '' conormal γ := by
  ext ⟨q, p⟩
  constructor
  · rintro ⟨⟨hq, hp⟩, t, rfl, h⟩
    refine ⟨(γ t, p - η (γ t)), ⟨⟨hq, ?_⟩, t, rfl, ?_⟩, Prod.ext rfl (sub_add_cancel _ _)⟩
    · rw [inner_sub_right, h₀, sub_zero]
      exact hp
    · rw [inner_sub_left, h₁, sub_eq_zero]
      exact h
  · rintro ⟨⟨_, r⟩, ⟨⟨hq, hr⟩, t, rfl, h⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨⟨hq, ?_⟩, t, rfl, ?_⟩
    · rw [inner_add_right, h₀, add_zero]
      exact hr
    · rw [inner_add_left, h₁, add_eq_right]
      exact h

end ConifoldTransition
