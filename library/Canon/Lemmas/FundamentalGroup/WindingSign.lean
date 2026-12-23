/-
The mod 2 winding number of loops along a map to the circle.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.Algebra.Group.Int.Units

/-!
# Mod 2 winding numbers

A continuous map `d : X → Circle` gives a homomorphism from the fundamental group of `X` to
`{1, -1}`: the class of a loop is sent to `(-1)^n`, where `n` is the winding number of the image
loop in the circle.  On an element that represents a free loop `c`, the value is `(-1)^deg`, with
`deg` the degree of `d ∘ c`.  A self-map of the circle that commutes with the antipodal map has
odd degree, so the value is `-1` on every free loop along which `d` commutes with the antipodal
map.

## Main definitions and results

* `Circle.odd_degree_of_antipodal`: a self-map `f` of the circle with `f (-z) = -f z` has odd
  degree.
* `FundamentalGroup.windingSign d x₀`: the homomorphism `π₁(X, x₀) →* ℤˣ` of the map
  `d : C(X, Circle)`.
* `FundamentalGroup.windingSign_of_representsLoop`: its value on the representatives of a free
  loop.
-/

open Topology unitInterval

namespace Circle

/-- A continuous self-map of the circle that commutes with the antipodal map has odd degree. -/
theorem odd_degree_of_antipodal (f : C(Circle, Circle)) (hf : ∀ z, f (-z) = -f z) :
    Odd (degree f) := by
  obtain ⟨F, hF⟩ := exists_lift f
  have hexp : ∀ t : ℝ, Circle.exp (t + Real.pi) = -Circle.exp t := by
    intro t
    rw [Circle.exp_add]
    have h1 : Circle.exp Real.pi = -1 := by
      apply Circle.ext
      simp [Circle.coe_exp]
    rw [h1, mul_neg, mul_one]
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (F := fun t => F (t + Real.pi))
    (G := fun t => F t + Real.pi) (by fun_prop) (by fun_prop) (fun t => by
      rw [hF, hexp, hf, hexp, hF])
  refine ⟨m, ?_⟩
  refine degree_eq_of_lift F.continuous hF (t := 0) ?_
  have h1 : F (0 + Real.pi) = F 0 + Real.pi + m * (2 * Real.pi) := hm 0
  have h2 : F (0 + Real.pi + Real.pi) = F (0 + Real.pi) + Real.pi + m * (2 * Real.pi) :=
    hm (0 + Real.pi)
  rw [show (0 : ℝ) + 2 * Real.pi = 0 + Real.pi + Real.pi by ring, h2, h1]
  push_cast
  ring

end Circle

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- The mod 2 winding number along a map `d` to the circle, as a homomorphism from the
fundamental group of `X` at `x₀` to `{1, -1}`: the class of a loop whose image under `d` winds
`n` times around the circle is sent to `(-1)^n`. -/
noncomputable def windingSign (d : C(X, Circle)) (x₀ : X) : FundamentalGroup X x₀ →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp
    ((Circle.fundamentalGroupEquiv (d x₀)).toMonoidHom.comp (FundamentalGroup.map d x₀))

/-- The mod 2 winding number of `g` is `(-1)^n` for the winding number `n` of the image of `g`
in the circle. -/
theorem windingSign_apply (d : C(X, Circle)) (x₀ : X) (g : FundamentalGroup X x₀) :
    windingSign d x₀ g =
      (-1 : ℤˣ) ^ Multiplicative.toAdd
        (Circle.fundamentalGroupEquiv (d x₀) (FundamentalGroup.map d x₀ g)) :=
  rfl

/-- On an element `g` that represents the free loop `c`, the mod 2 winding number along `d` is
`(-1)^deg`, where `deg` is the degree of the self-map `d ∘ c` of the circle. -/
theorem windingSign_of_representsLoop (d : C(X, Circle)) {x₀ : X} {g : FundamentalGroup X x₀}
    {c : C(Circle, X)} (hg : RepresentsLoop g c) :
    windingSign d x₀ g = (-1 : ℤˣ) ^ Circle.degree (d.comp c) := by
  rw [windingSign_apply, (Circle.representsLoop_iff (d.comp c) _).1 (hg.map d)]
  rfl

/-- If `d` commutes with the antipodal map along the free loop `c`, then the mod 2 winding
number along `d` is `-1` on every element that represents `c`. -/
theorem windingSign_eq_neg_one_of_antipodal (d : C(X, Circle)) {x₀ : X}
    {g : FundamentalGroup X x₀} {c : C(Circle, X)} (hg : RepresentsLoop g c)
    (hc : ∀ z, d (c (-z)) = -d (c z)) : windingSign d x₀ g = -1 := by
  rw [windingSign_of_representsLoop d hg]
  exact (Circle.odd_degree_of_antipodal (d.comp c) hc).neg_one_zpow

end FundamentalGroup
