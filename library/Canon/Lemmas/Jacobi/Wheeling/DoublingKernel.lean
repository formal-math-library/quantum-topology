import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.Kernel

/-!
# Doubling the colour of the kernel of the Wheeling theorem

The doubling of a plain colour `x` into `x` and `y` keeps the degree, so it acts on the degree
completion of the stacking algebra, term by term, as an algebra map that commutes with the
exponential. It carries the strut `X` to `X + Y`, and the kernel `Ω(x) · exp X` to the product
of the exponential of the series of the doubled wheels with `exp (X + Y)`.

## Main definitions

* `Jacobi.TangleSpace.doublingSeries κ x y hx hy`: the doubling map on the degree completion.
* `Jacobi.TangleSpace.doubledWheelSeries κ x y hx hy`: the series `∑ b_m Δ(w_m(x))` of the
  doubled wheels.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (x y : S)
  (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- The doubling of the plain colour `x` into `x` and `y` on the degree completion of the
stacking algebra: the doubling map applied to every term of a series. -/
def doublingSeries :
    GradedCompletion (degreePart k κ) →ₐ[k] GradedCompletion (degreePart k κ) :=
  GradedCompletion.map (doublingAlgHom κ x y hx hy)
    fun _ _ ha => doubling_mem_degreePart κ x y hx hy ha

omit [CharZero k] in
/-- The terms of a doubled series are the doublings of its terms. -/
theorem component_doublingSeries (d : ℕ) (f : GradedCompletion (degreePart k κ)) :
    component (degreePart k κ) d (doublingSeries k κ x y hx hy f)
      = doubling κ x y hx hy (component (degreePart k κ) d f) :=
  component_map _ _ d f

/-- The doubling map on the completion commutes with the exponential. -/
theorem doublingSeries_exp (f : GradedCompletion (degreePart k κ)) :
    doublingSeries k κ x y hx hy (exp f) = exp (doublingSeries k κ x y hx hy f) :=
  map_exp _ _ f

omit [CharZero k] in
/-- The doubling of the strut `X` from `z` to the colour `x` is `X + Y`, with `Y` the strut from
`z` to `y`. -/
theorem doublingSeries_strutSeries {z : S} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    doublingSeries k κ x y hx hy (strutSeries k κ z x hzx)
      = strutSeries k κ z x hzx + strutSeries k κ z y hzy := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_doublingSeries, map_add, strutSeries, strutSeries, component_ofHomogeneous,
    component_ofHomogeneous]
  split_ifs
  · exact doubling_of_struts κ x y hx hy hzx hzy hxy
  · rw [map_zero, add_zero]

/-- The series `∑ b_m Δ(w_m(x))` of the doubled wheels: its term of degree `m` is the doubling
of the wheel with `m` spokes at the colour `x`, times the modified Bernoulli number `b_m`. -/
def doubledWheelSeries : GradedCompletion (degreePart k κ) :=
  GradedCompletion.mk (degreePart k κ) fun m =>
    ⟨algebraMap ℚ k (modifiedBernoulli m) • doubling κ x y hx hy (colourHom k κ x hx (wheel k m)),
      Submodule.smul_mem _ _ (doubling_mem_degreePart κ x y hx hy
        (colourHom_mem_degreePart k κ x hx m _ (wheel_mem_degreePart k m)))⟩

/-- The terms of the series of the doubled wheels. -/
theorem component_doubledWheelSeries (m : ℕ) :
    component (degreePart k κ) m (doubledWheelSeries k κ x y hx hy)
      = algebraMap ℚ k (modifiedBernoulli m) •
          doubling κ x y hx hy (colourHom k κ x hx (wheel k m)) :=
  component_mk _ m

/-- The doubling of the series `Ω(x)` is the exponential of the series of the doubled wheels. -/
theorem doublingSeries_wheelsAt :
    doublingSeries k κ x y hx hy (wheelsAt k κ x hx)
      = exp (doubledWheelSeries k κ x y hx hy) := by
  rw [wheelsAt, wheelsElement, map_exp, doublingSeries_exp]
  congr 1
  refine GradedCompletion.ext fun m => ?_
  rw [component_doublingSeries, component_map, component_doubledWheelSeries]
  change doubling κ x y hx hy (colourHom k κ x hx
    (PowerSeries.coeff m (PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) •
      wheel k m))) = _
  rw [PowerSeries.coeff_mk, map_smul, map_smul]

/-- The doubling of the kernel `Ω(x) · exp X` of the Wheeling theorem is the exponential of the
series of the doubled wheels times `exp (X + Y)`. -/
theorem doublingSeries_kernel {z : S} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    doublingSeries k κ x y hx hy (kernel k κ z x hzx hx)
      = exp (doubledWheelSeries k κ x y hx hy) *
          exp (strutSeries k κ z x hzx + strutSeries k κ z y hzy) := by
  rw [kernel, map_mul, doublingSeries_wheelsAt, doublingSeries_exp,
    doublingSeries_strutSeries k κ x y hx hy hzx hzy hxy]

end TangleSpace

end Jacobi

end
