/-
Flows of Stein domains along which the argument of a Lefschetz function is constant.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.RadialFlow

/-!
# Lefschetz flows

A Lefschetz function `F` on a Stein domain `{ρ ≤ c}` has a flow along which the argument of `F` is
constant and its modulus grows.  It rests on the zero fibre, near which it stretches the discs of a
product structure, and at the critical points, and it leaves the domain through the boundary.  The
structures collect such a product structure and such a flow.

## Main definitions

* `FurtherProofs.ContactClass.ZeroFibreTube ρ c F`: a product structure near the zero fibre.
* `FurtherProofs.ContactClass.saddlePoint φ x y`: the point of the chart `φ` with the coordinates
  `x`, `y` that the flow stretches and shrinks.
* `FurtherProofs.ContactClass.LefschetzFlow ρ c F C`: a flow.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.ContactClass

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- A *product structure* near the zero fibre of `F` in `{ρ ≤ c}`: discs through the points of the
zero fibre, smooth in the point, with the coordinate `F`.  Near the boundary `ρ` grows on the discs
by half the square of the modulus. -/
structure ZeroFibreTube (ρ : V → ℝ) (c : ℝ) (F : V → ℂ) where
  /-- The point with the coordinate `w` of the disc through `z`. -/
  toFun : V × ℂ → V
  /-- The centre of the disc through a point. -/
  centre : V → V
  /-- The union of the discs. -/
  domain : Set V
  /-- The radius of the discs. -/
  radius : ℝ
  /-- The depth of a collar of the boundary. -/
  depth : ℝ
  /-- The discs depend smoothly on the centre. -/
  contMDiff_toFun : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ toFun
  /-- The centre is a smooth function. -/
  contMDiff_centre : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ centre
  /-- The discs fill an open set. -/
  isOpen_domain : IsOpen domain
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The depth is positive. -/
  depth_pos : 0 < depth
  /-- There is a disc through each point of the zero fibre in the domain `{ρ ≤ c}`. -/
  mem_domain : ∀ z, F z = 0 → ρ z ≤ c → z ∈ domain
  /-- On the discs the modulus is smaller than the radius. -/
  norm_lt : ∀ x ∈ domain, ‖F x‖ < radius
  /-- The centres lie in the union of the discs. -/
  centre_mem : ∀ x ∈ domain, centre x ∈ domain
  /-- The centres are zeros. -/
  apply_centre : ∀ x ∈ domain, F (centre x) = 0
  /-- A point is determined by its centre and its coordinate. -/
  toFun_centre : ∀ x ∈ domain, toFun (centre x, F x) = x
  /-- The discs lie in their union. -/
  toFun_mem : ∀ z ∈ domain, F z = 0 → ∀ w : ℂ, ‖w‖ < radius → toFun (z, w) ∈ domain
  /-- The function is the coordinate of the discs. -/
  apply_toFun : ∀ z ∈ domain, F z = 0 → ∀ w : ℂ, ‖w‖ < radius → F (toFun (z, w)) = w
  /-- The disc through `z` has the centre `z`. -/
  centre_toFun : ∀ z ∈ domain, F z = 0 → ∀ w : ℂ, ‖w‖ < radius → centre (toFun (z, w)) = z
  /-- Near the boundary `ρ` grows on the discs by half the square of the modulus. -/
  level_toFun : ∀ z ∈ domain, F z = 0 → c - depth < ρ z → ∀ w : ℂ, ‖w‖ < radius →
    ρ (toFun (z, w)) = ρ z + ‖w‖ ^ 2 / 2
  /-- Away from the boundary the discs stay in the interior. -/
  level_toFun_lt : ∀ z ∈ domain, F z = 0 → ρ z ≤ c - depth → ∀ w : ℂ, ‖w‖ < radius →
    ρ (toFun (z, w)) < c

instance (ρ : V → ℝ) (c : ℝ) (F : V → ℂ) : CoeFun (ZeroFibreTube ρ c F) fun _ => V × ℂ → V :=
  ⟨ZeroFibreTube.toFun⟩

/-- The point of the chart `φ` with the first coordinate `x + i y` and the second `conj (x - i y)`.
The product of the two is `‖x‖² - ‖y‖² + 2 i Re (conj x y)`. -/
def saddlePoint (φ : OpenPartialHomeomorph V (ℂ × ℂ)) (x y : ℂ) : V :=
  φ.symm (x + Complex.I * y, conj x + Complex.I * conj y)

/-- A *Lefschetz flow* of the function `F` on the domain `{ρ ≤ c}` with the critical points `C`: a
radial flow that stretches the discs of a product structure near the zero fibre and has saddles at
the critical points. -/
structure LefschetzFlow (ρ : V → ℝ) (c : ℝ) (F : V → ℂ) (C : Finset V) where
  /-- A product structure near the zero fibre. -/
  tube : ZeroFibreTube ρ c F
  /-- The flow. -/
  toFun : ℝ → V → V
  /-- The modulus up to which the flow stretches the discs about the zero fibre. -/
  depth : ℝ
  /-- The chart at a critical point. -/
  chart : V → OpenPartialHomeomorph V (ℂ × ℂ)
  /-- The size of the neighbourhoods of the critical points. -/
  size : ℝ
  /-- The flow is radial. -/
  isRadialFlow : IsRadialFlow ρ c F C toFun
  /-- The modulus `depth` is positive. -/
  depth_pos : 0 < depth
  /-- The points of small modulus lie on discs. -/
  mem_domain : ∀ x, ρ x ≤ c → ‖F x‖ < depth → x ∈ tube.domain
  /-- Near the zero fibre the flow stretches the discs. -/
  apply_eq_tube : ∀ x, ρ x ≤ c → ‖F x‖ < depth → ∀ t ≤ 0,
    toFun t x = tube (tube.centre x, Real.exp t * F x)
  /-- The size is positive. -/
  size_pos : 0 < size
  /-- The charts at the critical points are complex charts. -/
  chart_mem : ∀ p ∈ C, chart p ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V
  /-- The charts are centred at the critical points. -/
  mem_source : ∀ p ∈ C, p ∈ (chart p).source ∧ chart p p = 0
  /-- Near a critical point the function is the exponential of the product of the coordinates. -/
  apply_eq_exp : ∀ p ∈ C, ∀ x ∈ (chart p).source,
    F x = F p * Complex.exp ((chart p x).1 * (chart p x).2)
  /-- The charts contain bidiscs of the given size. -/
  mem_target : ∀ p ∈ C, ∀ x y : ℂ, ‖x‖ < size → ‖y‖ < size →
    (x + Complex.I * y, conj x + Complex.I * conj y) ∈ (chart p).target
  /-- The bidiscs lie in the interior of the domain. -/
  level_saddlePoint_lt : ∀ p ∈ C, ∀ x y : ℂ, ‖x‖ < size → ‖y‖ < size →
    ρ (saddlePoint (chart p) x y) < c
  /-- Near a critical point the flow stretches one coordinate and shrinks the other. -/
  apply_saddlePoint : ∀ p ∈ C, ∀ (x y : ℂ) (t : ℝ), ‖x‖ < size → ‖y‖ < size →
    Real.exp t * ‖x‖ < size → Real.exp (-t) * ‖y‖ < size →
      toFun t (saddlePoint (chart p) x y) =
        saddlePoint (chart p) (Real.exp t * x) (Real.exp (-t) * y)

instance (ρ : V → ℝ) (c : ℝ) (F : V → ℂ) (C : Finset V) :
    CoeFun (LefschetzFlow ρ c F C) fun _ => ℝ → V → V :=
  ⟨LefschetzFlow.toFun⟩

end FurtherProofs.ContactClass
