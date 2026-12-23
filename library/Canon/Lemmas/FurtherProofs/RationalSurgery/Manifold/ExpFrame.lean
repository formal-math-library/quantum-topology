/-
Explicit frames of vector fields on the space of triples of real numbers.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Frames of multiples of the coordinate fields on `Fin 3 → ℝ`

The file starts with two general facts on the coefficient functionals `IsLocalFrameOn.coeff` of a
local frame: they return the coefficients of any combination of the frame.

On the vector space `Fin 3 → ℝ`, with coordinates `x 0, x 1, x 2`, the fields
`s i • ∂/∂(x i)` for nowhere vanishing smooth functions `s i` form a frame,
`Manifold.diagFrame s`.  Two cases serve as examples for the calculus in a frame: the constant
frame `Manifold.stdFrame` of the coordinate fields, orthonormal for the flat metric, and the frame
`Manifold.expFrame` with the fields `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, orthonormal for the
product of the hyperbolic plane with a line, whose only nonzero bracket is `[e 0, e 1] = e 1`.
The frame `Manifold.expFrame'` is the same with the first two coordinates exchanged.
-/

open scoped Manifold ContDiff
open Set Bundle

namespace FurtherProofs.RationalSurgery.IsLocalFrameOn

open _root_.IsLocalFrameOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]
  {ι : Type*} {s : ι → (x : M) → V x} {u : Set M} {x : M}

/-- The coefficient functionals of a frame form the dual basis: the `i`-th coefficient of `s k x`
is `1` for `i = k` and `0` otherwise. -/
theorem coeff_self [DecidableEq ι] (hs : IsLocalFrameOn I F n s u) (hx : x ∈ u) (i k : ι) :
    hs.coeff i x (s k x) = if k = i then 1 else 0 := by
  rw [coeff, dif_pos hx, ← hs.toBasisAt_coe hx k, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

end FurtherProofs.RationalSurgery.IsLocalFrameOn
