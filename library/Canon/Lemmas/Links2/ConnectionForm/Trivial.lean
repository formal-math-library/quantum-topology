import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Covariant derivatives on a trivial bundle

* `Published2.trivialCovariantDerivative A`: the covariant derivative `d + A` on the trivial bundle
  with fibre `F`, for a one-form `A` with values in the endomorphisms of `F`.
-/

open Bundle
open scoped Manifold

namespace Published2

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A section of a trivial bundle is differentiable exactly when it is differentiable as a map to
the fibre. -/
theorem mdifferentiableAt_trivial_section {s : M → F} {x : M} :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F (E := Bundle.Trivial M F) y (s y)) x ↔
      MDifferentiableAt I 𝓘(𝕜, F) s x := by
  rw [mdifferentiableAt_section]
  rfl

/-- The covariant derivative `d + A` on a trivial bundle. -/
noncomputable def trivialCovariantDerivative (A : (x : M) → TangentSpace I x →L[𝕜] F →L[𝕜] F) :
    CovariantDerivative I F (Bundle.Trivial M F) where
  toFun s x := mvfderiv I (s : M → F) x + ContinuousLinearMap.apply 𝕜 F (s x : F) ∘L A x
  isCovariantDerivativeOnUniv :=
    { add {s s' x} hs hs' _ := by
        rw [mdifferentiableAt_trivial_section] at hs hs'
        ext v
        have h := mvfderiv_add hs hs'
        simp [h]
        abel
      leibniz {s g x} hs hg _ := by
        rw [mdifferentiableAt_trivial_section] at hs
        ext v
        have h := mvfderiv_smul hg hs
        simp [h]
        module }

end Published2
