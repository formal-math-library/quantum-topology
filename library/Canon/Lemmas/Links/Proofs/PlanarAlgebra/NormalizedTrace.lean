import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.PlanarAlgebra.RightTrace

/-!
# The normalised trace of a planar algebra as a function and as a linear map

On each level of a planar algebra the normalised trace closes the strings of a tangle around the
right, takes the partition function of the closed network and divides by a power of the loop
parameter. `PlanarAlgebraB.Presentation.normalizedTrace` is this trace as a function, for every
presentation; `PlanarAlgebraB.Presentation.IsPlanar.traceLinear` is it as a linear map, when the
presentation is planar.

## Main results

* `Published.Links.PlanarAlgebra.traceLinear_eq_normalizedTrace`: the two agree.
-/

namespace Published.Links.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type*} {K : Type*} [Field K] {P : ℕ → Type*} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The linear map `PlanarAlgebraB.Presentation.IsPlanar.traceLinear` of a planar presentation is
the normalised trace `PlanarAlgebraB.Presentation.normalizedTrace`: on every level the two have
the same values. -/
theorem traceLinear_eq_normalizedTrace {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) :
    ⇑(Presentation.IsPlanar.traceLinear hΦ k) = Φ.normalizedTrace k := by
  have hc : (TangleB.closureRight k : TangleB L false k k → TangleB L false 0 0) =
      TangleB.closure k := funext (TangleB.closureRight_eq_closure k)
  ext x
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  rw [Presentation.IsPlanar.traceLinear_apply, Presentation.trace_toFun,
    Presentation.normalizedTrace_toFun, hc]

end Published.Links.PlanarAlgebra
