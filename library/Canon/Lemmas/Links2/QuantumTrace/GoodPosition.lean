import Canon.Lemmas.Links2.QuantumTrace.CornerArcs
import Canon.Published2.QuantumTrace.GoodPosition

/-!
# Multiplicative invariants on tangles in good position

An isotopy invariant of stated tangles that reverses products, and has the values of the quantum
trace on the arcs around the corners of a triangle, gives every tangle in good position its trace.
-/

open scoped Manifold ContDiff

namespace Published2.QuantumTraceExamples

open Skein MulOpposite QuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F]
  {τ : Surface.IdealTriangulation D F E} {hτ : Surface.IsIdealTriangle o τ} {f : F}
  {K : StatedSurfaceTangle (𝓡∂ 2) D} {a : ChekhovFock R w τ.side}

/-- Such an invariant gives a tangle in good position its trace. -/
theorem apply_eq_of_isCornerTrace
    {φ : (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ)ᵐᵒᵖ →* ChekhovFock R w τ.side}
    (hφ : HasCornerValues w τ f fun K => φ (op (Quot.mk _ K))) (h : IsCornerTrace w hτ f K a) :
    φ (op (Quot.mk _ K)) = a := by
  induction h with
  | empty => exact map_one φ
  | @union K k T a p₁ p₂ ε₁ ε₂ i hK hk hp₁ hp₂ hlt hT ih =>
    let c : StatedSurfaceTangle (𝓡∂ 2) D →
      StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ := Quot.mk _
    have h1 : c T = c k * c K := (Quot.sound (isotopicB_stack hlt hT)).symm
    exact (congrArg (fun x => φ (op x)) h1).trans ((map_mul φ (op (c K)) (op (c k))).trans
      (congrArg₂ (· * ·) ih (hφ k p₁ p₂ ε₁ ε₂ i hk hp₁ hp₂)))

end Published2.QuantumTraceExamples
