/-
The homomorphism of the quotient by the arc-slide ideal.
-/
import Canon.Published2.RelativeSkein

/-!
# The quotient by the arc-slide ideal

The homomorphism `Skein.Directed.RelSkeinModule.slideQuotientMap` of the proofs, from the quotient
by the arc-slide ideal of a 2-handle, is the official `Published2.RelativeSkein.handleMap`.
-/

open scoped Manifold ContDiff

open Skein

namespace Published2.Links.RelativeSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N h : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **The homomorphism of the proofs from the quotient by the arc-slide ideal is the official
one.** -/
theorem slideQuotientMap_eq (hξ : IsFramedPoints I (N ∪ h) ξ) (o : Manifold.Orientation I W)
    (γ : Set W) (R : Type*) [CommRing R] (A : Rˣ) :
    Directed.RelSkeinModule.slideQuotientMap o N h γ R A hξ =
      Published2.RelativeSkein.handleMap hξ o γ R A :=
  rfl

end Published2.Links.RelativeSkein
