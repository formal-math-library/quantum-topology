/-
The official homomorphism of relative skein modules induced by an inclusion of regions.
-/
import Canon.Lemmas.Skein.Relative.Inclusion
import Canon.Published2.RelativeSkein

/-!
# Inclusions of regions and relative skein modules

`Skein.Directed.RelSkeinModule.inclusion` is the official homomorphism of relative skein modules
induced by an inclusion of regions.
-/

open Skein
open scoped Manifold ContDiff

namespace Published2.Links.Skein

/-- **The homomorphism of relative skein modules induced by an inclusion** of regions is the
official one. -/
theorem inclusion_eq_inclusionMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N N' : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
    (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) (o : Manifold.Orientation I W) (R : Type*)
    [CommRing R] (A : Rˣ) :
    Directed.RelSkeinModule.inclusion o R A hN hξ = RelativeSkein.inclusionMap hN hξ o R A :=
  rfl

end Published2.Links.Skein
