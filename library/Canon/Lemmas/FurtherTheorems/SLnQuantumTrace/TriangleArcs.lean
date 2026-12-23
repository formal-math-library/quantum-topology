import Canon.QuantumTrace.SLn.Trace.Triangle

/-!
# The quantum trace of an ideal triangle on the arcs at its corners

Lê and Yu's quantum trace of the ideal triangle sends a simple stated arc around a corner, in either
direction, to the sum of the monomials of its compatible paths.

## Main results

* `FurtherTheorems.SLnQuantumTrace.triangleTrace_simpleArc`: the values on the simple arcs.

## See more

* T. T. Q. Lê, T. Yu, *Quantum traces for SLₙ-skein algebras*, p. 61.
-/

open scoped Manifold ContDiff
open Surface Skein

namespace FurtherTheorems.SLnQuantumTrace

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {n : ℕ} {F E : Type*} [Fintype F]
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E}

/-- **The quantum transport matrices are values of the quantum trace**: a simple arc around the
corner `a` with the states `s` and `t` on the sides `a` and `a + 2` goes to `slnCornerValue`, if it
runs from the side `a`, and to `slnReverseCornerValue`, if it runs to that side. -/
theorem triangleTrace_simpleArc (hn : 2 ≤ n) (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3)
    (s t : Fin n) (W : FramedWeb (𝓡∂ 2) D n) :
    (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t →
      (triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) W)) :
        FockGoncharovTorus R w τ n) = slnCornerValue w τ f a s t) ∧
    (W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s →
      (triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) (StatedSLnSkein.mk o R (w ^ n) W)) :
        FockGoncharovTorus R w τ n) = slnReverseCornerValue w τ f a s t) :=
  (hasArcValues_of_frame hn hτ hinj (existsUnique_triangleTrace hn w hτ hinj).choose_spec.1 f).2
    a s t W

end FurtherTheorems.SLnQuantumTrace
