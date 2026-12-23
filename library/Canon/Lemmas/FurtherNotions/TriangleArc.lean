/-
The class of the simple arcs between two sides of a triangle.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.ArcIsotopy
import Canon.QuantumTrace.SLn.TriangleMap.Basic

/-!
# The class of the arcs between two sides of a triangle

All simple stated arcs from one side of a triangle to another with given states are isotopic, so
they have one class in the stated skein algebra.

## Main results

* `FurtherNotions.TriangleTrace.existsUnique_mk_eq`: the class.
-/

open scoped Manifold ContDiff
open Surface Skein FurtherTheory.TriangleFrame

namespace FurtherNotions.TriangleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] {o : Manifold.Orientation I D} {n : ℕ} {F E' : Type*}
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E'}

/-- The simple arcs from one side of a triangle to another with given states have one class. -/
theorem existsUnique_mk_eq (hτ : τ.IsSmooth I o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) {k l : Fin 3}
    (hkl : k ≠ l) (s t : Fin n) (q : Rˣ) : ∃! x, ∀ W : FramedWeb I D n,
      W.IsSimpleArc (τ.edgeSet (τ.side f k)) (τ.edgeSet (τ.side f l)) s t →
        StatedSLnSkein.mk o R q W = x := by
  obtain ⟨V, hV⟩ := exists_arc (I := I) hτ hinj f hkl s t
  exact ⟨_, fun W hW => RingQuot.mkAlgHom_rel R (.inl ⟨W, V, isotopic_of_arcs (W := ![W, V])
    hτ hinj hkl (Fin.forall_fin_two.2 ⟨hW, hV⟩), rfl, rfl⟩), fun x hx => (hx V hV).symm⟩

end FurtherNotions.TriangleTrace
