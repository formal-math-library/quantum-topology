/-
Triangle maps, their values on the frame and their values on the arcs.
-/
import Canon.Lemmas.FurtherNotions.SLnTriangleMap

/-!
# The values of triangle maps

The values of the quantum trace of a triangle on the quantum torus frame do not depend on the choice
of the arcs.  The quantum trace may be used as a map with given values on the arcs at the corners,
and constructed as such.

## Main definitions

* `Skein.IsSLnTriangleMap.HasFrameValues`: the values on the frame, for all choices of the arcs.
-/

open scoped Manifold ContDiff
open Surface Skein FurtherTheory.TriangleFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {n : ℕ} {F E' : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- **The values on the quantum torus frame**, for all choices of the arcs: `φ` sends the element of
every small vertex `v`, formed from arcs `C` at the corner `a + 2` and reverse arcs `C'` at the
corner `a`, to the monomial of the row `K` of `v`. -/
abbrev Skein.IsSLnTriangleMap.HasFrameValues {o : Manifold.Orientation I D} (w : Rˣ)
    (τ : IdealTriangulation D F E') (f : F)
    (φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n) : Prop :=
  ∀ (a : Fin 3) (v : SmallVertex n) (C C' : Fin n → Fin n → FramedWeb I D n)
    (K : SmallVertex n → ℤ),
    (∀ s t, (C s t).IsSimpleArc (τ.edgeSet (τ.side f (a + 2)))
      (τ.edgeSet (τ.side f (a + 2 + 2))) s t) →
    (∀ s t, (C' s t).IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) s t) →
    (∀ (b : SmallVertex n) (m : Fin 3), b.1 m ≤ v.1 m → v.1 (m + 2) ≤ b.1 (m + 2) →
      K b = v.1 (m + 2) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2)) →
    ∀ i j k : ℕ, i = v.1 a → j = v.1 (a + 2) → k = v.1 (a + 1) → ∀ hn : i + j + k = n,
      φ (((w ^ (n * j * k))⁻¹ : Rˣ) •
          (QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j =>
              StatedSLnSkein.mk o R (w ^ n) (C ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩)) *
            QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ fun r c : Fin k =>
              StatedSLnSkein.mk o R (w ^ n) (C' ⟨i + r, by omega⟩ ⟨i + j + c, by omega⟩))) =
        QuantumTorus.e w (τ.nForm n) (triangleExponent τ f K)

namespace FurtherNotions.TriangleTrace

variable {o : Manifold.Orientation I D} {w : Rˣ} {τ : IdealTriangulation D F E'} {f : F}
  {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n} {hτ : τ.IsSmooth I o}
  {hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2}

/-- The quantum trace has its values on the frame for all choices of the arcs. -/
theorem IsTriangleTrace.hasFrameValues (h : IsTriangleTrace hτ f w φ) :
    IsSLnTriangleMap.HasFrameValues w τ f φ := by
  obtain ⟨hinj, ψ, rfl, hψ⟩ := h
  intro a v C C' K hC hC' hK i j k hi hj hk hn
  subst hi hj hk
  rw [show K = matrixK fun m => v.1 m from funext fun b => by
    obtain ⟨m, h, h'⟩ := exists_rotation v b
    rw [hK b m h h', matrixK_eq (a := a) hn b m h h'], ← hψ a _ hn]
  simp only [mk_eq_forwardArc hτ hinj (hC _ _), mk_eq_reverseArc hτ hinj (hC' _ _)]
  rfl

/-! ### Coercions -/

omit [FiniteDimensional ℝ E] [Fintype F] in
/-- A smooth triangulation is one of a surface. -/
instance coeSurface : Coe (τ.IsSmooth I o) (τ.IsSmooth I o ∧ Module.finrank ℝ E = 2) :=
  ⟨fun h => ⟨h, h.1⟩⟩

/-- The quantum trace of a triangle has the values on the arcs. -/
instance coeArcValues : CoeOut (IsTriangleTrace hτ f w φ) (IsSLnTriangleMap.HasArcValues w τ f φ) :=
  ⟨isTriangleTrace_iff.1⟩

/-- A map with the values on the arcs is the quantum trace of a smooth triangle. -/
instance coeTriangleTrace :
    Coe (IsSLnTriangleMap.HasArcValues w τ f φ) (IsTriangleTrace hτ f w φ) :=
  ⟨isTriangleTrace_iff.2⟩

/-- The quantum trace of a triangle gives the value on every arc. -/
instance coeFunArcValues : CoeFun (IsReducedTrace hτ hinj f w φ) fun _ =>
    ∀ (a : Fin 3) (s t : Fin n) (W : FramedWeb I D n),
      (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t →
        φ (StatedSLnSkein.mk o R (w ^ n) W) = slnCornerValue w τ f a s t) ∧
      (W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s →
        φ (StatedSLnSkein.mk o R (w ^ n) W) = slnReverseCornerValue w τ f a s t) :=
  ⟨fun h => (isTriangleTrace_iff.1 ⟨hinj, h⟩).2⟩

end FurtherNotions.TriangleTrace
