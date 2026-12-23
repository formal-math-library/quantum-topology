/-
The quantum trace of the triangle by its values on the frame or on the arcs.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Converse
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Two descriptions of the quantum trace of the triangle

An algebra homomorphism is the quantum trace of a triangle, the map on the reduced stated skein
algebra that sends the elements of the quantum torus frame to their monomials, if and only if it
sends the arcs at the corners to the entries of the quantum transport matrices.

## Main results

* `FurtherNotions.TriangleTrace.isTriangleTrace_iff`: the two descriptions.
-/

open scoped Manifold ContDiff
open Surface QuantumGroup Skein FurtherTheory.TriangleFrame

namespace FurtherNotions.TriangleTrace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {D : Type*} [TopologicalSpace D]
  [ChartedSpace H D] [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E' : Type*} [Fintype F]
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E'} {hτ : τ.IsSmooth I o} {f : F} {w : Rˣ}
  {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- A map with the values on the arcs around the corners is the quantum trace of the triangle. -/
theorem isReducedTrace_of_apply_arcs {hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2}
    (h : ∀ a s t, φ (forwardArc hτ hinj f _ a s t) = slnCornerValue w τ f a s t ∧
      φ (reverseArc hτ hinj f _ a s t) = slnReverseCornerValue w τ f a s t) :
    IsReducedTrace hτ hinj f w φ := by
  have hbad : TwoSidedIdeal.span {x : StatedSLnSkein n o R (w ^ n) |
      ∃ (a : Fin 3) (s t : Fin n), s < t ∧ (x = forwardArc hτ hinj f _ a s t ∨
        x = reverseArc hτ hinj f _ a s t)} ≤ TwoSidedIdeal.ker φ := by
    refine TwoSidedIdeal.span_le.2 fun y hy => ?_
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    obtain ⟨a, s, t, hst, rfl | rfl⟩ := hy
    · rw [(h a s t).1, slnCornerValue, if_neg hst.not_ge]
    · rw [(h a s t).2, slnReverseCornerValue, if_neg hst.not_ge]
  refine ⟨RingCon.liftₐ _ φ fun x y hxy => sub_eq_zero.1 ((map_sub φ x y).symm.trans
    ((TwoSidedIdeal.mem_ker φ).1 (hbad ((TwoSidedIdeal.rel_iff _ x y).1 hxy)))), rfl,
    fun a v hv => ?_⟩
  show φ _ = _
  rw [Units.smul_def, map_smul φ, map_mul φ, map_qdet φ, map_qdet φ]
  simp only [(h _ _ _).1, (h _ _ _).2]
  rw [qdet_mul_qdet_eq w hinj f a (matrixK_eq hv) rfl rfl rfl hv, smul_smul, Units.inv_mul,
    one_smul]

/-- The quantum trace of a smooth triangle by its values on the arcs. -/
theorem isTriangleTrace_iff :
    IsTriangleTrace hτ f w φ ↔ IsSLnTriangleMap.HasArcValues w τ f φ := by
  constructor
  · rintro ⟨hinj, h⟩
    exact ⟨hinj, fun a s t W => ⟨
      fun hW => by rw [mk_eq_forwardArc hτ hinj hW, (h.apply_arcs a s t).1],
      fun hW => by rw [mk_eq_reverseArc hτ hinj hW, (h.apply_arcs a s t).2]⟩⟩
  · rintro ⟨hinj, h⟩
    refine ⟨hinj, isReducedTrace_of_apply_arcs fun a s t => ?_⟩
    obtain ⟨h1, h2⟩ := (by decide : ∀ a : Fin 3, a ≠ a + 2 ∧ a + 2 ≠ a) a
    obtain ⟨V, hV⟩ := exists_arc hτ hinj f h1 s t
    obtain ⟨W, hW⟩ := exists_arc hτ hinj f h2 t s
    rw [← mk_eq_forwardArc hτ hinj hV, ← mk_eq_reverseArc hτ hinj hW]
    exact ⟨(h a s t V).1 hV, (h a s t W).2 hW⟩

end FurtherNotions.TriangleTrace
