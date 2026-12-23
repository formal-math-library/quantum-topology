/-
Proper arcs in a surface with boundary.
-/
import Canon.Lemmas.Manifold.PointsInto
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Family
import Canon.Published2.ProperArc

/-!
# Proper arcs

The two notions of a proper immersed arc in a surface with boundary agree.

## Main result

* `Published2.Links.ProperArc.isProperArc_iff`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.ProperArc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Proper arcs.**  A curve in a surface with boundary is a proper arc in the sense of the proofs,
that is with a velocity whose first coordinate is nonzero at the ends, exactly when it is an
official proper arc, for every surface and every curve. -/
theorem isProperArc_iff {x : ℝ → F} :
    Canon.Skein.IsProperArc_o x ↔ Published2.ProperArc.IsProperArc (𝓡∂ 2) x := by
  constructor
  · intro h
    have hb : ∀ t ∈ ({0, 1} : Set ℝ), (𝓡∂ 2).IsBoundaryPoint (x t) ∧
        Canon.Skein.shadowVelocity x t 0 ≠ 0 := by
      rintro t (rfl | rfl)
      · exact ⟨h.boundary false, h.transverse false⟩
      · exact ⟨h.boundary true, h.transverse true⟩
    refine ⟨h.smooth, fun t ht e => h.immersed t ht (congrArg (fun A => A (1 : ℝ)) e),
      fun t ht => ⟨fun hx => ?_, fun ht' => (hb t ht').1⟩, fun t ht =>
      (_root_.Manifold.mem_boundaryTangentSpace_iff (hb t ht).1 _).not.2 (hb t ht).2⟩
    by_contra! ht'
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.interior t ⟨ht.1.lt_of_ne' ht'.1, ht.2.lt_of_ne ht'.2⟩) hx
  · intro h
    have hb : ∀ b, (𝓡∂ 2).IsBoundaryPoint (x (Canon.Skein.endTime b)) := by
      rintro (_ | _)
      · exact (h.mem_boundary_iff 0 ⟨le_rfl, zero_le_one⟩).2 (.inl rfl)
      · exact (h.mem_boundary_iff 1 ⟨zero_le_one, le_rfl⟩).2 (.inr rfl)
    refine ⟨h.contMDiffOn, fun t ht => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2
      fun hx => ?_, hb, fun t ht e => h.mfderivWithin_ne_zero t ht
      (ContinuousLinearMap.ext_ring e), fun b => ?_⟩
    · exact ((h.mem_boundary_iff t (Ioo_subset_Icc_self ht)).1 hx).elim ht.1.ne' ht.2.ne
    · refine (_root_.Manifold.mem_boundaryTangentSpace_iff (hb b) _).not.1
        (h.notMem_boundaryTangentSpace _ ?_)
      cases b
      · exact .inl rfl
      · exact .inr rfl

end Published2.Links.ProperArc
