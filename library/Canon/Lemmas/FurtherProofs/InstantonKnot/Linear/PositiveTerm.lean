/-
Four-manifolds with a positive curvature term on self-dual forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureTerm

/-!
# Positive curvature terms

In the formula of Weitzenböck for the adjoint of the linearised equation of anti-self-duality, the
curvature of the four-manifold acts on the self-dual forms.  If this term is positive, as for the
cylinder over the round sphere, then it is also positive for forms with values in a bundle with
anti-self-dual curvature.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasPositiveTerm T c`: the term is at least `c`.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.HasPositiveTerm.sum_inner_values_le`: forms with values
  in a bundle.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The curvature term on a pair of a function and a self-dual form is at most `-c` times the square
of the self-dual form. -/
def MetricFrame.HasPositiveTerm (T : MetricFrame I M 4) (c : ℝ) : Prop :=
  ∀ (x : M) (w : FormSpace),
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        ((MetricBundle.trivial T ℍ[ℝ]).values.curvatureMap j i x w)⟫ ≤
    -(c * ∑ m : Fin 3, ‖w m.succ‖ ^ 2)

variable [BoundarylessManifold I M]

/-- **The curvature term for a bundle with anti-self-dual curvature.** -/
theorem MetricFrame.HasPositiveTerm.sum_inner_values_le {T : MetricFrame I M 4} {c : ℝ}
    (hT : T.HasPositiveTerm c) (F : MetricBundle T ℍ[ℝ]) {x : M}
    (hF : ∀ m, PropertyP.selfDual (F.curvatureMap · · x) m = 0) (w : FormSpace) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (F.values.curvatureMap j i x w)⟫ ≤
    -(c * ∑ m : Fin 3, ‖w m.succ‖ ^ 2) := by
  have hk := T.mem_source_index x
  set k := T.index x
  have h := (MetricBundle.trivial T ℍ[ℝ]).isParallelSymbol_valueSymbol.adjoint
  obtain ⟨v, hv⟩ := ((MetricBundle.trivial T ℍ[ℝ]).values.turn k x).surjective
    (F.values.turn k x w)
  have h1 : ‖v‖ = ‖w‖ := by
    rw [← ((MetricBundle.trivial T ℍ[ℝ]).values.turn k x).norm_map v, hv,
      LinearIsometryEquiv.norm_map]
  have h2 : ‖v 0‖ = ‖w 0‖ := by
    have h3 := (MetricBundle.trivial T ℍ[ℝ]).isParallel_values_proj.turn hk v
    have h4 := F.isParallel_values_proj.turn hk w
    rw [hv] at h3
    rw [← (F.turn k x).norm_map (w 0)]
    exact congrArg norm (h3.trans h4.symm)
  have h3 : ∑ m : Fin 3, ‖w m.succ‖ ^ 2 = ∑ m : Fin 3, ‖v m.succ‖ ^ 2 := by
    have h4 := congrArg (· ^ 2) h1
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3), h2] at h4
    linarith
  rw [F.sum_inner_values_eq hk, ← hv, ← h.sum_inner_curvatureMap hk, h3]
  simpa [hF] using hT x v

end FurtherProofs.InstantonKnot
