/-
Every knot of the 3-sphere has a preferred closure with a standard curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertPreferred

/-!
# Preferred closures with a standard curve

In the closure of a knot exterior by an annulus the circle over a point in the middle of the annulus
is a standard curve.  So the instanton knot homology of every knot can be computed on a preferred
closure with a standard curve.

## Main results

* `FurtherProofs.InstantonKnot.isStandardCurve_annulusClosure`: the curve.
* `FurtherProofs.InstantonKnot.exists_isPreferredClosure_isStandardCurve`: preferred closures with
  a standard curve exist.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior InstantonFloer.Admissible

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {oM : Manifold.Orientation (𝓡 3) M}

/-- **A standard curve** of the closure by an annulus. -/
theorem isStandardCurve_annulusClosure (hT : T.PreservesOrientation oM)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    IsStandardCurve (annulusClosure hT hY) (range (middleCircle T (.const 1))) := by
  refine ⟨isTransverseCurve_surfaceDual T _, (1, ⟨1 / 2, by norm_num⟩), ?_, ?_, ?_⟩
  · show ((1 : Circle), (⟨1 / 2, _⟩ : unitInterval)) ∉
      TopManifold.boundary 2 (Circle × unitInterval)
    rw [TopManifold.boundary_circle_prod_unitInterval]
    rintro (h | h) <;> simpa using congrArg Subtype.val h
  · exact congrArg (gluing T).inr (Subtype.ext (congrArg (torusPoint _ _)
      (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)))
  · have h1 (r : Icc (-1 : ℝ) 1) : (annulusClosure hT hY).inclT (r, (1, ⟨1 / 2, by norm_num⟩)) =
        middleCircle T (.const 1) (Circle.exp (π * (r : ℝ))) := by
      refine congrArg (gluing T).inr (Subtype.ext ?_)
      show torusPoint 1 (Circle.exp (π / 2 * (1 + 2 * (1 / 2)))) _ = torusPoint 1 (Circle.exp π) _
      norm_num
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      have hr : Complex.arg z / π ∈ Icc (-1 : ℝ) 1 :=
        ⟨by rw [le_div_iff₀ pi_pos]; linarith [Complex.neg_pi_lt_arg z],
          by rw [div_le_one pi_pos]; exact Complex.arg_le_pi z⟩
      refine ⟨(⟨_, hr⟩, _), rfl, (h1 _).trans ?_⟩
      rw [mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]
    · rintro ⟨⟨r, p⟩, rfl, rfl⟩
      exact ⟨_, (h1 r).symm⟩

/-- **Every knot of the 3-sphere has a preferred closure with a standard curve**: the closure of a
Seifert map. -/
theorem exists_isPreferredClosure_isStandardCurve
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (G : Sutured.KnotClosure K) (w : Set G.Y), IsPreferredClosure G ∧
      IsStandardCurve G.closure w :=
  let ⟨_, _, _, _, h⟩ := exists_isSeifertMap K
  ⟨seifertClosure h, _, isPreferredClosure_seifertClosure h,
    isStandardCurve_annulusClosure h.preservesOrientation (preserves_seifertClosure h)⟩

end FurtherProofs.InstantonKnot

end
