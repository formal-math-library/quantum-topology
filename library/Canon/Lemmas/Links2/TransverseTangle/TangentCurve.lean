/-
Curves on the once-punctured torus that touch the longitude.
-/
import Canon.Lemmas.Links2.NormalCurve.TorusCurves
import Canon.Published2.NormalCurve.Basic

/-!
# Curves tangent to the longitude

The once-punctured torus is cut into two ideal triangles by the meridian, the longitude and the
diagonal.  A curve whose first angle has derivative zero at a point of the longitude is tangent to
the longitude there.

* `Published2.TransverseTangle.not_isTransverseAtB_angleCurve`: such a curve is not transverse to
  the longitude.
* `Published2.TransverseTangle.isCurveSystem_smallCircle`: the small circles are multicurves.
* `Published2.TransverseTangle.not_isTransverseAtB_smallCircle`: the circle of radius `1 / 8` about
  the point `(1 / 8, 1 / 2)` touches the longitude.
-/

open scoped Manifold ContDiff Topology
open Set Real Surface Published2.NormalCurve

attribute [local instance] finrank_real_complex_fact'

namespace Published2.TransverseTangle

/-- A curve with velocity along the longitude is not transverse to the longitude. -/
theorem not_isTransverseAtB_angleCurve {u v : ℝ → ℝ} {t₀ : ℝ} (hu : HasDerivAt u 0 t₀)
    (hv : ContDiff ℝ ∞ v) (h : ∀ t, Circle.exp (2 * π * v t) ≠ 1)
    (h1 : Circle.exp (2 * π * u t₀) = 1) :
    ¬ Skein.IsTransverseAtB ((𝓡 1).prod (𝓡 1)) (IdealTriangulation.puncturedTorus.edgeSet 1)
      (angleCurve u v h) t₀ := by
  intro hT
  let B : ℝ × ℝ → puncturedTorus := fun x =>
    ⟨(Circle.exp (2 * π * x.1), Circle.exp (2 * π * v x.2)), fun e => h x.2 (congrArg Prod.snd e)⟩
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ B := by
    rw [Manifold.contMDiff_opens_iff]
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun x : ℝ × ℝ => Circle.exp (2 * π * x.1) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun x : ℝ × ℝ => Circle.exp (2 * π * v x.2) :=
      contMDiff_circleExp.comp (contDiff_const.mul (hv.comp contDiff_snd)).contMDiff
    exact h1.prodMk h2
  have hmem : ∀ y, B (u t₀, y) ∈ IdealTriangulation.puncturedTorus.edgeSet 1 := fun y => by
    rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    exact h1
  obtain ⟨U, hU, φ, hφ, hz, d, hd, hφd⟩ := hT
  have hU' : U ∈ 𝓝 (B (u t₀, t₀)) := hU
  have hG : DifferentiableAt ℝ (φ ∘ B) (u t₀, t₀) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact ((hφ.contMDiffAt hU').mdifferentiableAt (by simp)).comp (u t₀, t₀)
      (hB.mdifferentiable (by simp) (u t₀, t₀))
  have hv : HasDerivAt (fun y : ℝ => (φ ∘ B) (u t₀, y))
      (fderiv ℝ (φ ∘ B) (u t₀, t₀) (0, 1)) t₀ :=
    hG.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ (u t₀)).prodMk (hasDerivAt_id t₀))
  have hv0 : HasDerivAt (fun y : ℝ => (φ ∘ B) (u t₀, y)) 0 t₀ := by
    refine (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    have : ∀ᶠ y : ℝ in 𝓝 t₀, B (u t₀, y) ∈ U :=
      (hB.continuous.comp (Continuous.prodMk_right (u t₀))).continuousAt hU'
    filter_upwards [this] with y hy
    exact (hz.le ⟨hmem y, hy⟩).2
  have hγ : HasDerivAt ((φ ∘ B) ∘ fun t : ℝ => (u t, t)) (fderiv ℝ (φ ∘ B) (u t₀, t₀) (0, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (u t, t)) t₀ hG.hasFDerivAt
      (hu.prodMk (hasDerivAt_id t₀))
  exact hd ((hφd.unique hγ).trans (hv.unique hv0))

/-- The small circles are multicurves. -/
theorem isCurveSystem_smallCircle (p : ℝ) (q : Icc (1 / 4 : ℝ) (3 / 4)) :
    IsCurveSystem ((𝓡 1).prod (𝓡 1)) fun _ : Fin 1 => smallCircle p q where
  finite := inferInstance
  contMDiff _ := contMDiff_smallCircle p q
  periodic _ := periodic_smallCircle p q
  velocity_ne_zero _ := velocity_smallCircle_ne_zero p q
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  eq_of_apply_eq _ _ _ _ h := ⟨Subsingleton.elim _ _, exists_int_of_smallCircle_eq p q h⟩

/-- The circle of radius `1 / 8` about the point `(1 / 8, 1 / 2)` touches the longitude at the time
`1 / 2`, without crossing it. -/
theorem not_isTransverseAtB_smallCircle :
    smallCircle (1 / 8) ⟨1 / 2, by norm_num⟩ (1 / 2) ∈ IdealTriangulation.puncturedTorus.edgeSet 1 ∧
      ¬ Skein.IsTransverseAtB ((𝓡 1).prod (𝓡 1)) (IdealTriangulation.puncturedTorus.edgeSet 1)
        (smallCircle (1 / 8) ⟨1 / 2, by norm_num⟩) (1 / 2) := by
  have hπ : 2 * π * (1 / 2) = π := by ring
  have h0 : Circle.exp (2 * π * (1 / 8 + cos (2 * π * (1 / 2)) / 8)) = 1 := by
    rw [hπ, cos_pi]
    norm_num
  refine ⟨?_, not_isTransverseAtB_angleCurve ?_ (by fun_prop) _ h0⟩
  · rw [IdealTriangulation.puncturedTorus_edgeSet_one]
    exact h0
  · have := (hasDerivAt_smallCircle (1 / 8) (1 / 2) (1 / 2)).1
    rwa [hπ, sin_pi, neg_zero, zero_mul, zero_div] at this

end Published2.TransverseTangle
