/-
The bundle of a model connection for a given defining function of the link.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle

/-!
# The bundle of a model connection for a given defining function

A simple function on the 3-sphere gives a metric with cone angle `π` along its zeros.  So each
defining function of a link gives an orbifold with the bundle of a model connection.

## Main definition

* `FurtherProofs.Orbifold.standardMetric`: the metric.

## Main result

* `FurtherProofs.Orbifold.exists_isSphere`
-/

open scoped Manifold ContDiff Quaternion
open Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- The metric on the double cover which is induced from the ambient space. -/
def standardMetric (ζ : SimpleFunction) : ConeMetric ζ where
  gram := coneMetric ζ.toFun
  form p := ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2
  contDiff_form := ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))
  form_smul p ξ r := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  isSymm_gram {y} _ := Matrix.IsSymm.ext fun a b => by
    simp [coneMetric, Matrix.one_apply, eq_comm, mul_comm]
  sum_gram {y} c z hy hz := by
    have h1 : z = (∑ a, c a • frameDeriv a ζ.toFun y.point) / (2 * y.root) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hy), mul_comm]
      exact hz
    have h2 : ‖y.root‖ ^ 2 = ‖ζ.toFun y.point‖ := by rw [← norm_pow, y.root_sq]
    rw [norm_sq_sum_smul_mul_imUnit y.norm_point, h1, norm_div, div_pow, norm_mul, mul_pow, h2,
      Complex.sq_norm, Complex.normSq_apply]
    simp [coneMetric, Matrix.one_apply, dotProduct, Fin.sum_univ_three]
    ring
  form_pos {y} c z _ h := by
    rw [norm_sq_sum_smul_mul_imUnit y.norm_point]
    obtain hc | hz := h
    · exact add_pos_of_pos_of_nonneg (by simpa using Matrix.dotProduct_star_self_pos_iff.2 hc)
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (by simpa using dotProduct_star_self_nonneg c)
        (sq_pos_of_pos (norm_pos_iff.2 hz))

/-- **The bundle of a model connection** for a given defining function of the link. -/
theorem exists_isSphere {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
    {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A) :
    ∃ (T : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F : QuaternionBundle T) (G R : Gram),
      IsSphere Γ.complement G A R F fun x => x.1 := by
  obtain ⟨T, F, h⟩ := DoubleCover.exists_isSphere (hζ := hζ) (standardMetric ζ)
    (GaugeAnalysis.isOrbifoldMetric_coneMetric hζ) hA
  exact ⟨T, F, _, _, h⟩

end FurtherProofs.Orbifold
