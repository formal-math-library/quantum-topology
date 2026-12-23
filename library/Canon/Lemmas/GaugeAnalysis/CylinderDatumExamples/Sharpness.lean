/-
The periods, the supports and the invariance of the data of cylinder functions are sharp.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples

/-!
# Sharper non-examples of cylinder data

A loop that closes up after two turns only, and a density positive on the whole open disc, are in
no cylinder datum.  The function is invariant under one conjugation of all holonomies together and
need not be under a conjugation of each by itself: the real part of the product of two is such a
function.

## Main results

* `GaugeAnalysis.CylinderExamples.q_ne_halfSpeed`, `GaugeAnalysis.CylinderExamples.μ_ne_fullDensity`: the
  non-examples.
* `GaugeAnalysis.CylinderExamples.productDatum`, `GaugeAnalysis.CylinderExamples.productDatum_not_separate`:
  invariance is joint.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.CircleModel

/-- The linking torus run at half speed: it closes up after `4π` only. -/
def halfSpeedTorus (t : ℝ) (y : Disc) : Coord 3 := linkingTorus (t / 2) y

/-- **Loops close up after `2π`**: no datum has the torus at half speed. -/
theorem q_ne_halfSpeed {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) : D.q k ≠ halfSpeedTorus := fun h => by
  have := congrArg (fun z : Coord 3 => z 1) (D.periodic_q k 0 0)
  simp [h, halfSpeedTorus, linkingTorus] at this
  linarith

/-- A bump of integral one whose support is the whole closed disc. -/
def fullBump : ContDiffBump (0 : Disc) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- **The support is a compact subset of the open disc**: no datum has that bump. -/
theorem μ_ne_fullDensity {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) :
    D.μ ≠ fullBump.normed volume := fun h => by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set s : ℝ := max r 0
  have hs1 : (1 + s) / 2 < 1 := by linarith [max_lt hr zero_lt_one]
  have hs0 : 0 ≤ (1 + s) / 2 := by linarith [le_max_right r 0]
  set y : Disc := EuclideanSpace.single 0 ((1 + s) / 2)
  have hn : ‖y‖ = (1 + s) / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hy : y ∈ Function.support (fullBump.normed volume) := by
    rw [fullBump.support_normed_eq, Metric.mem_ball, dist_zero_right, hn]
    simpa [fullBump] using hs1
  refine hy (h ▸ hμ y ?_)
  rw [hn]
  linarith [le_max_left r 0, max_lt hr zero_lt_one]

/-- The real part of the product of two quaternions is unchanged by one conjugation of both. -/
theorem re_mul_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (u v : ℍ[ℝ]) :
    (g * u * star g * (g * v * star g)).re = (u * v).re := by
  have h1 : star g * g = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg]
    simp
  rw [show g * u * star g * (g * v * star g) = g * (u * (star g * g) * v) * star g by
    simp [mul_assoc], h1, mul_one, re_conj hg]

/-- The linking torus counted twice, both marked, with the real part of the product of the two
lifted holonomies. -/
def productDatum : CylinderDatum (smoothAtlas 3) univ FlatModel.axis where
  l := 2
  q _ := linkingTorus
  marked _ := true
  h p := (p.1 0 * p.1 1).re
  μ := densityBump.normed volume
  contMDiff_q _ := contDiff_linkingTorus.contMDiff
  periodic_q _ y t := by simp [linkingTorus]
  immersion_q _ t _ hy := injective_mfderiv_linkingTorus t (neg_one_le hy)
  regular_q _ _ _ _ := id
  marked_q _ t _ _ hy := ⟨mem_univ _, linkingTorus_notMem_axis t (neg_one_le hy)⟩
  base_q _ _ _ _ := rfl
  contDiff_h := contDiff_re.comp
    (((contDiff_apply ℝ ℍ[ℝ] (0 : Fin 2)).comp contDiff_fst).mul
      ((contDiff_apply ℝ ℍ[ℝ] (1 : Fin 2)).comp contDiff_fst))
  invariant_h g R hg u v := re_mul_conj hg.1 (u 0) (u 1)
  contDiff_μ := densityBump.contDiff_normed
  nonneg_μ _ := densityBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun _ => density_eq_zero⟩
  integral_μ := densityBump.integral_normed

/-- **Invariance is joint**: conjugating the first holonomy alone changes that function. -/
theorem productDatum_not_separate :
    ∃ (g : Fin 2 → ℍ[ℝ]) (R : Fin 2 → End3) (u : Fin 2 → ℍ[ℝ]) (v : Fin 2 → End3),
      (∀ k, LiftsRotation (g k) (R k)) ∧
        productDatum.h (fun k => g k * u k * star (g k), fun k => R k * v k * star (R k)) ≠
          productDatum.h (u, v) := by
  refine ⟨![unitJ, 1], ![ofMatrix (Matrix.diagonal ![-1, 1, -1]), 1], ![unitI, unitI], ![1, 1],
    fun k => ?_, ?_⟩
  · fin_cases k
    · exact liftsRotation_unitJ
    · exact liftsRotation_one
  · simp [productDatum, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
    norm_num

end GaugeAnalysis.CylinderExamples

end
