/-
Tori, loops and densities that belong to no cylinder datum.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.CoreTori

/-!
# What is no cylinder datum

A torus may be immersed along its core and still fold up nearer the boundary of the disc, or be
immersed off its core alone; its core may lie in the singular set; an immersed strip may fail to
close up, and a density may have integral one and reach the boundary of the disc: none of these
occurs in a cylinder datum.

## Main results

* `GaugeAnalysis.CylinderExamples.q_ne_pinchedTorus`, `GaugeAnalysis.CylinderExamples.q_ne_coreTorus`,
  `GaugeAnalysis.CylinderExamples.q_ne_planeTorus`, `GaugeAnalysis.CylinderExamples.q_ne_helix`,
  `GaugeAnalysis.CylinderExamples.μ_ne_wideDensity`.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel

/-- A torus whose circles shrink to a point inside the disc, though its core is immersed. -/
def pinchedTorus (t : ℝ) (y : Disc) : Coord 3 :=
  pt (y 1) ((1 + 2 * y 0) * Real.cos t) ((1 + 2 * y 0) * Real.sin t)

/-- The pinched torus is smooth. -/
theorem contDiff_pinchedTorus : ContDiff ℝ ∞ fun p : ℝ × Disc => pinchedTorus p.1 p.2 := by
  have c : ∀ k : Fin 2, ContDiff ℝ ∞ fun p : ℝ × Disc => p.2 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × Disc => 1 + 2 * p.2 0 :=
    contDiff_const.add (contDiff_const.mul (c 0))
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact c 1
  · exact hr.mul (Real.contDiff_cos.comp contDiff_fst)
  · exact hr.mul (Real.contDiff_sin.comp contDiff_fst)

/-- **Immersion is asked on the whole disc**: no datum has the pinched torus. -/
theorem q_ne_pinchedTorus {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) : D.q k ≠ pinchedTorus := fun h => by
  set y : Disc := WithLp.toLp 2 ![-(1 / 2), 0] with hy
  have hy0 : 1 + 2 * y 0 = 0 := by rw [hy]; norm_num
  have hn : ‖y‖ ≤ 1 := by
    rw [hy, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
  have hi := D.immersion_q k 0 y hn
  rw [h, mfderiv_eq_fderiv] at hi
  have hd := ((contDiff_pinchedTorus.differentiable (by simp)) ((0 : ℝ), y)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => pinchedTorus s y) 0 0 := by
    have e : (fun s : ℝ => pinchedTorus s y) = fun _ => pt (y 1) 0 0 :=
      funext fun s => by simp only [pinchedTorus, hy0, zero_mul]
    rw [e]
    exact hasDerivAt_const _ _
  have hcomp : HasDerivAt (fun s : ℝ => pinchedTorus s y)
      (fderiv ℝ (fun p : ℝ × Disc => pinchedTorus p.1 p.2) ((0 : ℝ), y) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y)) (0 : ℝ) hd
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
  have hzero := hcomp.unique hline
  have := hi (a₁ := ((1 : ℝ), (0 : Disc))) (a₂ := 0) (hzero.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst this)

/-- **The tori are immersed along their cores**: no datum has the torus pinched along its core. -/
theorem q_ne_coreTorus {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w)
    (k : Fin D.l) : D.q k ≠ coreTorus := fun h => by
  have hi := D.immersion_q k 0 0 (by simp)
  rw [h, mfderiv_eq_fderiv] at hi
  have hz : fderiv ℝ (fun p : ℝ × Disc => coreTorus p.1 p.2) ((0 : ℝ), (0 : Disc))
      (0, EuclideanSpace.single 1 1) = 0 := by
    rw [fderiv_coreTorus]
    exact coord_ext fun k => by fin_cases k <;> simp
  have he := hi (a₁ := ((0 : ℝ), (EuclideanSpace.single 1 (1 : ℝ) : Disc))) (a₂ := 0)
    (hz.trans (map_zero _).symm)
  have := congrArg (fun q : ℝ × Disc => q.2 1) he
  simp at this
  exact one_ne_zero (this : (1 : ℝ) = 0)

/-- **The cores are regular**: with a singular plane in four-space, no datum has the torus whose
core lies in it. -/
theorem q_ne_planeTorus (A : BifoldAtlas 4 𝓘(ℝ, Coord 4) (Coord 4) {p | p 2 = 0 ∧ p 3 = 0})
    {U w : Set (Coord 4)} (D : CylinderDatum A U w) (k : Fin D.l) : D.q k ≠ planeTorus :=
  fun h => D.regular_q k 0 0 (by simp) (h ▸ ⟨by simp [planeTorus], by simp [planeTorus]⟩)

/-- A helical strip about the first axis. -/
def helix (t : ℝ) (y : Disc) : Coord 3 :=
  pt (y 1 + t) ((2 + y 0) * Real.cos t) ((2 + y 0) * Real.sin t)

/-- **Loops close up**: no datum has the helix. -/
theorem q_ne_helix {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l) :
    D.q k ≠ helix := fun h => by
  have := congrArg (fun z : Coord 3 => z 0) (D.periodic_q k 0 0)
  simp [h, helix, Real.pi_ne_zero] at this

/-- A bump of integral one that reaches the boundary of the disc. -/
def wideBump : ContDiffBump (0 : Disc) := ⟨1, 2, by norm_num, by norm_num⟩

/-- **The density stays inside the disc**: no datum has the wide bump. -/
theorem μ_ne_wideDensity {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) :
    D.μ ≠ wideBump.normed volume := fun h => by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set y : Disc := EuclideanSpace.single 0 1
  have hn : ‖y‖ = 1 := by simp [y]
  have hy : y ∈ Function.support (wideBump.normed volume) := by
    rw [wideBump.support_normed_eq, Metric.mem_ball, dist_zero_right, hn]
    norm_num [wideBump]
  exact hy (h ▸ hμ y (hn ▸ hr.le))

end GaugeAnalysis.CylinderExamples

end
