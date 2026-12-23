/-
The annulus in a tube between a knot and its parallel, and the crossing of meridian and longitude.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingFamilies
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame
import Canon.Lemmas.Knot.TubeTopology

/-!
# The annulus between a knot and its parallel

In a tube of a knot the radii at a fixed angle form an annulus between the knot and its parallel at
this angle.  For the parallel of a frame for winding diagrams, the outer end of the annulus is the
longitude, which crosses the meridian once.

## Main definitions and results

* `FloerAnalysis.Surgery.tubeAnnulus`: the annulus.
* `FloerAnalysis.Surgery.isEmbedding_tubeAnnulus`: it is embedded.
* `FloerAnalysis.Surgery.WindingFrame.exists_isCrossingChart_long`: a chart in which meridian and
  longitude are the axes.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

/-- The meridian and the longitude of a frame for winding diagrams have a crossing chart where they
meet. -/
theorem WindingFrame.exists_isCrossingChart_long {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} (F : WindingFrame S d) :
    ∃ c, IsCrossingChart univ (range (F.core F.μ)) (range F.long) (F.band F.μ (F.s₀, 0)) c := by
  have hcross : CurveFamily.Crosses (fun _ : Fin 1 => F.core F.μ) fun _ => F.long := by
    intro _ _ u v e
    obtain ⟨s, rfl, hs⟩ := F.exists_core_eq F.μ u
    obtain ⟨rfl, k, hk⟩ := F.eq_of_long_eq (p := (s, 0)) (by simp) (e.symm.trans hs)
    have hc := F.velocity_graph F.μ (h := 0) contDiff_const (fun _ => rfl) (fun _ => by simp) s
    have hl : velocity F.long (Circle.exp 0) = Isotopy.bandDeriv (F.band F.μ) (s, 0) (0, 1) := by
      refine (F.isBand F.μ).velocity_eq ((F.isRadius.isSmoothEmbedding.contMDiff.comp
        contMDiff_circleExp).of_le (by simp)) (q := fun r : ℝ => (s, r))
        ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)) ?_
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with r hr
      rw [F.isRadius.apply_exp r hr, show s = F.s₀ + k * (2 * π) by linarith,
        (F.isBand F.μ).periodic_int]
    rw [WindingFrame.core, hc, hl]
    exact (F.isBand F.μ).im_conj_mul_ne_zero (by simp) (by simp)
  have h := MOV.exists_isCrossingChart_of_crosses
    (TorusChart.isCurveFamily (c := fun _ : Fin 1 => F.core F.μ)
      (fun _ => F.isSmoothEmbedding_core F.μ) fun i j hij => absurd (Subsingleton.elim i j) hij)
    (TorusChart.isCurveFamily (fun _ => F.isRadius.isSmoothEmbedding)
      fun i j hij => absurd (Subsingleton.elim i j) hij) hcross (p := F.band F.μ (F.s₀, 0))
  simp only [circleSet, iUnion_const] at h
  exact h ⟨⟨Circle.exp F.s₀, F.core_exp _ _⟩, Circle.exp 0, F.isRadius.apply_exp 0 (by simp)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- The annulus in a tube of a knot between the knot and its parallel at the angle `θ`. -/
def tubeAnnulus (T : Knot.Tube K) (θ : ℝ) (x : unitInterval × Circle) : Y :=
  T 0 (Complex.arg x.2, ((x.1 : ℝ) : ℂ) * Circle.exp θ)

variable (T : Knot.Tube K) (θ : ℝ)

/-- The annulus at a real parameter of the knot. -/
theorem tubeAnnulus_exp (r : unitInterval) (a : ℝ) :
    tubeAnnulus T θ (r, Circle.exp a) = T 0 (a, ((r : ℝ) : ℂ) * Circle.exp θ) :=
  T.apply_arg_exp 0 a _

/-- The annulus is embedded. -/
theorem isEmbedding_tubeAnnulus [T2Space Y] : Topology.IsEmbedding (tubeAnnulus T θ) := by
  have hc : Continuous (tubeAnnulus T θ) := by
    have h := (T.continuous_apply_int_mul_arg 0 1).comp (by fun_prop :
      Continuous fun x : unitInterval × Circle => (x.2, ((x.1 : ℝ) : ℂ) * Circle.exp θ))
    simp only [Int.cast_one, one_mul] at h
    exact h
  refine (hc.isClosedEmbedding fun x y h => ?_).isEmbedding
  obtain ⟨r, u⟩ := x
  obtain ⟨r', u'⟩ := y
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u
  obtain ⟨a', rfl⟩ := Circle.exp_surjective u'
  rw [tubeAnnulus_exp, tubeAnnulus_exp] at h
  obtain ⟨-, hr, k, hk⟩ := T.injective h
  refine Prod.ext (Subtype.ext ?_) (Circle.exp_eq_exp.2 ⟨k, by linarith⟩)
  exact_mod_cast mul_right_cancel₀ (Circle.coe_ne_zero _) hr

end FloerAnalysis.Surgery

end
