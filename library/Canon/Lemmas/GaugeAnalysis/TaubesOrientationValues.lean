/-
Values of every orientation data on the twist tube and on the hyperboloid.
-/
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicOrientation
import Canon.Lemmas.FloerApplications.Taubes.TwistOrientation
import Canon.Lemmas.FloerApplications.Taubes.Independence.Notions
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Main
import Canon.Lemmas.GaugeAnalysis.FramingIndex

/-!
# Orientation data on two models

On the twist tube every orientation data runs once round the axis in time one, and in the frame
`∂x` every cover of the axis, not only the simple one, has the orientation of the empty border.  On
the hyperboloid a framing of the end in the radial frame has odd index and evenly many unknowns,
so it has an odd number of equations.

## Main results

* `GaugeAnalysis.TaubesOrientation.exists_start_axis_period_eq_one`: start and period on the axis.
* `GaugeAnalysis.TaubesOrientation.relSign_framing_axis`: the orientation of every elliptic cover.
* `GaugeAnalysis.TaubesOrientation.odd_framing_circle`: the parity on the hyperbolic circle.
-/

open scoped Manifold ContDiff
open Set Manifold3 EmbeddedContact SingularInstanton FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis.TaubesOrientation

/-- Every orientation data on the twist tube starts on the axis and has the period one there,
not a multiple of it. -/
theorem exists_start_axis_period_eq_one
    (d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1)) :
    (∃ a, d.start (range SaddleTube.axis) = some (SaddleTube.axis a)) ∧
      d.period (range SaddleTube.axis) = 1 := by
  have hC : range SaddleTube.axis ∈ reebOrbits (TwistTube.twistForm 1) := by
    rw [TwistModel.reebOrbits_eq]; rfl
  obtain ⟨γ, ⟨hT, hγ, hper, hinj⟩, hr, hx⟩ := d.isReebOrbit _ hC
  set T := d.period (range SaddleTube.axis)
  obtain ⟨a, ha⟩ : γ 0 ∈ range SaddleTube.axis := hr ▸ mem_range_self 0
  refine ⟨⟨a, by rw [hx, ha]⟩, ?_⟩
  have hflow : γ = fun t => SaddleTube.axis (a + t) :=
    Reeb.trajectory_eq (TwistTube.isContactForm_twistForm 1) (TwistModel.isReebFlow_flow 1) hγ
      (by
        rw [show (fun t => SaddleTube.axis (a + t)) =
            fun t => TwistTube.flow 1 t (SaddleTube.axis a) from
          funext fun t => (TwistModel.flow_axis 1 a t).symm]
        exact (TwistModel.isReebFlow_flow 1).2.2 _) (t₀ := 0) (by simpa using ha.symm)
  have hz := congrArg (fun r : SolidTube => r.2) ((congrFun hflow T).symm.trans
    ((zero_add T ▸ hper 0).trans (congrFun hflow 0)))
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1
    (show (T : UnitAddCircle) = 0 by simpa [SaddleTube.axis] using hz)
  have hTn : T = n := by simpa using hn.symm
  rw [hTn] at hT hinj ⊢
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hT
  rcases h1.eq_or_lt with h1 | h1
  · simp [← h1]
  · refine absurd (hinj (show (0 : ℝ) ∈ Ico (0 : ℝ) n from ⟨le_rfl, hT⟩)
      (show (1 : ℝ) ∈ Ico (0 : ℝ) n from ⟨zero_le_one, by exact_mod_cast h1⟩) ?_) zero_ne_one
    rw [hflow]
    exact Prod.ext rfl (by simp [SaddleTube.axis])

/-- In the frame `∂x` every cover of the elliptic axis has, in all orientation data, the
orientation of the empty border. -/
theorem relSign_framing_axis
    (hell : ¬ IsHyperbolicOrbit (TwistTube.twistForm 1) (range SaddleTube.axis))
    (d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1))
    (hf : d.frame (range SaddleTube.axis) = TwistStructure.field 1) {k : ℕ} (hk : 0 < k) :
    relSign (cylinderOperator fun _ _ => ((-(k : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      cylinderFields cylinderFields cylinderForms (d.framing (range SaddleTube.axis) k)
      FarFloer.Taubes.emptyBorder = 1 := by
  have hC : range SaddleTube.axis ∈ reebOrbits (TwistTube.twistForm 1) := by
    rw [TwistModel.reebOrbits_eq]; rfl
  obtain ⟨⟨a, ha⟩, hT⟩ := exists_start_axis_period_eq_one d
  have h := d.isCanonical _ hC hell k hk _ (TwistModel.isReebFlow_flow 1) _ ha
  rw [hf, hT, funext (TwistModel.asymptoticPotential_axis 1 a _)] at h
  simp only [mul_one] at h
  have := relSign_eq_one_of_isCanonicalFraming h
    (isCanonicalFraming_emptyBorder (TwistModel.neg_natCast_ne hk))
  rwa [switchedPotential_scalar] at this

/-- In the radial frame from angle zero, in time `2π`, every orientation data on the hyperboloid
has an odd number of equations at the circle. -/
theorem odd_framing_circle
    (d : OrientationData Hyperboloid.form Hyperboloid.adaptedStructure)
    (hs : d.start (range Hyperboloid.circle) = some (Hyperboloid.circle 0))
    (hp : d.period (range Hyperboloid.circle) = 2 * Real.pi)
    (hf : d.frame (range Hyperboloid.circle) = Hyperbolic.radialField) :
    Odd (d.framing (range Hyperboloid.circle) 1).n := by
  obtain ⟨h, he, -⟩ := d.isFraming (range Hyperboloid.circle)
    (by rw [Hyperbolic.reebOrbits_eq]; rfl) 1 ⟨one_pos, fun _ => rfl⟩ _
    Hyperboloid.isReebFlow_flow _ hs
  rw [hp, hf, Nat.cast_one, one_mul, Hyperbolic.endOperator_circle] at h
  have hi := index_eq_index (isLinearOn_cylinderOperator Hyperbolic.potential) h
    Hyperbolic.isFraming_framingBorder
  rw [show Hyperbolic.framingBorder.m = 0 from rfl,
    show Hyperbolic.framingBorder.n = 1 from rfl] at hi
  rw [show (d.framing (range Hyperboloid.circle) 1).n =
    (d.framing (range Hyperboloid.circle) 1).m + 1 by push_cast at hi; omega]
  exact he.add_one

end GaugeAnalysis.TaubesOrientation

end
