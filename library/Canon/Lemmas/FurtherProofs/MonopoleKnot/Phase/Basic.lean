/-
Gauge transformations between two pairs near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Semilinear

/-!
# Gauge transformations near an irreducible pair

Pairs of a form and a spinor near a pair `u` are written `u + v`.  If the spinor of `u` is not zero
far out, the gauge transformations between them are near one.

## Main definitions

* `FurtherProofs.MonopoleKnot.HasPhaseGap`: the potential `|φ|²` of a spinor has a gap.
* `FurtherProofs.MonopoleKnot.IsGaugeBetween T u v w g`: the map `g` carries `u + v` to `u + w`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The operator `d*d + |φ|²` on functions of class `L²_1` has a gap, with the constant `C`, which
also bounds `|φ|²` and the embedding in `L⁴`. -/
def HasPhaseGap [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] (T : MetricFrame I M 4) (φ : M → ℍ[ℝ]) (C : ℝ≥0) : Prop :=
  IsGapped (MetricBundle.trivial T ℝ).jetValue (MetricBundle.trivial T ℝ).jetGradient
    (fun x => ‖φ x‖ ^ 2) C

/-- The map `g` to the unit circle carries `u + v` to `u + w`. -/
structure IsGaugeBetween (T : MetricFrame I M 4) (u v w : M → PairSpace) (g : M → ℂ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ g
  norm_eq_one (x : M) : ‖g x‖ = 1
  gauge_eq : gauge T g (u + v) = u + w

namespace IsGaugeBetween

variable {u v w : M → PairSpace} {g : M → ℂ}

theorem fst_eq (h : IsGaugeBetween T u v w g) (x : M) :
    (w x).fst = (v x).fst - gaugeForm T g x := by
  have h1 : (u x).fst + (v x).fst - gaugeForm T g x = (u x).fst + (w x).fst :=
    congrArg WithLp.fst (congrFun h.gauge_eq x)
  rw [add_sub_assoc] at h1
  exact (add_left_cancel h1).symm

theorem snd_eq (h : IsGaugeBetween T u v w g) (x : M) :
    (w x).snd = phase (g x - 1) (u x).snd + phase (g x) (v x).snd := by
  have h1 : phase (g x) ((u x).snd + (v x).snd) = (u x).snd + (w x).snd :=
    congrArg WithLp.snd (congrFun h.gauge_eq x)
  rw [map_sub, LinearMap.sub_apply, phase_one, sub_add_eq_add_sub, ← map_add, h1,
    add_sub_cancel_left]

end IsGaugeBetween

end FurtherProofs.MonopoleKnot
