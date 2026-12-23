/-
The function dual to the surface in the closed manifold of a knot, squeezed to a thin band.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Signed
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Duals
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.HalfAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Narrow

/-!
# The narrow dual function

A compact set off the surface dual to the angle lies outside a thin enough band around the surface.
The function to the circle that turns once in this band is `1` next to the compact set.

## Main definitions and results

* `FurtherProofs.PropertyP.narrowDual`
* `FurtherProofs.PropertyP.exists_eventually_narrowDual_eq_one`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L) (c : ℝ)

/-- The function to the circle that turns once in a band around the surface, thin for large `c`. -/
def narrowDual (p : Closed T) : ℂ := -narrow c (surfaceDual T p)

/-- The function is smooth. -/
theorem contMDiff_narrowDual : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (narrowDual T c) :=
  contDiff_narrow.neg.contMDiff.comp (contMDiff_surfaceDual T)

/-- The function has norm one. -/
theorem norm_narrowDual (p : Closed T) : ‖narrowDual T c p‖ = 1 := by
  rw [narrowDual, norm_neg, norm_narrow, norm_surfaceDual]

/-- On the surface the function is opposite to the function dual to the surface. -/
theorem narrowDual_eventuallyEq {p : Closed T} (hp : surfaceDual T p = 1) :
    narrowDual T c =ᶠ[𝓝 p] fun q => -surfaceDual T q := by
  filter_upwards [(contMDiff_surfaceDual T).continuous.continuousAt.eventually
    (narrowAngle_eventuallyEq (c := c) (z := surfaceDual T p) (by simp [hp]) (by simp [hp]))]
    with q hq
  simp [narrowDual, narrow, hq]

/-- The function takes the value `-1` on the surface. -/
theorem narrowDual_eq_neg_one_iff (p : Closed T) : narrowDual T c p = -1 ↔ surfaceDual T p = 1 := by
  refine ⟨fun h => ?_, fun h =>
    (narrowDual_eventuallyEq T c h).self_of_nhds.trans (congrArg Neg.neg h)⟩
  refine eq_one_of_exp_narrowAngle (c := c) (t := 1) (norm_surfaceDual T p) ⟨zero_le_one, le_rfl⟩ ?_
  rw [Complex.ofReal_one, one_mul]
  exact neg_inj.1 h

/-- **Thin bands.** Next to a compact set off the surface a thin enough function is `1`. -/
theorem exists_eventually_narrowDual_eq_one {A : Set (Closed T)} (hA : IsCompact A)
    (h : ∀ p ∈ A, surfaceDual T p ≠ 1) : ∃ c, ∀ p ∈ A, ∀ᶠ q in 𝓝 p, narrowDual T c q = 1 := by
  have hs := Complex.continuous_re.comp (contMDiff_surfaceDual T).continuous
  obtain ⟨c, -, hc⟩ := exists_pos_add_mul hA (p := fun _ => -1)
    (q := fun p => 1 - (surfaceDual T p).re) continuousOn_const
    (continuous_const.sub hs).continuousOn
    (fun p _ => sub_nonneg.2 ((Complex.re_le_norm _).trans_eq (norm_surfaceDual T p)))
    fun p hp hq => absurd hq (sub_pos.2 (re_lt_one (norm_surfaceDual T p) (h p hp))).ne'
  have h1 : Continuous fun p => -1 + c * (1 - (surfaceDual T p).re) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub hs))
  refine ⟨c, fun p hp => ?_⟩
  filter_upwards [h1.continuousAt.eventually_const_lt (hc p hp)] with q hq
  rw [narrowDual, narrow_eq_neg_one (norm_surfaceDual T q) (by linarith), neg_neg]

end FurtherProofs.PropertyP

end
