/-
Trajectories up to isomorphism and translation in time.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.GaugeAnalysis.WebFlowLines

/-!
# Unparametrised trajectories

A translate in time of a trajectory of index one is one between the same classes and gives the
same unparametrised trajectory.  Two trajectories give the same one exactly if, after a
translation in time, a single isomorphism of marked connections carries the connection of each
time to that of the other: the relation whose classes are counted is an equivalence relation.

## Main results

* `GaugeAnalysis.exists_trajectory_translate`: translates give the same unparametrised trajectory.
* `GaugeAnalysis.unparametrisedTrajectory_eq_iff`: equality of unparametrised trajectories.
-/

open scoped Manifold ContDiff
open InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} (a : FloerData I S U w) {x y : a.CriticalClass}

/-- The marked connection of a trajectory at the time `t`. -/
def trajectorySlice (T : a.Trajectory x y) (t : ℝ) : MarkedConnection a.atlas U w where
  bundle := T.1.1.bundle
  form := T.1.2 t
  isConnection := by
    obtain ⟨_, _, _, hflow, -⟩ := T.2
    exact hflow.1 t
  spin := T.1.1.spin
  isMarking := T.1.1.isMarking

/-- A translate of a trajectory of index one is one between the same classes, and gives the same
unparametrised trajectory. -/
theorem exists_trajectory_translate (T : a.Trajectory x y) (s : ℝ) :
    ∃ T' : a.Trajectory x y, T'.1.1 = T.1.1 ∧ (∀ t, T'.1.2 t = T.1.2 (t + s)) ∧
      (Quot.mk _ T' : a.UnparametrisedTrajectory x y) = Quot.mk _ T := by
  obtain ⟨hx, β, hy, hflow, hind, ex, ey⟩ := T.2
  let T' : a.Trajectory x y := ⟨(T.1.1, fun t => T.1.2 (t + s)), hx, β, hy,
    isFlowLine_comp_add hx.1 hy.1 hflow s, hasIndex_comp_add _ _ _ hind s, ex, ey⟩
  refine ⟨T', rfl, fun _ => rfl, (Quot.sound ⟨fun _ _ => 1, s, ?_, ?_, fun t => ?_⟩).symm⟩
  · exact BifoldConnection.isBundleIso_refl _
  · exact BifoldConnection.isCompatible_refl _
  · exact BifoldConnection.carries_refl _

/-- Two trajectories give one unparametrised trajectory exactly if, after a translation in time,
one isomorphism of marked connections relates them at every time. -/
theorem unparametrisedTrajectory_eq_iff (T T' : a.Trajectory x y) :
    (Quot.mk _ T : a.UnparametrisedTrajectory x y) = Quot.mk _ T' ↔
      ∃ τ s, ∀ t, (trajectorySlice a T (t + s)).IsIso (trajectorySlice a T' t) τ := by
  refine ⟨fun h => ?_, fun ⟨τ, s, h⟩ => Quot.sound ⟨τ, s, (h 0).1, (h 0).2.2, fun t => (h t).2.1⟩⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel p q hpq =>
    obtain ⟨τ, s, hb, hc, hB⟩ := hpq
    exact ⟨τ, s, fun t => ⟨hb, hB t, hc⟩⟩
  | refl p =>
    exact ⟨fun _ _ => 1, 0, fun t => by simpa using BifoldConnection.isIso_refl _⟩
  | symm p q _ ih =>
    obtain ⟨τ, s, hτ⟩ := ih
    refine ⟨fun i x => star (τ i x), -s, fun t => ?_⟩
    have := BifoldConnection.isIso_symm (hτ (t + -s))
    rwa [neg_add_cancel_right] at this
  | trans p q r _ _ ih ih' =>
    obtain ⟨τ, s, hτ⟩ := ih
    obtain ⟨τ', s', hτ'⟩ := ih'
    refine ⟨fun i x => τ' i x * τ i x, s' + s, fun t => ?_⟩
    rw [← add_assoc]
    exact BifoldConnection.isIso_trans (hτ (t + s')) (hτ' t)

end GaugeAnalysis

end
