/-
Entries of the differential counted by trajectories themselves.
-/
import Canon.Lemmas.GaugeAnalysis.WebHomologyValues
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryClass

/-!
# Counting trajectories up to translation

The entries of the differential are read off the trajectories of index one themselves: if all
trajectories between two classes are translates of a single one, up to isomorphism, the entry is
one; if they are the translates of two unrelated ones, it is zero, the count being taken modulo
two.

## Main results

* `GaugeAnalysis.differential_single_eq_one_of_translates`: one trajectory up to translation.
* `GaugeAnalysis.differential_single_eq_zero_of_two`: two trajectories up to translation.
-/

open scoped Manifold ContDiff
open InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} (a : FloerData I S U w) [Finite a.CriticalClass] {x y : a.CriticalClass}

/-- If every trajectory from `x` to `y` is, up to isomorphism, a translate in time of one of
them, the entry of the differential from `x` to `y` is one. -/
theorem differential_single_eq_one_of_translates (T : a.Trajectory x y)
    (h : ∀ T' : a.Trajectory x y, ∃ τ s, ∀ t,
      (trajectorySlice a T (t + s)).IsIso (trajectorySlice a T' t) τ) :
    a.differential (Finsupp.single x 1) y = 1 := by
  have hu : ∀ q : a.UnparametrisedTrajectory x y, q = Quot.mk _ T :=
    Quot.ind fun T' => ((unparametrisedTrajectory_eq_iff a T T').2 (h T')).symm
  have : Subsingleton (a.UnparametrisedTrajectory x y) := ⟨fun p q => (hu p).trans (hu q).symm⟩
  have : Nonempty (a.UnparametrisedTrajectory x y) := ⟨Quot.mk _ T⟩
  have hc : Nat.card (a.UnparametrisedTrajectory x y) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨‹_›, ‹_›⟩
  rw [differential_single, hc, Nat.cast_one]

/-- If the trajectories from `x` to `y` are, up to isomorphism, the translates of two of them
that are not translates of one another, the entry is zero: the count is taken modulo two. -/
theorem differential_single_eq_zero_of_two (T₁ T₂ : a.Trajectory x y)
    (hne : ¬∃ τ s, ∀ t, (trajectorySlice a T₁ (t + s)).IsIso (trajectorySlice a T₂ t) τ)
    (h : ∀ T' : a.Trajectory x y, (∃ τ s, ∀ t, (trajectorySlice a T₁ (t + s)).IsIso (trajectorySlice a T' t) τ) ∨
      ∃ τ s, ∀ t, (trajectorySlice a T₂ (t + s)).IsIso (trajectorySlice a T' t) τ) :
    a.differential (Finsupp.single x 1) y = 0 := by
  have hc : Nat.card (a.UnparametrisedTrajectory x y) = 2 :=
    Nat.card_eq_two_iff.2 ⟨Quot.mk _ T₁, Quot.mk _ T₂,
      fun e => hne ((unparametrisedTrajectory_eq_iff a T₁ T₂).1 e),
      Set.eq_univ_of_forall <| Quot.ind fun T' => (h T').elim
        (fun h' => Or.inl ((unparametrisedTrajectory_eq_iff a T₁ T').2 h').symm)
        fun h' => Or.inr ((unparametrisedTrajectory_eq_iff a T₂ T').2 h').symm⟩
  rw [differential_single, hc]
  exact CharP.cast_eq_zero (ZMod 2) 2

end GaugeAnalysis

end
