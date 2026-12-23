/-
Trajectories in a region of the space of fields on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# Trajectories in a region

The trajectories of index one from `s` to `t` are to be counted in groups, for instance those near
one holomorphic curve.  A group is given by a region `b ≤ 0` in the space of fields on the cylinder
and by a condition `h`, which holds in this region at exactly one time of each of its trajectories.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.isCylinder`: the cylinder as a union of cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsTrajectoryOfIndex s t k w`: trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.cutOrbits s t h b`: the group of trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLocalCut s t h b c`: the condition singles out one
  translate of each of them.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum)

/-- The cylinder over a datum is one cylinder, whose halves are its ends. -/
theorem isCylinder : D.cylinder.IsCylinder fun _ : Unit => .refl (ℝ × D.Slice) where
  source_eq _ := rfl
  isIdentification_plus _ := D.spinc.plus.isIdentification_refl
  isIdentification_minus _ := D.spinc.minus.isIdentification_refl
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  iUnion_target := iUnion_const _
  exists_shift := ⟨1, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- There is a trajectory from `a` to `b`. -/
def IsJoined (a b : D.CriticalClass) : Prop :=
  ∃ γ, IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ

variable (s t : D.CriticalClass) (h b : (ℝ × D.Slice → PairSpace) → ℝ)

/-- The path `w` is a trajectory from `s` to `t` of index `k`. -/
def IsTrajectoryOfIndex (k : ℤ) (w : ℝ → MonopoleFloer.Field D.Slice) : Prop :=
  ∃ x y, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧ D.flow x y = k

/-- The path `w` is a trajectory from `s` to `t` of index at most one which satisfies the condition
`h` and lies in the region `b ≤ 0`. -/
structure IsCutAt (w : ℝ → MonopoleFloer.Field D.Slice) : Prop where
  exists_isFlowLine : ∃ x y, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧ D.flow x y ≤ 1
  eq_zero : h (D.pathEquiv (0, w)) = 0
  nonpos : b (D.pathEquiv (0, w)) ≤ 0

/-- The trajectories from `s` to `t` of index one which have a translate in the region `b ≤ 0` which
satisfies the condition `h`. -/
def cutOrbits : Set (Set (ℝ → BlownUp D.Slice)) :=
  {O | ∃ w, D.IsCutAt s t h b w ∧ O = unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
    fun τ => blowUp D.frame (w τ)}

/-- In the region `b ≤ 0` the condition `h` singles out one translate of each of these trajectories.
When the trajectory is moved to later times, the value of the condition falls there for `c = 1` and
grows for `c = -1`. -/
structure IsLocalCut (c : ℤˣ) : Prop where
  neg {w : ℝ → MonopoleFloer.Field D.Slice} : D.IsCutAt s t h b w → b (D.pathEquiv (0, w)) < 0
  eq_zero {w : ℝ → MonopoleFloer.Field D.Slice} {τ : ℝ} : D.IsCutAt s t h b w →
    D.IsCutAt s t h b (fun θ => w (θ + τ)) → τ = 0
  exists_hasDerivAt {w : ℝ → MonopoleFloer.Field D.Slice} : D.IsCutAt s t h b w →
    ∃ m : ℝ, SignType.sign m = -(c : ℤ) ∧ HasDerivAt (fun τ : ℝ =>
      h (D.pathEquiv (0, w) + τ • D.pathEquiv (0, timeDeriv 1 w))) m 0

end FurtherProofs.MonopoleKnot.SliceDatum
