/-
Solutions of the monopole equations on a neck, for perturbations which depend on the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed

/-!
# Solutions on a neck

The perturbation of the slices of a neck may depend on the time.  Then the equation is that of a
trajectory for this perturbation, up to gauge transformations.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.SolvesOn`: solutions during some times.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.solvesOn_iff`: the equation with the perturbation
  of the neck.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck)

/-- During the times `J` the pair `v` solves the equation with the perturbations `q t` of the
slices. -/
def SolvesOn (q : ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice)
    (J : Set ℝ) (v : M → PairSpace) : Prop :=
  ∀ t ∈ J, ∀ y, S.equation v (N.map (t, y)) +
    N.datum.pathEquiv (0, fun t => q t (N.slice v t)) (t, y) = 0

variable {N} {q q' : ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
  {J J' : Set ℝ} {v : M → PairSpace}

theorem SolvesOn.mono (h : N.SolvesOn q J v) (hJ : J' ⊆ J) : N.SolvesOn q J' v :=
  fun t ht => h t (hJ ht)

/-- Only the perturbations during these times matter. -/
theorem SolvesOn.congr (h : N.SolvesOn q J v) (hq : ∀ t ∈ J, q' t = q t) : N.SolvesOn q' J v := by
  intro t ht y
  have h1 : N.datum.pathEquiv (0, fun t => q' t (N.slice v t)) (t, y) =
      N.datum.pathEquiv (0, fun s => q' t (N.slice v s)) (t, y) := rfl
  rw [h1, hq t ht]
  exact h t ht y

/-- **The equation with the perturbation of the neck.** -/
theorem solvesOn_iff (hJ : J ⊆ N.times) : N.SolvesOn (fun _ => N.datum.perturbation) J v ↔
    ∀ t ∈ J, ∀ y, S.equation v (N.map (t, y)) + N.term 1 v (N.map (t, y)) = 0 := by
  refine forall₂_congr fun t ht => forall_congr' fun y => ?_
  have h1 : (t, y) ∈ N.map.source := N.source_map ▸ ⟨hJ ht, mem_univ y⟩
  rw [term, if_pos (N.map.map_source h1), N.map.left_inv h1, Pi.one_apply, one_smul]

end FurtherProofs.MonopoleKnot.SpincBundle.Neck
