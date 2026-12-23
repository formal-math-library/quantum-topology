/-
Kirby tangles in the cube which show Kirby tangles in any box.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.StatementNotions.KirbyUpright

/-!
# Kirby tangles in the cube which show a Kirby tangle

The arcs of a Kirby tangle in a box of any size may meet the faces in any direction.  A Kirby tangle
in the cube shows it when an isotopy with free ends leads from one to the other.

## Main definitions

* `Kirby.CubeTangle.Shows`: the Kirby tangles which a Kirby tangle in the cube shows.

## Main results

* `Kirby.CubeTangle.exists_shows`: every Kirby tangle is shown by one in the cube.
-/

open Metric Set StatementNotions

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {a c m : ℕ}

/-- The Kirby tangle `L` in the cube **shows** the Kirby tangle `K`: an isotopy with free ends leads
from `K` to a Kirby tangle with the points and the disks of `L`. -/
def Shows (L : CubeTangle X Y) (K : KirbyTangle a c m) : Prop :=
  ∃ M : KirbyTangle a c m, K.FreeEndIsotopic M ∧ M.width = 1 ∧ M.height = 1 ∧
    M.carrier = L.undotted ∧ (range fun i => M.disk i '' closedBall 0 1) = L.disks

theorem shows_self (L : CubeTangle X Y) : L.Shows L.toKirbyTangle :=
  ⟨_, .refl _, L.width_eq, L.height_eq, rfl, rfl⟩

theorem Shows.of_freeEndIsotopic {K K' : KirbyTangle a c m} {L : CubeTangle X Y} (h : L.Shows K)
    (hK : K.FreeEndIsotopic K') : L.Shows K' := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M, hK.symm.trans h1, h2⟩

/-- **Every Kirby tangle is shown by one in the cube.** -/
theorem exists_shows (K : KirbyTangle a c m) :
    ∃ (X Y : Finset ℝ) (L : CubeTangle X Y), L.Shows K := by
  have hf := FramedTangleB.isIncrDiffeo_const_mul (inv_pos.2 K.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (inv_pos.2 K.height_pos)
  obtain ⟨M, hM, hw, hh, hv⟩ :=
    (K.rescale hf hg (mul_zero _) (mul_zero _)).exists_freeEndIsotopic_hasVerticalEnds
  have hw' : M.width = 1 := hw.trans (inv_mul_cancel₀ K.width_pos.ne')
  have hh' : M.height = 1 := hh.trans (inv_mul_cancel₀ K.height_pos.ne')
  exact ⟨_, _, ⟨M, hw', hh', rfl, rfl, hv⟩, M,
    .trans (.of_isRescaling (K.isRescaling_rescale hf hg _ _)) hM, hw', hh', rfl, rfl⟩

end Kirby.CubeTangle

end
