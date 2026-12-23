/-
The pushes of slabs and balls as motions off closed sets.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.ChartPush
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.RadialPush

/-!
# The pushes of slabs and balls

The radial push of a slab is a motion of the slab off its axis that moves only the points at
radius at most `2` and height at most `3 / 4`; the radial push of a ball is a motion of space
off the origin that moves only the points at distance at most `2`. So both act on a manifold
through disjoint charts.

## Main results

* `LatticeConjectures.Skein.isPush_slabPush`, `LatticeConjectures.Skein.isPush_ballPush`.
-/

open Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The distance from the origin is continuous. -/
theorem continuous_spaceNorm : Continuous spaceNorm := by
  unfold spaceNorm
  fun_prop

/-- The slab is open. -/
theorem isOpen_slabDom : IsOpen slabDom :=
  (isOpen_lt continuous_planarNorm continuous_const).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))

/-- The coordinates are at most the distance from the axis. -/
theorem abs_le_planarNorm (p : ℝ × ℝ × ℝ) : |p.1| ≤ planarNorm p ∧ |p.2.1| ≤ planarNorm p := by
  rw [← sqrt_sq_eq_abs, ← sqrt_sq_eq_abs, planarNorm]
  exact ⟨sqrt_le_sqrt (by nlinarith), sqrt_le_sqrt (by nlinarith)⟩

/-- The distance from the axis is at most that from the origin. -/
theorem planarNorm_le_spaceNorm (p : ℝ × ℝ × ℝ) : planarNorm p ≤ spaceNorm p :=
  sqrt_le_sqrt (by nlinarith)

/-- The height is at most the distance from the origin. -/
theorem abs_height_le_spaceNorm (p : ℝ × ℝ × ℝ) : |p.2.2| ≤ spaceNorm p := by
  rw [← sqrt_sq_eq_abs, spaceNorm]
  exact sqrt_le_sqrt (by nlinarith)

/-- The moving part of the push of a slab. -/
def slabMoving : Set (ℝ × ℝ × ℝ) :=
  {p | planarNorm p ≤ 2 ∧ |p.2.2| ≤ 3 / 4}

/-- A closed cylinder round the axis is compact. -/
theorem isCompact_planarNorm_le (r h : ℝ) :
    IsCompact {p : ℝ × ℝ × ℝ | planarNorm p ≤ r ∧ |p.2.2| ≤ h} :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact
    (Icc (-r) r ×ˢ Icc (-r) r ×ˢ Icc (-h) h)).of_isClosed_subset
    ((isClosed_le continuous_planarNorm continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))
    fun p hp => ⟨abs_le.1 ((abs_le_planarNorm p).1.trans hp.1),
      abs_le.1 ((abs_le_planarNorm p).2.trans hp.1), abs_le.1 hp.2⟩

/-- The moving part of the push of a slab is compact. -/
theorem isCompact_slabMoving : IsCompact slabMoving :=
  isCompact_planarNorm_le 2 (3 / 4)

/-- The moving part of the push of a ball is compact. -/
theorem isCompact_spaceNorm_le_two : IsCompact {p | spaceNorm p ≤ 2} :=
  (isCompact_planarNorm_le 2 2).of_isClosed_subset
    (isClosed_le continuous_spaceNorm continuous_const) fun p hp =>
      ⟨(planarNorm_le_spaceNorm p).trans hp, (abs_height_le_spaceNorm p).trans hp⟩

/-- **The push of a slab** is a motion of the slab off its axis. -/
theorem isPush_slabPush :
    IsPush slabDom {p | planarNorm p = 0} slabMoving slabPush where
  isClosed := isClosed_eq continuous_planarNorm continuous_const
  isCompact := isCompact_slabMoving
  subset p hp := ⟨by linarith [hp.1], abs_lt.1 (by linarith [hp.2])⟩
  zero := slabPush_zero
  fixed t p hp := by
    have h : 2 < planarNorm p ∨ 3 / 4 < |p.2.2| := by
      simpa only [slabMoving, mem_ofPred_eq, not_and_or, not_le] using hp.2
    exact h.elim (fun h => slabPush_of_two_le t h.le) fun h => slabPush_of_height t h.le
  mapsTo t ht p hp := slabPush_mem ht hp.1 hp.2
  injOn t ht := (injOn_slabPush ht).mono fun p hp => hp.2
  contDiffOn := contDiffOn_slabPush.mono fun q hq => hq.2
  det_pos t ht p hp := det3_fderiv_slabPush_pos ht hp.2

/-- **The push of a ball** is a motion of space off the origin. -/
theorem isPush_ballPush :
    IsPush univ {p | spaceNorm p = 0} {p | spaceNorm p ≤ 2} ballPush where
  isClosed := isClosed_eq continuous_spaceNorm continuous_const
  isCompact := isCompact_spaceNorm_le_two
  subset := subset_univ _
  zero := ballPush_zero
  fixed t p hp := ballPush_of_two_le t (le_of_lt (not_le.1 hp.2))
  mapsTo t ht p hp := by
    refine ⟨mem_univ _, ?_⟩
    have h0 : spaceNorm p ≠ 0 := hp.2
    change spaceNorm (ballPush t p) ≠ 0
    rw [spaceNorm_ballPush ht h0]
    exact (add_pos_of_pos_of_nonneg ((spaceNorm_nonneg p).lt_of_ne' h0)
      (mul_nonneg ht.1 (pushWeight_nonneg _))).ne'
  injOn t ht := (injOn_ballPush ht).mono fun p hp => hp.2
  contDiffOn := contDiffOn_ballPush.mono fun q hq => hq.2
  det_pos t ht p hp := det3_fderiv_ballPush_pos ht hp.2

end LatticeConjectures.Skein
