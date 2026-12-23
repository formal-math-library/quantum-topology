/-
The disks of a Kirby tangle in the cube are moved to different levels.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.Kirby.EmbeddedTangle.LevelPosition
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Kirby tangles in the cube in level position

An isotopy of the cube carries every Kirby tangle to a framed tangle with flat round disks in
different levels, near which it is vertical.

## Main definitions

* `Kirby.levelDisk H x r`: the flat disk of radius `r` about the point `(x, 0, H)`.
* `Kirby.IsInLevels T H x r`: the framed tangle `T` with such disks is in level position.

## Main results

* `Kirby.CubeTangle.exists_isInLevels`
-/

open Function Metric Set TangleB StatementNotions Manifold
open RibbonGraphB (discCoords)

noncomputable section

namespace Kirby

/-- The flat disk of radius `r` about the point `(x, 0, H)`. -/
def levelDisk (H x r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun u => discCoords (H, u)) '' closedBall (x : ℂ) r

theorem snd_snd_of_mem_levelDisk {H x r : ℝ} {q : ℝ × ℝ × ℝ} (hq : q ∈ levelDisk H x r) :
    q.2.2 = H := by
  obtain ⟨u, -, rfl⟩ := hq
  simp only [RibbonGraphB.discCoords_apply]

theorem closedBall_subset_boxSection {x r : ℝ} (hx : r < x) (hx' : x + r < 1) :
    closedBall (x : ℂ) r ⊆ boxSection 1 := fun u hu => by
  have h1 := (Complex.abs_re_le_norm (u - x)).trans (mem_closedBall_iff_norm.1 hu)
  have h2 := (Complex.abs_im_le_norm (u - x)).trans (mem_closedBall_iff_norm.1 hu)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    abs_le] at h1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Level position** of the framed tangle `T` in the cube and of the flat disks of radius `r i`
about the points `(x i, 0, H i)`.  These lie in different levels.  Near them, near the bottom and
near the top the tangle is vertical, with the framing of the plane of the diagram, and it meets no
rim of a disk. -/
structure IsInLevels {a c : ℕ} (T : FramedTangleB a c) {ι : Type*} (H x r : ι → ℝ) : Prop where
  width_eq : T.width = 1
  height_eq : T.height = 1
  injective : Injective H
  level_mem : ∀ i, H i ∈ Ioo 0 1
  radius_mem : ∀ i, r i ∈ Ioo 0 1 ∧ r i < x i ∧ x i + r i < 1
  isVerticalAt : ∀ z, z = 0 ∨ z = 1 ∨ z ∈ range H → T.toTangleB.IsVerticalAt z ∧ T.IsFlatAt z
  abs_sub_ne : ∀ i, ∀ p ∈ T.carrier, p.2.2 = H i → |p.1 - x i| ≠ r i

/-- **Level position.**  An isotopy of the cube carries every Kirby tangle to a framed tangle in
level position. -/
theorem CubeTangle.exists_isInLevels {X Y : Finset ℝ} (K : CubeTangle X Y) :
    ∃ (a c m : ℕ) (T : FramedTangleB a c) (H x r : Fin m → ℝ), IsInLevels T H x r ∧
      IsMoved K.toKirbyTangle.toFramedTangleB K.disks T
        (range fun i => levelDisk (H i) (x i) (r i)) := by
  obtain ⟨T, H, x, r, hm, hH, h, h'⟩ :=
    exists_isMoved_levelPosition K.toKirbyTangle.areSpanningDisks
  have hm' := hm
  obtain ⟨hw, hh, Θ, hΘ, -, -, hd⟩ := hm'
  -- the disks lie in the open box
  have hbox : ∀ i, ∀ u ∈ closedBall (x i : ℂ) (r i),
      discCoords (H i, u) ∈ openBox T.width T.height := fun i u hu => by
    obtain ⟨_, ⟨j, rfl⟩, e⟩ := hd.symm.subset (mem_range_self i)
    obtain ⟨_, ⟨w, hw', rfl⟩, e'⟩ := e.symm.subset (mem_image_of_mem _ hu)
    rw [← e', hw, hh]
    exact hΘ.mapsTo 1 (K.toKirbyTangle.areSpanningDisks.2.2.1 j w hw').2
  rw [K.width_eq] at hw
  rw [K.height_eq] at hh
  refine ⟨_, _, _, T, H, x, r, ⟨hw, hh, hH, fun i => K.height_eq ▸ (h i).2.1, fun i => ?_,
    fun z hz => ?_, fun i => (h i).2.2.2.2⟩, hm⟩
  · have hr := (h i).1
    have hu : ∀ v : ℂ, ‖v‖ ≤ r i → (x i : ℂ) + v ∈ boxSection 1 := fun v hv' =>
      hw ▸ (discCoords_mem_openBox.1 (hbox i _ (by simpa using hv'))).1
    have h4 : r i < 1 := by
      simpa using (hu (r i * Complex.I) (by simp [abs_of_pos hr])).2.2.2
    have h5 : 0 < x i - r i := by
      simpa [sub_eq_add_neg] using (hu (-r i : ℝ) (by simp [abs_of_pos hr])).1
    have h6 : x i + r i < 1 := by
      simpa using (hu (r i : ℝ) (by simp [abs_of_pos hr])).2.1
    exact ⟨⟨hr, h4⟩, sub_pos.1 h5, h6⟩
  · by_cases hz' : z ∈ range H
    · obtain ⟨i, rfl⟩ := hz'
      exact ⟨(h i).2.2.1, (h i).2.2.2.1⟩
    · have hz₁ : z = 0 ∨ z = K.toKirbyTangle.height := by
        rw [K.height_eq]
        tauto
      obtain ⟨h1, h2⟩ := h' z (by rcases hz₁ with rfl | rfl <;> simp)
      exact ⟨h1 (K.hasVerticalEnds.isVerticalAt hz₁), h2 (K.toKirbyTangle.isBlackboard.isFlatAt z)⟩

end Kirby

end
