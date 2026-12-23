/-
The pieces of which Kirby tangles in the cube are put together.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws

/-!
# Pieces of Kirby tangles

Kirby tangles in the cube stand side by side after their first coordinates are halved.  The simplest
ones have no dotted unknots, or consist of vertical strands and of one flat round disk.

## Main definitions

* `Kirby.CubeTangle.IsHalves`: Kirby tangles side by side.
* `Kirby.CubeTangle.IsPlain`: Kirby tangles without dotted unknots.
* `Kirby.CubeTangle.IsRow`: vertical strands with a disk.
-/

open CategoryTheory Set FurtherNotions.KirbyHandles

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X₁ Y₁ X₂ Y₂ : Finset ℝ}

theorem mem_Icc_of_mem_undotted {K : CubeTangle X Y} {p : ℝ × ℝ × ℝ} (hp : p ∈ K.undotted) :
    p.2.2 ∈ Icc (0 : ℝ) 1 :=
  K.height_eq ▸ K.toKirbyTangle.snd_snd_mem_Icc_of_mem_carrier hp

/-- The lower ends of a Kirby tangle in the cube. -/
theorem mem_source_iff (K : CubeTangle X Y) (x : ℝ) : x ∈ X ↔ (x, 0, 0) ∈ K.undotted := by
  have h := K.toKirbyTangle.mem_source_iff x
  rwa [K.source_eq] at h

/-- The upper ends of a Kirby tangle in the cube. -/
theorem mem_target_iff (K : CubeTangle X Y) (x : ℝ) : x ∈ Y ↔ (x, 0, 1) ∈ K.undotted := by
  have h := K.toKirbyTangle.mem_target_iff x
  rwa [K.target_eq, K.height_eq] at h

/-- The Kirby tangle `K''` consists of `K` in the left half of the cube and of `K'` in the right
half. -/
def IsHalves (K : CubeTangle X₁ Y₁) (K' : CubeTangle X₂ Y₂) (K'' : CubeTangle X Y) : Prop :=
  K''.undotted = (fun q => (q.1 / 2, q.2)) '' K.undotted ∪
      (fun q => ((q.1 + 1) / 2, q.2)) '' K'.undotted ∧
    K''.disks = ((fun q => (q.1 / 2, q.2)) '' ·) '' K.disks ∪
      ((fun q => ((q.1 + 1) / 2, q.2)) '' ·) '' K'.disks

/-- The points of Kirby tangles side by side. -/
theorem IsHalves.mem_undotted_iff {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂}
    {K : CubeTangle X Y} (h : K₁.IsHalves K₂ K) {x y z : ℝ} :
    (x, y, z) ∈ K.undotted ↔ (2 * x, y, z) ∈ K₁.undotted ∨ (2 * x - 1, y, z) ∈ K₂.undotted := by
  rw [h.1]
  refine or_congr ⟨?_, fun h => ⟨_, h, by simp⟩⟩ ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  · rintro ⟨q, hq, e⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    rwa [← h2, show 2 * x = q.1 by linarith]
  · rintro ⟨q, hq, e⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    rwa [← h2, show 2 * x - 1 = q.1 by linarith]

/-- The Kirby tangle `K` has no dotted unknots, and it is drawn by the undotted tangle `T`. -/
def IsPlain {A B : Undotted} (T : A ⟶ B) (K : CubeTangle X Y) : Prop :=
  K.disks = ∅ ∧ Undotted.Draws T K.toKirbyTangle.toFramedTangleB

/-- The flat round horizontal disk with centre `(x, 0, z)` and radius `r`. -/
def flatDisk (x r z : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 - x) ^ 2 + p.2.1 ^ 2 ≤ r ^ 2 ∧ p.2.2 = z}

/-- The Kirby tangle `K` consists of vertical strands and of one flat round disk with centre
`(x, 0, z)` and radius `r`. -/
def IsRow (K : CubeTangle X X) (x r z : ℝ) : Prop :=
  K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∧ K.disks = {flatDisk x r z}

end Kirby.CubeTangle

end
