/-
Mirror images of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BentStrands
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves
import Canon.Lemmas.Kirby.EmbeddedTangle.PartRims
import Canon.Lemmas.StatementNotions.EvenEnds

/-!
# Mirror images of Kirby tangles in the cube

The reflection of the cube in its middle level carries every Kirby tangle to one from its upper to
its lower ends.  It carries isotopies to isotopies and pushes to pushes.

## Main definitions

* `Kirby.CubeTangle.IsReflected`: one Kirby tangle is the mirror image of another one.

## Main results

* `Kirby.CubeTangle.exists_isReflected`: every Kirby tangle has a mirror image.
* `Kirby.CubeTangle.IsStack.isReflected`: mirror images of vertical juxtapositions.
* `Kirby.CubeTangle.IsReflected.isIsotopic`, `Kirby.CubeTangle.IsReflected.isPush`: mirror images of
  isotopies and pushes.
-/

open Function Metric Set TangleB StatementNotions FurtherNotions.KirbyHandles
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y Z : Finset ℝ}

/-- The reflection of the cube in its middle level. -/
def reflect (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 1 - p.2.2)

theorem reflect_reflect (p : ℝ × ℝ × ℝ) : reflect (reflect p) = p := by
  simp [reflect]

theorem mem_image_reflect {S : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ} :
    p ∈ reflect '' S ↔ reflect p ∈ S :=
  mem_image_iff_of_inverse reflect_reflect reflect_reflect

theorem isPartMap_reflect : IsPartMap reflect :=
  ⟨fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, sub_pos.2 h.2.2.2.2.2, sub_lt_self _ h.2.2.2.2.1⟩,
    1, 0, -1, 1, one_ne_zero, by norm_num, fun p => by simp [reflect, sub_eq_neg_add]⟩

/-- The Kirby tangle `K'` is the mirror image of `K`. -/
def IsReflected (K : CubeTangle X Y) (K' : CubeTangle Y X) : Prop :=
  K'.undotted = reflect '' K.undotted ∧ K'.disks = (reflect '' ·) '' K.disks

/-- **Every Kirby tangle in the cube has a mirror image.** -/
theorem exists_isReflected (K : CubeTangle X Y) : ∃ K' : CubeTangle Y X, K.IsReflected K' := by
  set S := K.toKirbyTangle.toFramedTangleB
  have hΦ : flipPoint false true S.width S.height = reflect := by
    ext1 p
    rw [show S.height = 1 from K.height_eq]
    rfl
  have hu : ∀ p, p ∈ (S.flip false true).carrier ↔ reflect p ∈ K.undotted := fun p => by
    rw [mem_carrier_flip, hΦ]
    rfl
  have hΔ : AreSpanningDisks (S.flip false true).toTangleB fun i =>
      reflect ∘ K.toKirbyTangle.disk i := by
    refine K.toKirbyTangle.areSpanningDisks.map isPartMap_reflect.exists_inverse.1
      isPartMap_reflect.injective isPartMap_reflect.injective_fderiv ?_ (fun i => ?_) fun j => ?_
    · change MapsTo reflect (openBox S.width S.height) (openBox S.width S.height)
      rw [show S.width = 1 from K.width_eq, show S.height = 1 from K.height_eq]
      exact isPartMap_reflect.1
    · rw [← hΦ]
      rfl
    · rw [← hΦ]
      rfl
  refine ⟨⟨.ofDisks (S.flip false true) _ (K.toKirbyTangle.isBlackboard.flip _ _) hΔ, K.width_eq,
    K.height_eq, ?_, ?_, hasVerticalEnds_flip K.hasVerticalEnds _ _⟩, ?_, ?_⟩
  · ext x
    rw [KirbyTangle.mem_source_iff]
    refine (hu _).trans ?_
    rw [K.mem_target_iff, reflect, sub_zero]
  · ext x
    rw [KirbyTangle.mem_target_iff]
    refine (hu _).trans ?_
    rw [K.mem_source_iff, reflect]
    change (x, 0, 1 - K.toKirbyTangle.height) ∈ _ ↔ _
    rw [K.height_eq, sub_self]
  · ext p
    exact (hu p).trans mem_image_reflect.symm
  · rw [disks, disks, ← range_comp]
    exact congrArg range (funext fun i => image_comp reflect (K.toKirbyTangle.disk i) _)

namespace IsReflected

variable {K L : CubeTangle X Y} {K' L' : CubeTangle Y X}

theorem hasPart (h : K.IsReflected K') : HasPart reflect K K' ∅ ∅ :=
  ⟨by rw [union_empty, h.1], by rw [union_empty, h.2], disjoint_bot_left, by simp⟩

/-- Mirror images of isotopies are isotopies. -/
theorem isIsotopic (h : K.IsReflected K') (h' : L.IsReflected L') (e : K.IsIsotopic L) :
    K'.IsIsotopic L' :=
  e.part isPartMap_reflect h.hasPart h'.hasPart

/-- Mirror images of pushes are pushes. -/
theorem isPush (h : K.IsReflected K') (h' : L.IsReflected L') (e : K.IsPush L) : K'.IsPush L' :=
  e.part isPartMap_reflect h.hasPart h'.hasPart

end IsReflected

/-- The mirror image of a vertical juxtaposition. -/
theorem IsStack.isReflected {K₁ : CubeTangle X Z} {K₂ : CubeTangle Z Y} {K : CubeTangle X Y}
    {K₁' : CubeTangle Z X} {K₂' : CubeTangle Y Z} {K' : CubeTangle Y X} (h : K₁.IsStack K₂ K)
    (h₁ : K₁.IsReflected K₁') (h₂ : K₂.IsReflected K₂') (h' : K₂'.IsStack K₁' K') :
    K.IsReflected K' := by
  have e₁ : ∀ S : Set (ℝ × ℝ × ℝ), (fun q => (q.1, q.2.1, q.2.2 / 2)) '' (reflect '' S) =
      reflect '' ((fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' S) := fun S => by
    rw [image_image, image_image]
    refine image_congr fun q _ => Prod.ext rfl (Prod.ext rfl ?_)
    simp only [reflect]
    ring
  have e₂ : ∀ S : Set (ℝ × ℝ × ℝ), (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' (reflect '' S) =
      reflect '' ((fun q => (q.1, q.2.1, q.2.2 / 2)) '' S) := fun S => by
    rw [image_image, image_image]
    refine image_congr fun q _ => Prod.ext rfl (Prod.ext rfl ?_)
    simp only [reflect]
    ring
  constructor
  · rw [h'.1, h.1, h₁.1, h₂.1, e₁, e₂, image_union, union_comm]
  · rw [h'.2, h.2, h₁.2, h₂.2, image_union, union_comm]
    simp only [image_image _ _ (disks _), e₁, e₂]

/-- The mirror image of vertical strands with a flat round disk. -/
theorem IsRow.isReflected {R R' : CubeTangle X X} {x r z : ℝ} (h : R.IsRow x r z)
    (h' : R.IsReflected R') : R'.IsRow x r (1 - z) := by
  constructor
  · ext p
    rw [h'.1, mem_image_reflect, h.1]
    exact and_congr_right' (and_congr_right' Icc.mem_iff_one_sub_mem.symm)
  · rw [h'.2, h.2, image_singleton]
    refine congrArg _ (Set.ext fun p => mem_image_reflect.trans ?_)
    exact and_congr_right' ⟨fun h => by simp [← h, reflect], fun h => by simp [reflect, h]⟩

end Kirby.CubeTangle

end
