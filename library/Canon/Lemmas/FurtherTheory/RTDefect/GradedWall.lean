/-
The wall of a group algebra inside a region.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedPair
import Canon.Lemmas.FurtherTheory.RTDefect.GradedTwist
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.WallDrawing

/-!
# A wall whose algebra has a twist

The group algebra of the lines graded by `ℤ/3` is the label of a wall from their category to itself,
and neither its twist nor the square of this twist is trivial.

* `FurtherTheory.RTDefect.gradedWall`: this wall.
* `FurtherTheory.RTDefect.wallTwist_gradedWall_ne`: the twist of its algebra.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj
open DefectTQFT.RTDefect DefectTQFT.RTDefect.GradedAlgebra

noncomputable section

universe v

namespace FurtherTheory.RTDefect

section General

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The twist of the algebra of the wall `w`. -/
abbrev wallTwist (w : WallLabel P) : ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X :=
  (regionProduct E (ownRegions w)).twist.hom.app _

/-- It commutes with the multiplication from the left only if it is the identity. -/
theorem wallTwist_eq_id (w : WallLabel P)
    (h : ((ownWall w).mon E).X ◁ wallTwist E w ≫ μ = μ ≫ wallTwist E w) : wallTwist E w = 𝟙 _ := by
  have h₁ : η ≫ wallTwist E w = η := by
    have h := (regionProduct E (ownRegions w)).twist.hom.naturality η[((ownWall w).mon E).X]
    rw [(regionProduct E (ownRegions w)).isTwist.app_unit] at h
    exact h.trans (Category.id_comp _)
  have h₂ := congrArg (((ownWall w).mon E).X ◁ η ≫ ·) h
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, h₁, MonObj.mul_one,
    MonObj.mul_one_assoc] at h₂
  exact ((cancel_epi (ρ_ _).hom).1 ((Category.comp_id _).trans h₂)).symm

end General

/-- The wall of the group algebra from the only region to itself. -/
abbrev gradedWall : WallLabel (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
    fun _ _ => gradedProduct :=
  ⟨PUnit.unit, PUnit.unit, surface⟩

/-- The sphere of a point in this wall. -/
abbrev gradedDrawing : EquatorialSphere (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) (fun _ _ => gradedProduct) gradedRegions :=
  wallDrawing gradedRegions gradedWall

/-- The square of the twist of the algebra of this wall is not the identity. -/
theorem wallTwist_comp_wallTwist_ne :
    wallTwist gradedRegions gradedWall ≫ wallTwist gradedRegions gradedWall ≠ 𝟙 _ := by
  let E {n : ℕ} (f : Fin n → PUnit.{2}) := gradedRegions f
  let S : Finset PUnit.{2} := ownRegions gradedWall
  have hr : PUnit.unit ∈ S := (ownWall gradedWall).2.1
  have hb := bijective_regionFunctor_map (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) (E := E)
    (Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun _ _ => rfl⟩) hr all all
  exact twist_comp_twist_ne _ (regionFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
      (θ := fun _ => gradedTwist) E S hr) _
    (wallFunctorIso (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
      (fun _ _ => gradedProduct) E S hr hr) (isMonoidal_wallFunctorIso _ _ _ _ _)
    (regionProduct (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
      (θ := fun _ => gradedTwist) E S).twist hb.1
    (twist_factorFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
      (θ := fun _ => gradedTwist) E S.toList.get _ _ all)

/-- Nor is the twist itself. -/
theorem wallTwist_gradedWall_ne : wallTwist gradedRegions gradedWall ≠ 𝟙 _ :=
  fun h => wallTwist_comp_wallTwist_ne ((congrArg (fun t => t ≫ t) h).trans (Category.id_comp _))

end FurtherTheory.RTDefect

end
