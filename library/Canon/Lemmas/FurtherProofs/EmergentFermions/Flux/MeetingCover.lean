/-
Objects that every simple object meets cover all objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover

/-!
# Covers by objects that meet the simple objects

Let every object of a finite semisimple 2-category be covered by a family of simple objects, and let
each member of the family have a nonzero 1-morphism to one of the objects `S j`. Then the identity
of the member is a retract of a 1-endomorphism that factors through `S j`, so the `S j` cover every
object.

* `FurtherProofs.EmergentFermions.exists_retract_id_comp`: a nonzero 1-morphism to a simple object
  has the identity of this object as a retract after composing with another one.
* `FurtherProofs.EmergentFermions.exists_cover_of_meets`: the objects cover.
-/

universe w w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion Limits

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {k : Type w} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  (hD : IsFiniteSemisimpleTwoCategory D k)
include hD

/-- The identity of a simple object is a retract of a composite with a nonzero 1-morphism to it. -/
theorem exists_retract_id_comp {z w : D} [Simple (𝟙 w)] {v : z ⟶ w} (hv : ¬ IsZero v) :
    ∃ v' : w ⟶ z, Nonempty (Retract (𝟙 w) (v' ≫ v)) := by
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hD.hasAdjoints v
  have := (hD.isFiniteSemisimple w w).1
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj hv)
  exact ⟨r, ⟨⟨s, adj.counit, hs⟩⟩⟩

/-- If simple objects cover every object and have nonzero 1-morphisms to the objects `S j`, then the
`S j` cover every object. -/
theorem exists_cover_of_meets {ι κ : Type*} {R : ι → D} {S : κ → D}
    (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z)) (hs : ∀ i, Simple (𝟙 (R i)))
    (h : ∀ i, ∃ (j : κ) (x : R i ⟶ S j), ¬ IsZero x) (z : D) :
    ∃ c : ObjectCover S z, ∑ i, c.part i = 𝟙 (𝟙 z) := by
  have h1 (i : ι) : ∃ (j : κ) (x : R i ⟶ S j) (y : S j ⟶ R i),
      Nonempty (Retract (𝟙 (R i)) (x ≫ y)) := by
    obtain ⟨j, x, hx⟩ := h i
    obtain ⟨⟨y, ⟨adj⟩⟩, -⟩ := hD.hasAdjoints x
    have := hs i
    have := (hD.isFiniteSemisimple (R i) (R i)).1
    obtain ⟨r, hr⟩ := exists_retraction_of_simple (unit_ne_zero (k := k) adj hx)
    exact ⟨j, x, y, ⟨⟨adj.unit, r, hr⟩⟩⟩
  choose j x y r using h1
  obtain ⟨c, hc⟩ := hR z
  let t (i : c.index) : Retract (c.back i ≫ c.point i)
      ((c.back i ≫ x (c.obj i)) ≫ y (c.obj i) ≫ c.point i) :=
    (((Retract.ofIso (whiskerLeftIso (c.back i) (λ_ (c.point i)).symm)).trans
      (((r (c.obj i)).some.map (postcomp _ (c.point i))).map (precomp z (c.back i)))).trans
        (Retract.ofIso (whiskerLeftIso (c.back i) (α_ _ _ _) ≪≫ (α_ _ _ _).symm)))
  refine ⟨⟨c.index, fun i => j (c.obj i), fun i => y (c.obj i) ≫ c.point i,
    fun i => c.back i ≫ x (c.obj i), fun i => c.sec i ≫ (t i).i, fun i => (t i).r ≫ c.ret i⟩,
      Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hc⟩
  show (c.sec i ≫ (t i).i) ≫ (t i).r ≫ c.ret i = c.sec i ≫ c.ret i
  rw [Category.assoc, (t i).retract_assoc]

end FurtherProofs.EmergentFermions
