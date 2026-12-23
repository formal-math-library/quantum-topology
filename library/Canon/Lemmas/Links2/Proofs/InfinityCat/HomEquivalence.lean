/-
Fully faithful and essentially surjective functors of infinity-categories, of the proofs and of the
library.
-/
import Canon.Bridge.Proofs.InfinityCat.Equivalence.OfFullyFaithful
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.Links2.Proofs.Quasicategory.EquivalenceEdge
import Canon.Lemmas.Links2.Proofs.Quasicategory.OverVertex
import Canon.Published2.InfinityCat.EssentiallySurjective
import Canon.Published2.InfinityCat.RightMappingSpaceMap

/-!
# Functors of infinity-categories on mapping spaces

The proofs use the fibre over `x` of the slice over `y` as the space of maps from `x` to `y`. It is
isomorphic to the official right mapping space `Hom^R(x, y)`, and the isomorphisms commute with the
maps that a map of simplicial sets induces on slices and on their fibres. For functors of
infinity-categories the two conditions of the proofs, to be a weak equivalence on these spaces of
maps and to reach every vertex up to an equivalence, are the official notions of fully faithful and
essentially surjective functors.

## Main statements

* `Published2.Links.InfinityCat.mapTo_comp_overVertexIso`: maps of slices.
* `Published2.Links.InfinityCat.fibreMap_comp_rightMappingSpaceIso`: maps of right mapping spaces.
* `Published2.Links.InfinityCat.isHomEquivalence_iff`: fully faithful functors.
* `Published2.Links.InfinityCat.isEssentiallySurjective_iff`: essentially surjective functors.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

namespace Published2.Links.InfinityCat

variable {C D : SSet.{u}}

/-- The isomorphisms of the slices over vertices of the proofs with the official ones commute with
the maps of slices that a map of simplicial sets induces. -/
theorem mapTo_comp_overVertexIso (F : C ⟶ D) (y : C _⦋0⦌) :
    SSet.overVertex.mapTo F y ≫ (Quasicategory.overVertexIso (F.app _ y)).hom =
      (Quasicategory.overVertexIso y).hom ≫ Published2.InfinityCat.sliceOverVertexMap F y := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  rfl

/-- The fibre of the slice over `y` of the proofs over a vertex is a fibre of the official slice. -/
theorem isPullback_vertexFibre {x : (Δ[0] : SSet.{u}) ⟶ C} {a : C _⦋0⦌} (hx : x = SSet.const a)
    (y : C _⦋0⦌) :
    IsPullback ((SSet.vertexFibre (SSet.overVertex.forget y) x).ι ≫
      (Quasicategory.overVertexIso y).hom) (SSet.toPt_o _) (Export.sliceOverVertexForget y)
      (SSet.const a) :=
  IsPullback.of_iso (SSet.isPullback_vertexFibre (SSet.overVertex.forget y) x)
    (Iso.refl _) (Quasicategory.overVertexIso y) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [Quasicategory.overVertexIso_hom_forget]) (by simp [hx])

/-- The fibre over `a` of the slice over `y` of the proofs is isomorphic to the right mapping space
`Hom^R(a, y)`. -/
noncomputable def rightMappingSpaceIso {x : (Δ[0] : SSet.{u}) ⟶ C} {a : C _⦋0⦌}
    (hx : x = SSet.const a) (y : C _⦋0⦌) :
    (SSet.vertexFibre (SSet.overVertex.forget y) x : SSet.{u}) ≅
      InfinityFoundations.rightMappingSpace a y :=
  (isPullback_vertexFibre hx y).isoPullback

/-- The right mapping space `Hom^R(a, y)` as a part of the slice over `y`. -/
noncomputable def toSlice (a y : C _⦋0⦌) :
    InfinityFoundations.rightMappingSpace a y ⟶ SSet.sliceOverVertex y :=
  pullback.fst _ _

/-- A map to a right mapping space is determined by the map to the slice. -/
theorem hom_ext_toSlice {Z : SSet.{u}} {a y : C _⦋0⦌}
    {f g : Z ⟶ InfinityFoundations.rightMappingSpace a y} (h : f ≫ toSlice a y = g ≫ toSlice a y) :
    f = g :=
  pullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The isomorphisms respect the maps to the slices over `y`. -/
theorem rightMappingSpaceIso_hom_toSlice {x : (Δ[0] : SSet.{u}) ⟶ C} {a : C _⦋0⦌}
    (hx : x = SSet.const a) (y : C _⦋0⦌) :
    (rightMappingSpaceIso hx y).hom ≫ toSlice a y =
      (SSet.vertexFibre (SSet.overVertex.forget y) x).ι ≫ (Quasicategory.overVertexIso y).hom :=
  (isPullback_vertexFibre hx y).isoPullback_hom_fst

/-- The isomorphisms of the fibres with the right mapping spaces commute with the maps that a map of
simplicial sets induces. -/
theorem fibreMap_comp_rightMappingSpaceIso (F : C ⟶ D) {x : (Δ[0] : SSet.{u}) ⟶ C} {a : C _⦋0⦌}
    (hx : x = SSet.const a) (hFx : x ≫ F = SSet.const (F.app _ a)) (y : C _⦋0⦌) :
    SSet.fibreMap F x y ≫ (rightMappingSpaceIso hFx (F.app _ y)).hom =
      (rightMappingSpaceIso hx y).hom ≫ Published2.InfinityCat.rightMappingSpaceMap F a y := by
  have h : Published2.InfinityCat.rightMappingSpaceMap F a y ≫ toSlice _ _ =
      toSlice a y ≫ Published2.InfinityCat.sliceOverVertexMap F y := pullback.lift_fst _ _ _
  have hf : SSet.fibreMap F x y ≫
      (SSet.vertexFibre (SSet.overVertex.forget (F.app _ y)) (x ≫ F)).ι =
        (SSet.vertexFibre (SSet.overVertex.forget y) x).ι ≫ SSet.overVertex.mapTo F y := rfl
  refine hom_ext_toSlice ?_
  rw [Category.assoc, rightMappingSpaceIso_hom_toSlice, ← Category.assoc, hf, Category.assoc,
    mapTo_comp_overVertexIso, Category.assoc, h, ← Category.assoc, ← Category.assoc,
    rightMappingSpaceIso_hom_toSlice]

/-- **Fully faithful functors.** A functor of infinity-categories is a weak equivalence on the
fibres of slices, as in the proofs, exactly when it is fully faithful in the official sense. -/
theorem isHomEquivalence_iff [SSet.Quasicategory C] [SSet.Quasicategory D] (F : C ⟶ D) :
    SSet.IsHomEquivalence F ↔ _root_.InfinityCat.IsFullyFaithful F :=
  _root_.InfinityCat.isFullyFaithful_iff_isHomEquivalence.symm

/-- **Essentially surjective functors.** For a map to an infinity-category the condition of the
proofs, that every vertex has an equivalence to a value, is the official one on homotopy
categories. -/
theorem isEssentiallySurjective_iff [SSet.Quasicategory D] (F : C ⟶ D) :
    SSet.IsEssentiallySurjective F ↔ Published2.InfinityCat.IsEssentiallySurjective F := by
  constructor
  · refine fun h => ⟨fun d => ?_⟩
    obtain ⟨d, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective d
    obtain ⟨b, e, he⟩ := h d
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) :=
      (Quasicategory.isEquivalenceEdge_iff e).1 he
    exact ⟨SSet.Truncated.HomotopyCategory.mk b,
      ⟨(asIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)).symm⟩⟩
  · intro h d
    obtain ⟨c, ⟨i⟩⟩ := h.mem_essImage (SSet.Truncated.HomotopyCategory.mk d)
    obtain ⟨c, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective c
    obtain ⟨e, he⟩ := _root_.InfinityCat.TwoCells.exists_homMk_eq i.inv
    have : IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) := he ▸ i.isIso_inv
    exact ⟨c, e, (Quasicategory.isEquivalenceEdge_iff e).2 this⟩

end Published2.Links.InfinityCat
