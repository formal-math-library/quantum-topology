import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.FusionFieldTheory.Dualizable.Zigzag

/-!
# Adjunctions and adjoint equivalences recognised on homotopy categories

A unit and a counit of functors of quasicategories form an adjunction, after a correction of the
counit, as soon as the two composites in the triangle equalities are invertible at every vertex
in the homotopy categories.  Such composites are invertible 2-cells by the pointwise criterion,
and invertible zigzags give an adjunction in any bicategory.  An adjoint pair is an adjoint
equivalence exactly when the left adjoint induces an equivalence of homotopy categories.

## Main results

* `InfinityCat.Adjunction.exists_of_isIso_components`: the adjunction from invertible composites.
* `InfinityCat.Adjunction.isInvertibleTransformation_unit_iff_fullyFaithful`: the unit is
  invertible exactly when the left adjoint is fully faithful on homotopy categories.
* `InfinityCat.Adjunction.isEquivalence_of_isEquivalence_functor`: a left adjoint inducing an
  equivalence of homotopy categories is an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatRecognition (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D : SSet.QCat.{u}}

/-- The composite of the 2-cells of two homotopies is invertible when the composites of their
component classes are. -/
theorem isIso_twoCell_comp_twoCell {f g k : C ⟶ D} (a b : C.obj ⊗ Δ[1] ⟶ D.obj)
    (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom) (b₀ : ι₀ ≫ b = g.hom) (b₁ : ι₁ ≫ b = k.hom)
    (h : ∀ x, IsIso (HoCat.component a a₀ a₁ x ≫ HoCat.component b b₀ b₁ x)) :
    IsIso (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁) := by
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (twoCell_comp_twoCell_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  rw [← hc]
  refine isIso_twoCell c c₀ c₁ ((isInvertibleTransformation_iff_isIso c c₀ c₁).2 fun x => ?_)
  have key := HoCat.component_trans (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) (c₀ := c₀)
    (c₁ := c₁) h₂ h₀ h₁ x
  have := h x
  rw [key] at this
  exact this

/-- Two composable 2-cells of homotopies joined by an equality compose to an invertible 2-cell
exactly when the homotopies, read between the equal functors, do. -/
theorem isIso_twoCell_eqToHom_twoCell_iff {f x y g k : C ⟶ D} {a b : C.obj ⊗ Δ[1] ⟶ D.obj}
    (ef : f = k) (ex : x = y) (eg : g = k) (p₀ : ι₀ ≫ a = f.hom) (p₁ : ι₁ ≫ a = x.hom)
    (q₀ : ι₀ ≫ b = y.hom) (q₁ : ι₁ ≫ b = g.hom) {z : C ⟶ D} (a₀ : ι₀ ≫ a = k.hom)
    (a₁ : ι₁ ≫ a = z.hom) (b₀ : ι₀ ≫ b = z.hom) (b₁ : ι₁ ≫ b = k.hom) :
    IsIso (twoCell a p₀ p₁ ≫ eqToHom ex ≫ twoCell b q₀ q₁) ↔
      IsIso (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁) := by
  subst ef ex eg
  obtain rfl : z = x := ObjectProperty.hom_ext _ (a₁.symm.trans p₁)
  rw [eqToHom_refl, Category.id_comp]

variable {F : C ⟶ D} {G : D ⟶ C} (u : C.obj ⊗ Δ[1] ⟶ C.obj) (c : D.obj ⊗ Δ[1] ⟶ D.obj)
  (u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom) (u₁ : ι₁ ≫ u = (F ≫ G).hom)
  (c₀ : ι₀ ≫ c = (G ≫ F).hom) (c₁ : ι₁ ≫ c = (𝟙 D : D ⟶ D).hom)

/-- The zigzag of the left functor is invertible when its component classes are. -/
theorem isIso_leftZigzag (h : ∀ x, IsIso ((HoCat.functor F).map (HoCat.component u u₀ u₁ x) ≫
      HoCat.component c c₀ c₁ (F.hom.app _ x))) :
    IsIso (Bicategory.leftZigzag (twoCell u u₀ u₁) (twoCell c c₀ c₁)) := by
  have a₀ : ι₀ ≫ u ≫ F.hom = F.hom := by rw [← Category.assoc, u₀]; exact Category.id_comp _
  have a₁ : ι₁ ≫ u ≫ F.hom = ((F ≫ G) ≫ F : C ⟶ D).hom := by rw [← Category.assoc, u₁]; rfl
  have b₀ : ι₀ ≫ (F.hom ▷ Δ[1]) ≫ c = ((F ≫ G) ≫ F : C ⟶ D).hom := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, c₀]; rfl
  have b₁ : ι₁ ≫ (F.hom ▷ Δ[1]) ≫ c = F.hom := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, c₁]; exact Category.comp_id _
  have key := isIso_twoCell_comp_twoCell (f := F) (g := (F ≫ G) ≫ F) (k := F) _ _ a₀ a₁ b₀ b₁
    fun x => by
      refine (Iff.of_eq (congrArg (fun m => IsIso m) ?_)).mpr (h x)
      refine congrArg₂ (· ≫ ·) ?_ ?_
      · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
          (Truncated.Edge.ext (HoCat.component_comp_map u F.hom x))
      · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
          (Truncated.Edge.ext (HoCat.component_whiskerRight c F.hom x))
  dsimp only [Bicategory.leftZigzag, bicategoricalComp]
  rw [twoCell_whiskerRight u u₀ u₁ F (by rw [← Category.assoc, u₀]; rfl) a₁,
    whiskerLeft_twoCell c c₀ c₁ F (by rw [← Category.assoc, ι₀_comp, Category.assoc, c₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, c₁]; rfl)]
  refine (Iff.of_eq (congrArg IsIso (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)))).mpr
    ((isIso_twoCell_eqToHom_twoCell_iff (Category.id_comp F) (Category.assoc F G F)
      (Category.comp_id F) _ _ _ _ a₀ a₁ b₀ b₁).2 key)
  exact (congrArg₂ (· ≫ ·) (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso F G F))
    (Bicategory.id_whiskerRight F (G ≫ F))).trans (Category.comp_id _)

/-- The zigzag of the right functor is invertible when its component classes are. -/
theorem isIso_rightZigzag (h : ∀ y, IsIso (HoCat.component u u₀ u₁ (G.hom.app _ y) ≫
      (HoCat.functor G).map (HoCat.component c c₀ c₁ y))) :
    IsIso (Bicategory.rightZigzag (twoCell u u₀ u₁) (twoCell c c₀ c₁)) := by
  have a₀ : ι₀ ≫ (G.hom ▷ Δ[1]) ≫ u = G.hom := by
    rw [← Category.assoc, ι₀_comp, Category.assoc, u₀]; exact Category.comp_id _
  have a₁ : ι₁ ≫ (G.hom ▷ Δ[1]) ≫ u = ((G ≫ F) ≫ G : D ⟶ C).hom := by
    rw [← Category.assoc, ι₁_comp, Category.assoc, u₁]; rfl
  have b₀ : ι₀ ≫ c ≫ G.hom = ((G ≫ F) ≫ G : D ⟶ C).hom := by rw [← Category.assoc, c₀]; rfl
  have b₁ : ι₁ ≫ c ≫ G.hom = G.hom := by rw [← Category.assoc, c₁]; exact Category.id_comp _
  have key := isIso_twoCell_comp_twoCell (f := G) (g := (G ≫ F) ≫ G) (k := G) _ _ a₀ a₁ b₀ b₁
    fun y => by
      refine (Iff.of_eq (congrArg (fun m => IsIso m) ?_)).mpr (h y)
      refine congrArg₂ (· ≫ ·) ?_ ?_
      · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
          (Truncated.Edge.ext (HoCat.component_whiskerRight u G.hom y))
      · exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
          (Truncated.Edge.ext (HoCat.component_comp_map c G.hom y))
  dsimp only [Bicategory.rightZigzag, bicategoricalComp]
  rw [whiskerLeft_twoCell u u₀ u₁ G (by rw [← Category.assoc, ι₀_comp, Category.assoc, u₀]; rfl)
      (by rw [← Category.assoc, ι₁_comp, Category.assoc, u₁]; rfl),
    twoCell_whiskerRight c c₀ c₁ G b₀ (by rw [← Category.assoc, c₁]; rfl)]
  refine (Iff.of_eq (congrArg IsIso (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)))).mpr
    ((isIso_twoCell_eqToHom_twoCell_iff (Category.comp_id G) (Category.assoc G F G).symm
      (Category.id_comp G) _ _ _ _ a₀ a₁ b₀ b₁).2 key)
  exact (congrArg₂ (· ≫ ·) (Bicategory.id_whiskerRight G (F ≫ G))
    (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso G F G))).trans (Category.id_comp _)

end TwoCells

namespace Adjunction

open HoCat

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

open TwoCells in
/-- **Adjunctions recognised on homotopy categories.**  A unit and a counit whose two composites
are invertible at every vertex in the homotopy categories give an adjunction with the same unit.
-/
theorem exists_of_isIso_components (u : C.obj ⊗ Δ[1] ⟶ C.obj) (c : D.obj ⊗ Δ[1] ⟶ D.obj)
    (u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom) (u₁ : ι₁ ≫ u = (F ≫ G).hom)
    (c₀ : ι₀ ≫ c = (G ≫ F).hom) (c₁ : ι₁ ≫ c = (𝟙 D : D ⟶ D).hom)
    (hl : ∀ x, IsIso ((functor F).map (component u u₀ u₁ x) ≫
      component c c₀ c₁ (F.hom.app _ x)))
    (hr : ∀ y, IsIso (component u u₀ u₁ (G.hom.app _ y) ≫
      (functor G).map (component c c₀ c₁ y))) :
    ∃ adj : Adjunction F G, adj.unit = u := by
  have := isIso_leftZigzag u c u₀ u₁ c₀ c₁ hl
  have := isIso_rightZigzag u c u₀ u₁ c₀ c₁ hr
  obtain ⟨a, ha⟩ := FusionFieldTheory.Dualizable.nonempty_adjunction_of_isIso_zigzag
    (twoCell u u₀ u₁) (twoCell c c₀ c₁)
  obtain ⟨e, e₀, e₁, he⟩ := exists_twoCell_eq a.counit
  exact ⟨{
    unit := u
    counit := e
    ι₀_unit := u₀
    ι₁_unit := u₁
    ι₀_counit := e₀
    ι₁_counit := e₁
    left_triangle := (leftZigzag_twoCell_iff u e u₀ u₁ e₀ e₁).1
      (by rw [he, ← ha]; exact a.left_triangle)
    right_triangle := (rightZigzag_twoCell_iff u e u₀ u₁ e₀ e₁).1
      (by rw [he, ← ha]; exact a.right_triangle) }, rfl⟩

/-- The unit of an adjunction of quasicategories is invertible exactly when the induced unit of
homotopy categories is. -/
theorem isInvertibleTransformation_unit_iff (adj : InfinityCat.Adjunction F G) :
    IsInvertibleTransformation adj.unit ↔ IsIso adj.homotopyCategoryAdjunction.unit := by
  rw [TwoCells.isInvertibleTransformation_iff_isIso (f := 𝟙 C) (g := F ≫ G) adj.unit
    adj.ι₀_unit adj.ι₁_unit, NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h X => ?_, fun h k => h (Truncated.HomotopyCategory.mk k)⟩
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact h k

/-- The unit of an adjunction of quasicategories is invertible exactly when the functor that
the left adjoint induces on homotopy categories is fully faithful. -/
theorem isInvertibleTransformation_unit_iff_fullyFaithful (adj : InfinityCat.Adjunction F G) :
    IsInvertibleTransformation adj.unit ↔ Nonempty (functor F).FullyFaithful := by
  rw [adj.isInvertibleTransformation_unit_iff]
  refine ⟨fun _ => ⟨adj.homotopyCategoryAdjunction.fullyFaithfulLOfIsIsoUnit⟩, fun ⟨h⟩ => ?_⟩
  have := h.full
  have := h.faithful
  infer_instance

/-- An adjunction whose left adjoint induces an equivalence of homotopy categories is an adjoint
equivalence. -/
theorem isAdjointEquivalence_of_isEquivalence_functor (adj : InfinityCat.Adjunction F G)
    [(functor F).IsEquivalence] : adj.IsAdjointEquivalence := by
  have := adj.homotopyCategoryAdjunction.isEquivalence_right_of_isEquivalence_left
  exact ⟨adj.isInvertibleTransformation_unit_iff_fullyFaithful.2
      ⟨Functor.FullyFaithful.ofFullyFaithful _⟩,
    adj.isInvertibleTransformation_counit_iff_fullyFaithful.2
      ⟨Functor.FullyFaithful.ofFullyFaithful _⟩⟩

/-- **Equivalences recognised on homotopy categories.**  A functor of quasicategories with a right
adjoint is an equivalence when it induces an equivalence of homotopy categories. -/
theorem isEquivalence_of_isEquivalence_functor (adj : InfinityCat.Adjunction F G)
    [(functor F).IsEquivalence] : IsEquivalence F.hom :=
  have h := adj.isAdjointEquivalence_of_isEquivalence_functor
  ⟨C.property, D.property, G.hom, ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, h.1⟩,
    ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, h.2⟩⟩

end Adjunction

end InfinityCat
