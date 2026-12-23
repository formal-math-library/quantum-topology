import Canon.Lemmas.InfinityCat.HoTwoCells
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Components of 2-cells of quasicategories

A 2-cell of the homotopy 2-category of quasicategories has at each vertex a component, the class
of the component edge of any homotopy that represents it.  Components respect composition,
whiskering and the coherence isomorphisms, so a 2-cell equation can be read at a vertex as an
equation in the homotopy category.

## Main definitions

* `InfinityCat.TwoCells.app`: the component.
* `InfinityCat.TwoCells.homotopyAdjunction`: the adjunction of homotopy categories of an
  adjunction in the homotopy 2-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

attribute [local instance] homCategoryQCat

variable {C D E : SSet.QCat.{u}} {f g k : C ⟶ D}

/-- The component of a 2-cell at a vertex. -/
noncomputable def app (θ : f ⟶ g) (x : C.obj _⦋0⦌) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (f.hom.app _ x) ⟶
      Truncated.HomotopyCategory.mk (g.hom.app _ x) :=
  HoCat.component (exists_twoCell_eq θ).choose (exists_twoCell_eq θ).choose_spec.choose
    (exists_twoCell_eq θ).choose_spec.choose_spec.choose x

/-- The component of the 2-cell of a homotopy. -/
theorem app_twoCell (a : C.obj ⊗ Δ[1] ⟶ D.obj) (a₀ : ι₀ ≫ a = f.hom) (a₁ : ι₁ ≫ a = g.hom)
    (x : C.obj _⦋0⦌) : app (twoCell a a₀ a₁) x = HoCat.component a a₀ a₁ x :=
  component_eq_of_twoCell_eq
    (exists_twoCell_eq (twoCell a a₀ a₁)).choose_spec.choose_spec.choose_spec x

/-- Components of composites. -/
theorem app_comp (θ : f ⟶ g) (η : g ⟶ k) (x : C.obj _⦋0⦌) :
    app (θ ≫ η) x = app θ x ≫ app η x := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq θ
  obtain ⟨b, b₀, b₁, rfl⟩ := exists_twoCell_eq η
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (twoCell_comp_twoCell_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  rw [← hc, app_twoCell, app_twoCell, app_twoCell]
  exact (HoCat.component_trans (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) (c₀ := c₀) (c₁ := c₁)
    h₂ h₀ h₁ x).symm

/-- Components of an identity. -/
@[simp]
theorem app_id (f : C ⟶ D) (x : C.obj _⦋0⦌) : app (𝟙 f) x = 𝟙 _ := by
  rw [← twoCell_fst f (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _), app_twoCell, HoCat.component_fst]

/-- Components of an equality. -/
theorem app_eqToHom (h : f = g) (x : C.obj _⦋0⦌) :
    app (eqToHom h) x = eqToHom (by rw [h]) := by
  subst h
  simp

/-- Components of an invertible 2-cell are invertible. -/
theorem isIso_app (θ : f ⟶ g) [IsIso θ] (x : C.obj _⦋0⦌) : IsIso (app θ x) :=
  ⟨app (inv θ) x, by rw [← app_comp, IsIso.hom_inv_id, app_id],
    by rw [← app_comp, IsIso.inv_hom_id, app_id]⟩

/-- Whiskering on the left reads the component at the image of the vertex. -/
theorem app_whiskerLeft {h j : D ⟶ E} (φ : C ⟶ D) (θ : h ⟶ j) (x : C.obj _⦋0⦌) :
    app (Bicategory.whiskerLeft φ θ) x = app θ (φ.hom.app _ x) := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq θ
  rw [whiskerLeft_twoCell a a₀ a₁ φ (by rw [← Category.assoc, ι₀_comp, Category.assoc, a₀]; rfl)
    (by rw [← Category.assoc, ι₁_comp, Category.assoc, a₁]; rfl), app_twoCell a a₀ a₁]
  refine (app_twoCell _ _ _ x).trans ?_
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (HoCat.component_whiskerRight a φ.hom x))

/-- Whiskering on the right applies the functor to the component. -/
theorem app_whiskerRight (θ : f ⟶ g) (φ : D ⟶ E) (x : C.obj _⦋0⦌) :
    app (Bicategory.whiskerRight θ φ) x = (HoCat.functor φ).map (app θ x) := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq θ
  rw [twoCell_whiskerRight a a₀ a₁ φ (by rw [← Category.assoc, a₀]; rfl)
    (by rw [← Category.assoc, a₁]; rfl), app_twoCell a a₀ a₁]
  refine (app_twoCell _ _ _ x).trans ?_
  change _ = (HoCat.functor φ).map (Truncated.HomotopyCategory.homMk _)
  erw [Truncated.mapHomotopyCategory_homMk]
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (HoCat.component_comp_map a φ.hom x))

/-- Components of the associativity isomorphism. -/
@[simp]
theorem app_associator_inv {B : SSet.QCat.{u}} (φ : B ⟶ C) (ψ : C ⟶ D) (χ : D ⟶ E)
    (x : B.obj _⦋0⦌) : app (Bicategory.associator φ ψ χ).inv x = 𝟙 _ := by
  exact (congrArg (app · x) (congrArg Iso.inv
    (Bicategory.Strict.associator_eqToIso φ ψ χ))).trans (app_eqToHom (Category.assoc φ ψ χ).symm x)

/-- Components of the associativity isomorphism. -/
@[simp]
theorem app_associator_hom {B : SSet.QCat.{u}} (φ : B ⟶ C) (ψ : C ⟶ D) (χ : D ⟶ E)
    (x : B.obj _⦋0⦌) : app (Bicategory.associator φ ψ χ).hom x = 𝟙 _ := by
  exact (congrArg (app · x) (congrArg Iso.hom
    (Bicategory.Strict.associator_eqToIso φ ψ χ))).trans (app_eqToHom (Category.assoc φ ψ χ) x)

/-- Components of the unit isomorphisms. -/
@[simp]
theorem app_leftUnitor_hom (φ : C ⟶ D) (x : C.obj _⦋0⦌) :
    app (Bicategory.leftUnitor φ).hom x = 𝟙 _ := by
  exact (congrArg (app · x) (congrArg Iso.hom
    (Bicategory.Strict.leftUnitor_eqToIso φ))).trans (app_eqToHom (Category.id_comp φ) x)

/-- Components of the unit isomorphisms. -/
@[simp]
theorem app_rightUnitor_inv (φ : C ⟶ D) (x : C.obj _⦋0⦌) :
    app (Bicategory.rightUnitor φ).inv x = 𝟙 _ := by
  exact (congrArg (app · x) (congrArg Iso.inv
    (Bicategory.Strict.rightUnitor_eqToIso φ))).trans (app_eqToHom (Category.comp_id φ).symm x)

/-- Components of the unit isomorphisms. -/
@[simp]
theorem app_leftUnitor_inv (φ : C ⟶ D) (x : C.obj _⦋0⦌) :
    app (Bicategory.leftUnitor φ).inv x = 𝟙 _ := by
  exact (congrArg (app · x) (congrArg Iso.inv
    (Bicategory.Strict.leftUnitor_eqToIso φ))).trans (app_eqToHom (Category.id_comp φ).symm x)

/-- Components are natural in the vertex. -/
theorem app_natural (θ : f ⟶ g) {x y : C.obj _⦋0⦌}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
      Truncated.HomotopyCategory.mk y) :
    (HoCat.functor f).map m ≫ app θ y = app θ x ≫ (HoCat.functor g).map m := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq θ
  have : Quasicategory C.obj := C.property
  obtain ⟨e, rfl⟩ := exists_homMk_eq m
  rw [app_twoCell, app_twoCell]
  erw [Truncated.mapHomotopyCategory_homMk, Truncated.mapHomotopyCategory_homMk]
  exact HoCat.component_natural a a₀ a₁ e

/-- The functor of an identity on homotopy categories. -/
theorem functor_id_map {x y : C.obj _⦋0⦌}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
      Truncated.HomotopyCategory.mk y) :
    (HoCat.functor (𝟙 C)).map m = m := by
  have : Quasicategory C.obj := C.property
  obtain ⟨e, rfl⟩ := exists_homMk_eq m
  erw [Truncated.mapHomotopyCategory_homMk]
  rfl

/-- The adjunction of homotopy categories of an adjunction in the homotopy 2-category. -/
noncomputable def homotopyAdjunction {L : C ⟶ D} {R : D ⟶ C}
    (adj : Bicategory.Adjunction L R) : HoCat.functor L ⊣ HoCat.functor R :=
  InfinityCat.Adjunction.homotopyCategoryAdjunction
    { unit := (exists_twoCell_eq adj.unit).choose
      counit := (exists_twoCell_eq adj.counit).choose
      ι₀_unit := (exists_twoCell_eq adj.unit).choose_spec.choose
      ι₁_unit := (exists_twoCell_eq adj.unit).choose_spec.choose_spec.choose
      ι₀_counit := (exists_twoCell_eq adj.counit).choose_spec.choose
      ι₁_counit := (exists_twoCell_eq adj.counit).choose_spec.choose_spec.choose
      left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).1 (by
        rw [(exists_twoCell_eq adj.unit).choose_spec.choose_spec.choose_spec,
          (exists_twoCell_eq adj.counit).choose_spec.choose_spec.choose_spec]
        exact adj.left_triangle)
      right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).1 (by
        rw [(exists_twoCell_eq adj.unit).choose_spec.choose_spec.choose_spec,
          (exists_twoCell_eq adj.counit).choose_spec.choose_spec.choose_spec]
        exact adj.right_triangle) }

/-- The transpose of a morphism under the adjunction of homotopy categories. -/
theorem homotopyAdjunction_homEquiv {L : C ⟶ D} {R : D ⟶ C} (adj : Bicategory.Adjunction L R)
    (x : C.obj _⦋0⦌) (y : D.obj _⦋0⦌)
    (n : Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (L.hom.app _ x) ⟶
      Truncated.HomotopyCategory.mk y) :
    (homotopyAdjunction adj).homEquiv (Truncated.HomotopyCategory.mk x) _ n =
      app adj.unit x ≫ (HoCat.functor R).map n := by
  exact CategoryTheory.Adjunction.homEquiv_unit (homotopyAdjunction adj)
    (Truncated.HomotopyCategory.mk x) (Truncated.HomotopyCategory.mk y) n

end InfinityCat.TwoCells
