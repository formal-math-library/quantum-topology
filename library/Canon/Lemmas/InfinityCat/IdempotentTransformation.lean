import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Localization functors from idempotent transformations

An endofunctor `L` of a quasicategory `C` with a transformation `η` from the identity is a
localization functor when `η` is invertible on the values of `L` and `L` inverts the components
of `η`. Thus `L`, corestricted to a set `P` of objects that contains its values and on which `η`
is invertible, is left adjoint to the inclusion of the full subcategory on `P`, with unit `η`
and invertible counit.

The argument is in the homotopy 2-category. The counit is the inverse of `η` on `P`, so one
triangle identity holds by construction; the other zigzag is then idempotent and invertible.

## Main results

* `CategoryTheory.Bicategory.left_triangle_of_right_triangle_of_isIso`.
* `InfinityCat.exists_adjunction_fullSubcomplex_of_idempotent`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.4.
-/

universe u

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- If the right zigzag of a unit and a counit is trivial, the left zigzag is idempotent. -/
theorem leftZigzag_idempotent_of_right_triangle (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : rightZigzag η ε = (ρ_ _).hom ≫ (λ_ _).inv) :
    leftZigzag η ε ⊗≫ leftZigzag η ε = leftZigzag η ε := by
  dsimp only [leftZigzag]
  calc
    _ = η ▷ f ⊗≫ (𝟙 a ◁ f ◁ ε ≫ η ▷ (f ≫ 𝟙 b)) ⊗≫ f ◁ ε := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ η ≫ η ▷ (f ≫ g)) ▷ f ⊗≫ f ◁ ((g ≫ f) ◁ ε ≫ ε ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = η ▷ f ⊗≫ f ◁ rightZigzag η ε ▷ f ⊗≫ f ◁ ε := by
      rw [whisker_exchange, whisker_exchange, rightZigzag]; bicategory
    _ = η ▷ f ⊗≫ f ◁ ε := by
      rw [h]; bicategory

/-- The left zigzag of a unit whose right whiskering is invertible and of an invertible counit is
invertible. -/
theorem isIso_leftZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) [IsIso (η ▷ f)] [IsIso ε] :
    IsIso (leftZigzag η ε) := by
  dsimp only [leftZigzag, bicategoricalComp]
  infer_instance

/-- If the right zigzag is trivial and the left zigzag is invertible, the left zigzag is
trivial. -/
theorem left_triangle_of_right_triangle_of_isIso (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : rightZigzag η ε = (ρ_ _).hom ≫ (λ_ _).inv) [IsIso (leftZigzag η ε)] :
    leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [← cancel_epi (leftZigzag η ε ≫ (ρ_ f).hom ≫ (λ_ f).inv)]
  calc
    _ = leftZigzag η ε ⊗≫ leftZigzag η ε := by bicategory
    _ = leftZigzag η ε := leftZigzag_idempotent_of_right_triangle η ε h
    _ = _ := by simp

end CategoryTheory.Bicategory

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- A transformation between maps into a full simplicial subset is invertible if it is invertible
in the whole simplicial set. -/
theorem isInvertibleTransformation_of_comp_ι {K X : SSet.{u}} {P : Set (X _⦋0⦌)}
    (h : K ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u}))
    (hh : IsInvertibleTransformation (h ≫ (fullSubcomplex X P).ι)) :
    IsInvertibleTransformation h :=
  fun k => isInvertibleEdge_fullSubcomplex _ (hh k)

/-- An invertible homotopy has an invertible homotopy as a right inverse 2-cell. -/
theorem exists_comp_twoCell_eq_id {C D : SSet.QCat.{u}} {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (hh : IsInvertibleTransformation h) :
    ∃ h' h'₀ h'₁, twoCell h h₀ h₁ ≫ twoCell (f := g) (g := f) h' h'₀ h'₁ = 𝟙 f ∧
      IsInvertibleTransformation h' := by
  have := isIso_twoCell h h₀ h₁ hh
  obtain ⟨h', h'₀, h'₁, e, hh'⟩ := exists_twoCell_comp_eq_id h h₀ h₁ hh
  refine ⟨h', h'₀, h'₁, ?_, hh'⟩
  rw [← cancel_mono (twoCell h h₀ h₁), Category.assoc, e, Category.comp_id, Category.id_comp]

variable {C : SSet.QCat.{u}} {P : Set (C.obj _⦋0⦌)}
  [Quasicategory (fullSubcomplex C.obj P : SSet.{u})]

/-- The restriction of a transformation `η` from the identity to the full subcategory on a set `P`
of objects at which it is invertible has an inverse there, provided that `η` ends at a map into
that subcategory. With this inverse as counit the triangle identity of the inclusion holds. -/
theorem exists_counit_fullSubcomplex (η : C.obj ⊗ Δ[1] ⟶ C.obj) (η₀ : ι₀ ≫ η = 𝟙 C.obj)
    (F : C ⟶ ⟨fullSubcomplex C.obj P, inferInstance⟩)
    (η₁ : ι₁ ≫ η = F.hom ≫ (fullSubcomplex C.obj P).ι)
    (hP : ∀ x ∈ P, IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η)))) :
    ∃ c : (fullSubcomplex C.obj P : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcomplex C.obj P : SSet.{u}),
      ι₀ ≫ c = (fullSubcomplex C.obj P).ι ≫ F.hom ∧ ι₁ ≫ c = 𝟙 _ ∧
      IsInvertibleTransformation c ∧
      ∃ τ : (fullSubcomplex C.obj P : SSet.{u}) ⊗ Δ[2] ⟶ C.obj,
        (_ ◁ stdSimplex.δ 2) ≫ τ = ((fullSubcomplex C.obj P).ι ▷ Δ[1]) ≫ η ∧
          (_ ◁ stdSimplex.δ 0) ≫ τ = c ≫ (fullSubcomplex C.obj P).ι ∧
          (_ ◁ stdSimplex.δ 1) ≫ τ = fst _ Δ[1] ≫ (fullSubcomplex C.obj P).ι := by
  have := C.property
  let D : SSet.QCat.{u} := ⟨fullSubcomplex C.obj P, inferInstance⟩
  let i : (fullSubcomplex C.obj P : SSet.{u}) ⟶ C.obj := (fullSubcomplex C.obj P).ι
  let G : D ⟶ C := ObjectProperty.homMk i
  have hr : Subcomplex.range ((i ▷ Δ[1]) ≫ η) ≤ fullSubcomplex C.obj P := by
    refine range_le_fullSubcomplex _ ?_
    rintro ⟨y, t⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match j with
    | 0 =>
      have e := congrArg (fun φ : C.obj ⟶ C.obj => φ.app (op ⦋0⦌) y.1) η₀
      exact Eq.mpr (congrArg (· ∈ P) e) ((vertex_mem_fullSubcomplex_iff _).1 y.2)
    | 1 =>
      have e := congrArg (fun φ : C.obj ⟶ C.obj => φ.app (op ⦋0⦌) y.1) η₁
      exact Eq.mpr (congrArg (· ∈ P) e) ((vertex_mem_fullSubcomplex_iff _).1 (F.hom.app _ y.1).2)
  let t := Subcomplex.lift ((i ▷ Δ[1]) ≫ η) hr
  have ht : t ≫ i = (i ▷ Δ[1]) ≫ η := Subcomplex.lift_ι _ _
  have t₀ : ι₀ ≫ t = (𝟙 D : D ⟶ D).hom := by
    rw [← cancel_mono i, Category.assoc, ht, ι₀_comp_assoc, η₀]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have t₁ : ι₁ ≫ t = (G ≫ F).hom := by
    rw [← cancel_mono i, Category.assoc, ht, ι₁_comp_assoc, η₁]
    exact (Category.assoc _ _ _).symm
  have htinv : IsInvertibleTransformation t := by
    refine isInvertibleTransformation_of_comp_ι t fun y => ?_
    refine isInvertibleEdge_of_edge_eq ?_ (hP y.1 ((vertex_mem_fullSubcomplex_iff _).1 y.2))
    change SSet.yonedaEquiv (lift (const y.1) (𝟙 Δ[1]) ≫ η) =
      SSet.yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ t ≫ i)
    rw [ht, lift_whiskerRight_assoc]
    rfl
  obtain ⟨c, c₀, c₁, hc, hcinv⟩ := exists_comp_twoCell_eq_id (C := D) (D := D) t t₀ t₁ htinv
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ :=
    (twoCell_comp_twoCell_iff (C := D) (D := D) t c (fst D.obj Δ[1] ≫ (𝟙 D : D ⟶ D).hom) t₀ t₁
      c₀ c₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (hc.trans (twoCell_fst _ _ _).symm)
  exact ⟨c, c₀, c₁, hcinv, σ ≫ i, (reassoc_of% hσ₂) i |>.trans ht, (reassoc_of% hσ₀) i,
    ((reassoc_of% hσ₁) i).trans (congrArg (fst _ _ ≫ ·) (Category.id_comp i))⟩

/-- An endofunctor `L` with values among the objects in `P` and a transformation `η` from the
identity, invertible at the objects in `P` and inverted by `L`, gives an adjunction between the
corestriction of `L` and the inclusion of the full subcategory on `P`, with unit `η` and
invertible counit. -/
theorem exists_adjunction_fullSubcomplex_of_idempotent
    (L : C.obj ⟶ C.obj) (η : C.obj ⊗ Δ[1] ⟶ C.obj) (η₀ : ι₀ ≫ η = 𝟙 C.obj) (η₁ : ι₁ ≫ η = L)
    (hL : ∀ x, L.app _ x ∈ P)
    (hP : ∀ x ∈ P, IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))))
    (hLη : IsInvertibleTransformation (η ≫ L)) :
    ∃ (F : C ⟶ ⟨fullSubcomplex C.obj P, inferInstance⟩)
      (adj : Adjunction F (ObjectProperty.homMk (fullSubcomplex C.obj P).ι)),
      F.hom ≫ (fullSubcomplex C.obj P).ι = L ∧ adj.unit = η ∧
        IsInvertibleTransformation adj.counit := by
  have := C.property
  let D : SSet.QCat.{u} := ⟨fullSubcomplex C.obj P, inferInstance⟩
  let G : D ⟶ C := ObjectProperty.homMk (fullSubcomplex C.obj P).ι
  let F₀ : C.obj ⟶ (fullSubcomplex C.obj P : SSet.{u}) :=
    Subcomplex.lift L (range_le_fullSubcomplex _ hL)
  have hF₀ : F₀ ≫ (fullSubcomplex C.obj P).ι = L := Subcomplex.lift_ι _ _
  let F : C ⟶ D := ObjectProperty.homMk F₀
  have u₀ : ι₀ ≫ η = (𝟙 C : C ⟶ C).hom := η₀
  have u₁ : ι₁ ≫ η = (F ≫ G).hom := η₁.trans hF₀.symm
  obtain ⟨c, c₀, c₁, hcinv, hright⟩ := exists_counit_fullSubcomplex η η₀ F u₁ hP
  have h₀ : ι₀ ≫ η ≫ F.hom = (𝟙 C ≫ F).hom := by rw [← Category.assoc, u₀]; rfl
  have h₁ : ι₁ ≫ η ≫ F.hom = ((F ≫ G) ≫ F).hom := by rw [← Category.assoc, u₁]; rfl
  have hFη : IsInvertibleTransformation (η ≫ F₀) :=
    isInvertibleTransformation_of_comp_ι _ (by rwa [Category.assoc, hF₀])
  have w₁ : IsIso (Bicategory.whiskerRight (twoCell (C := C) (D := C) η u₀ u₁) F) := by
    rw [twoCell_whiskerRight (C := C) (D := C) η u₀ u₁ F h₀ h₁]
    exact isIso_twoCell (C := C) (D := D) _ h₀ h₁ hFη
  have w₂ : IsIso (twoCell (C := D) (D := D) (f := G ≫ F) (g := 𝟙 D) c c₀ c₁) :=
    isIso_twoCell (C := D) (D := D) c c₀ c₁ hcinv
  have := @Bicategory.isIso_leftZigzag _ _ C D F G (twoCell (C := C) (D := C) η u₀ u₁)
    (twoCell (C := D) (D := D) (f := G ≫ F) (g := 𝟙 D) c c₀ c₁) w₁ w₂
  exact ⟨F,
    { unit := η
      counit := c
      ι₀_unit := η₀
      ι₁_unit := u₁
      ι₀_counit := c₀
      ι₁_counit := c₁
      left_triangle :=
        (leftZigzag_twoCell_iff (C := C) (D := D) (F := F) (G := G) η c u₀ u₁ c₀ c₁).1
        (Bicategory.left_triangle_of_right_triangle_of_isIso _ _
          ((rightZigzag_twoCell_iff (C := C) (D := D) (F := F) (G := G)
            η c u₀ u₁ c₀ c₁).2 hright))
      right_triangle := hright },
    hF₀, rfl, hcinv⟩

end InfinityCat
