import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Functors out of a simplicial set as a 2-functor

Composition on the outside is a strict 2-functor of the homotopy 2-category of quasicategories,
which sends `C` to the quasicategory of functors `K ⟶ C`. So adjunctions, and squares with an
invertible mate, stay such after adding parameters in `K`.

## Main definition

* `InfinityCat.postcompTwoFunctor`: the strict pseudofunctor `Fun(K, -)`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {C D E : SSet.QCat.{u}} (K : SSet.{u})

/-- The end of the induced transformation at the start of the interval. -/
theorem ι₀_postcompTransformation_funQCat {f : C ⟶ D} {h : C.obj ⊗ Δ[1] ⟶ D.obj}
    (h₀ : ι₀ ≫ h = f.hom) : ι₀ ≫ postcompTransformation K h = (funQCatMap K f).hom :=
  (lift_const_postcompTransformation _ h).trans (congrArg (ihom K).map h₀)

/-- The end of the induced transformation at the end of the interval. -/
theorem ι₁_postcompTransformation_funQCat {f : C ⟶ D} {h : C.obj ⊗ Δ[1] ⟶ D.obj}
    (h₁ : ι₁ ≫ h = f.hom) : ι₁ ≫ postcompTransformation K h = (funQCatMap K f).hom :=
  (lift_const_postcompTransformation _ h).trans (congrArg (ihom K).map h₁)

/-- The 2-cell of the transformation induced on functors out of `K`. -/
def postcompCell {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = g.hom) : funQCatMap K f ⟶ funQCatMap K g :=
  twoCell (postcompTransformation K h) (ι₀_postcompTransformation_funQCat K h₀)
    (ι₁_postcompTransformation_funQCat K h₁)

/-- Composites of transformations induce composites. -/
theorem postcompCell_comp {f g k : C ⟶ D} {a b c : C.obj ⊗ Δ[1] ⟶ D.obj}
    {a₀ : ι₀ ≫ a = f.hom} {a₁ : ι₁ ≫ a = g.hom} {b₀ : ι₀ ≫ b = g.hom} {b₁ : ι₁ ≫ b = k.hom}
    {c₀ : ι₀ ≫ c = f.hom} {c₁ : ι₁ ≫ c = k.hom}
    (h : twoCell a a₀ a₁ ≫ twoCell b b₀ b₁ = twoCell c c₀ c₁) :
    postcompCell K a a₀ a₁ ≫ postcompCell K b b₀ b₁ = postcompCell K c c₀ c₁ := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (twoCell_comp_twoCell_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  exact (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨postcompTransformation K σ,
    (whiskerLeft_postcompTransformation _ σ).trans (congrArg _ h₂),
    (whiskerLeft_postcompTransformation _ σ).trans (congrArg _ h₀),
    (whiskerLeft_postcompTransformation _ σ).trans (congrArg _ h₁)⟩

/-- The constant transformation induces the identity. -/
theorem postcompCell_fst (f : C ⟶ D) :
    postcompCell K (f := f) (g := f) (fst C.obj Δ[1] ≫ f.hom) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) = 𝟙 (funQCatMap K f) := by
  refine Eq.trans ?_ (twoCell_fst (funQCatMap K f) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
  simp only [postcompCell, postcompTransformation_fst_comp]
  rfl

/-- The induced 2-cell depends on the 2-cell alone. -/
theorem postcompCell_congr {f g : C ⟶ D} {a b : C.obj ⊗ Δ[1] ⟶ D.obj} {a₀ : ι₀ ≫ a = f.hom}
    {a₁ : ι₁ ≫ a = g.hom} {b₀ : ι₀ ≫ b = f.hom} {b₁ : ι₁ ≫ b = g.hom}
    (h : twoCell a a₀ a₁ = twoCell b b₀ b₁) :
    postcompCell K a a₀ a₁ = postcompCell K b b₀ b₁ := by
  have := postcompCell_comp K (a₀ := a₀) (a₁ := a₁) (b₀ := ι₀_fst_assoc _ _)
    (b₁ := ι₁_fst_assoc _ _) (c₀ := b₀) (c₁ := b₁) (k := g)
    (by rw [twoCell_fst, Category.comp_id, h])
  rwa [postcompCell_fst, Category.comp_id] at this

/-- The action of `Fun(K, -)` on 2-cells. -/
def postcompTwoMap {f g : C ⟶ D} (m : f ⟶ g) : funQCatMap K f ⟶ funQCatMap K g :=
  postcompCell K _ (exists_twoCell_eq m).choose_spec.choose
    (exists_twoCell_eq m).choose_spec.choose_spec.choose

/-- The action on the 2-cell of a transformation. -/
theorem postcompTwoMap_twoCell {f g : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) :
    postcompTwoMap K (twoCell h h₀ h₁) = postcompCell K h h₀ h₁ :=
  postcompCell_congr K (exists_twoCell_eq _).choose_spec.choose_spec.choose_spec

/-- Composition of functors is preserved. -/
theorem funQCatMap_comp (f : C ⟶ D) (g : D ⟶ E) :
    funQCatMap K (f ≫ g) = funQCatMap K f ≫ funQCatMap K g :=
  ObjectProperty.hom_ext _ ((ihom K).map_comp f.hom g.hom)

/-- A 2-cell of a transformation read between equal functors. -/
theorem twoCell_eq_eqToHom_comp {f f' g g' : C ⟶ D} (ef : f' = f) (eg : g = g')
    {a b : C.obj ⊗ Δ[1] ⟶ D.obj} (hab : a = b) (a₀ : ι₀ ≫ a = f'.hom) (a₁ : ι₁ ≫ a = g'.hom)
    (b₀ : ι₀ ≫ b = f.hom) (b₁ : ι₁ ≫ b = g.hom) :
    twoCell a a₀ a₁ = eqToHom ef ≫ twoCell b b₀ b₁ ≫ eqToHom eg := by
  subst ef eg hab
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The induced 2-cells commute with whiskering on the left. -/
theorem postcompCell_whiskerLeft (f : C ⟶ D) {g g' : D ⟶ E} (h : D.obj ⊗ Δ[1] ⟶ E.obj)
    (h₀ : ι₀ ≫ h = g.hom) (h₁ : ι₁ ≫ h = g'.hom)
    (h₀' : ι₀ ≫ (f.hom ▷ Δ[1]) ≫ h = (f ≫ g).hom)
    (h₁' : ι₁ ≫ (f.hom ▷ Δ[1]) ≫ h = (f ≫ g').hom) :
    postcompCell K ((f.hom ▷ Δ[1]) ≫ h) h₀' h₁' =
      eqToHom (funQCatMap_comp K f g) ≫
        Bicategory.whiskerLeft (funQCatMap K f) (postcompCell K h h₀ h₁) ≫
          eqToHom (funQCatMap_comp K f g').symm := by
  have e₀ : ι₀ ≫ ((funQCatMap K f).hom ▷ Δ[1]) ≫ postcompTransformation K h =
      (funQCatMap K f ≫ funQCatMap K g).hom :=
    (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₀_postcompTransformation_funQCat K h₀))
  have e₁ : ι₁ ≫ ((funQCatMap K f).hom ▷ Δ[1]) ≫ postcompTransformation K h =
      (funQCatMap K f ≫ funQCatMap K g').hom :=
    (ι₁_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₁_postcompTransformation_funQCat K h₁))
  have hw := whiskerLeft_twoCell (C := funQCat K C) (D := funQCat K D) (D' := funQCat K E)
    (f := funQCatMap K g) (g := funQCatMap K g') (postcompTransformation K h) (ι₀_postcompTransformation_funQCat K h₀)
    (ι₁_postcompTransformation_funQCat K h₁) (funQCatMap K f) e₀ e₁
  have hab : ((ihom K).map f.hom ▷ Δ[1]) ≫ postcompTransformation K h =
      postcompTransformation K ((f.hom ▷ Δ[1]) ≫ h) := whiskerRight_postcompTransformation f.hom h
  have hc := twoCell_eq_eqToHom_comp (C := funQCat K C) (D := funQCat K E)
    (funQCatMap_comp K f g) (funQCatMap_comp K f g').symm
    (a := postcompTransformation K ((f.hom ▷ Δ[1]) ≫ h))
    (b := ((funQCatMap K f).hom ▷ Δ[1]) ≫ postcompTransformation K h) hab.symm
    (ι₀_postcompTransformation_funQCat K h₀') (ι₁_postcompTransformation_funQCat K h₁') e₀ e₁
  rw [← hw] at hc
  exact hc

/-- The induced 2-cells commute with whiskering on the right. -/
theorem postcompCell_whiskerRight {f f' : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = f'.hom) (g : D ⟶ E)
    (h₀' : ι₀ ≫ h ≫ g.hom = (f ≫ g).hom) (h₁' : ι₁ ≫ h ≫ g.hom = (f' ≫ g).hom) :
    postcompCell K (h ≫ g.hom) h₀' h₁' =
      eqToHom (funQCatMap_comp K f g) ≫
        Bicategory.whiskerRight (postcompCell K h h₀ h₁) (funQCatMap K g) ≫
          eqToHom (funQCatMap_comp K f' g).symm := by
  have e₀ : ι₀ ≫ postcompTransformation K h ≫ (funQCatMap K g).hom =
      (funQCatMap K f ≫ funQCatMap K g).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₀_postcompTransformation_funQCat K h₀))
  have e₁ : ι₁ ≫ postcompTransformation K h ≫ (funQCatMap K g).hom =
      (funQCatMap K f' ≫ funQCatMap K g).hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₁_postcompTransformation_funQCat K h₁))
  have hw := twoCell_whiskerRight (C := funQCat K C) (D := funQCat K D) (D' := funQCat K E)
    (f := funQCatMap K f) (g := funQCatMap K f') (postcompTransformation K h) (ι₀_postcompTransformation_funQCat K h₀)
    (ι₁_postcompTransformation_funQCat K h₁) (funQCatMap K g) e₀ e₁
  have hab : postcompTransformation K h ≫ (ihom K).map g.hom =
      postcompTransformation K (h ≫ g.hom) := postcompTransformation_comp h g.hom
  have hc := twoCell_eq_eqToHom_comp (C := funQCat K C) (D := funQCat K E)
    (funQCatMap_comp K f g) (funQCatMap_comp K f' g).symm
    (a := postcompTransformation K (h ≫ g.hom))
    (b := postcompTransformation K h ≫ (funQCatMap K g).hom) hab.symm
    (ι₀_postcompTransformation_funQCat K h₀') (ι₁_postcompTransformation_funQCat K h₁') e₀ e₁
  exact hc.trans (congrArg (fun z => eqToHom (funQCatMap_comp K f g) ≫ z ≫
    eqToHom (funQCatMap_comp K f' g).symm) hw.symm)

/-- The strict pseudofunctor sending a quasicategory to its quasicategory of functors out of
`K`. -/
def postcompTwoFunctor : StrictPseudofunctor SSet.QCat.{u} SSet.QCat.{u} :=
  StrictPseudofunctor.mk''
    { obj := funQCat K
      map := funQCatMap K
      map₂ := postcompTwoMap K
      map₂_id := fun f =>
        (congrArg (postcompTwoMap K) (twoCell_fst f (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))).symm.trans
          ((postcompTwoMap_twoCell K _ _ _).trans (postcompCell_fst K f))
      map₂_comp := fun {X Y f g k} m n => by
        obtain ⟨a, a₀, a₁, rfl⟩ := exists_twoCell_eq m
        obtain ⟨b, b₀, b₁, rfl⟩ := exists_twoCell_eq n
        obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (twoCell a a₀ a₁ ≫ twoCell b b₀ b₁)
        exact (congrArg (postcompTwoMap K) hc.symm).trans ((postcompTwoMap_twoCell K _ _ _).trans
          ((postcompCell_comp K hc.symm).symm.trans (congrArg₂ (· ≫ ·)
            (postcompTwoMap_twoCell K _ _ _).symm (postcompTwoMap_twoCell K _ _ _).symm)))
      map_id := fun X => ObjectProperty.hom_ext _ ((ihom K).map_id X.obj)
      map_comp := funQCatMap_comp K
      map₂_whisker_left := fun {X Y Z} f {g g'} m => by
        obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
        have h₀' : ι₀ ≫ (f.hom ▷ Δ[1]) ≫ h = (f ≫ g).hom := by rw [ι₀_comp_assoc, h₀]; rfl
        have h₁' : ι₁ ≫ (f.hom ▷ Δ[1]) ≫ h = (f ≫ g').hom := by rw [ι₁_comp_assoc, h₁]; rfl
        exact ((congrArg (postcompTwoMap K) (whiskerLeft_twoCell h h₀ h₁ f h₀' h₁')).trans
          ((postcompTwoMap_twoCell K _ _ _).trans (postcompCell_whiskerLeft K f h h₀ h₁ h₀' h₁'))).trans
          (congrArg (fun z => eqToHom (funQCatMap_comp K f g) ≫
            Bicategory.whiskerLeft (funQCatMap K f) z ≫ eqToHom (funQCatMap_comp K f g').symm)
            (postcompTwoMap_twoCell K h h₀ h₁).symm)
      map₂_whisker_right := fun {X Y Z f f'} m g => by
        obtain ⟨h, h₀, h₁, rfl⟩ := exists_twoCell_eq m
        have h₀' : ι₀ ≫ h ≫ g.hom = (f ≫ g).hom := by rw [← Category.assoc, h₀]; rfl
        have h₁' : ι₁ ≫ h ≫ g.hom = (f' ≫ g).hom := by rw [← Category.assoc, h₁]; rfl
        exact ((congrArg (postcompTwoMap K) (twoCell_whiskerRight h h₀ h₁ g h₀' h₁')).trans
          ((postcompTwoMap_twoCell K _ _ _).trans (postcompCell_whiskerRight K h h₀ h₁ g h₀' h₁'))).trans
          (congrArg (fun z => eqToHom (funQCatMap_comp K f g) ≫
            Bicategory.whiskerRight z (funQCatMap K g) ≫ eqToHom (funQCatMap_comp K f' g).symm)
            (postcompTwoMap_twoCell K h h₀ h₁).symm) }

end InfinityCat
