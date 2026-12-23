import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.OrderedActionFibre

/-!
# Galois connections over an ordered monoid

An equivariant monotone map with a right adjoint gives an adjunction of the infinity-categories
of the two actions over the monoid, with unit, counit and triangles over the monoid.  The right
adjoint is only lax, so this need not be an adjunction of linear functors.

## Main definitions

* `InfinityCat.ActionBar.nerveAdjunctionOver`: the adjunction over the monoid.
-/

namespace InfinityCat.ActionBar

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidBar

universe u

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
  {P : Type u} [PartialOrder P] [MulAction M P] [MonotoneAction M P]
  {Q : Type u} [PartialOrder Q] [MulAction M Q] [MonotoneAction M Q]
  {g : P →o Q} (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) {h : Q →o P}
  (gc : GaloisConnection g h)

/-- The unit over the monoid. -/
def unitOver : 𝟭 (OrderedElements (functor M P)) ⟶
    OrderedElements.mapFunctor (ActionBar.map g hg) ⋙ rightFunctor hg gc where
  app x := ⟨𝟙 x.base, le_of_eq_of_le
    (DFunLike.congr_fun (congrArg PartOrd.Hom.hom ((functor M P).map_id x.base)) _)
    (show x.val ≤ (x.val.1, h (g x.val.2)) from ⟨le_rfl, gc.le_u_l x.val.2⟩)⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- An equivariant map and its adjoint, over the monoid. -/
def adjunctionOver : OrderedElements.mapFunctor (ActionBar.map g hg) ⊣ rightFunctor hg gc where
  unit := unitOver hg gc
  counit := counitOver hg gc
  left_triangle_components x := Subtype.ext (Category.id_comp (𝟙 x.base))
  right_triangle_components x := Subtype.ext (Category.id_comp (𝟙 x.base))

/-- The adjunction of infinity-categories of an equivariant map and its adjoint. -/
noncomputable def nerveAdjunctionOver :
    Adjunction (nerveQCatMap (OrderedElements.mapFunctor (ActionBar.map g hg)))
      (nerveQCatMap (rightFunctor hg gc)) where
  unit := nerveHomotopy (adjunctionOver hg gc).unit
  counit := nerveHomotopy (adjunctionOver hg gc).counit
  ι₀_unit := ι₀_nerveHomotopy _
  ι₁_unit := ι₁_nerveHomotopy _
  ι₀_counit := ι₀_nerveHomotopy _
  ι₁_counit := ι₁_nerveHomotopy _
  left_triangle := (exists_prisms_of_adjunction (adjunctionOver hg gc)).1
  right_triangle := (exists_prisms_of_adjunction (adjunctionOver hg gc)).2

/-- A prism of transformations that lie over identities is constant over the base. -/
theorem nervePrism_comp_eq {J D E : Type u} [Category.{0} J] [Category.{0} D] [Category.{0} E]
    {F₀ F₁ F₂ : J ⥤ D} (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) (R : D ⥤ E) (K : J ⥤ E)
    (h₀ : F₀ ⋙ R = K) (h₁ : F₁ ⋙ R = K) (h₂ : F₂ ⋙ R = K)
    (hα : Functor.whiskerRight α R = eqToHom (h₀.trans h₁.symm))
    (hβ : Functor.whiskerRight β R = eqToHom (h₁.trans h₂.symm)) :
    nervePrism α β ≫ nerveMap R = fst _ _ ≫ nerveMap K := by
  have h1 : prismFunctor α β ⋙ R =
      Functor.uncurry.obj (ComposableArrows.mk₂ α β ⋙ (Functor.whiskeringRight J D E).obj R) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (R.map_comp _ _)
  have h2 : ComposableArrows.mk₂ α β ⋙ (Functor.whiskeringRight J D E).obj R =
      (Functor.const (Fin 3)).obj K :=
    ComposableArrows.ext₂ h₀ h₁ h₂
      (hα.trans ((eqToHom_trans h₀ h₁.symm).symm.trans
        (congrArg (eqToHom h₀ ≫ ·) (Category.id_comp _).symm)))
      (hβ.trans ((eqToHom_trans h₁ h₂.symm).symm.trans
        (congrArg (eqToHom h₁ ≫ ·) (Category.id_comp _).symm)))
  have h3 : Functor.uncurry.obj ((Functor.const (Fin 3)).obj K) =
      CategoryTheory.Prod.snd (Fin 3) J ⋙ K :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by simp
  rw [nervePrism, Category.assoc, ← nerveMap_comp', h1, h2, h3]
  rfl

/-- The unit, the counit and both triangles of the adjunction lie over the monoid. -/
theorem nerveAdjunctionOver_over :
    (nerveAdjunctionOver hg gc).unit ≫ toMonoid M P = fst _ _ ≫ toMonoid M P ∧
      (nerveAdjunctionOver hg gc).counit ≫ toMonoid M Q = fst _ _ ≫ toMonoid M Q ∧
      (∃ σ : nerve (OrderedElements (functor M P)) ⊗ Δ[2] ⟶ nerve (OrderedElements (functor M Q)),
        σ ≫ toMonoid M Q = fst _ _ ≫ toMonoid M P ∧
        (nerve (OrderedElements (functor M P)) ◁ stdSimplex.δ 2) ≫ σ =
          (nerveAdjunctionOver hg gc).unit ≫ linearMap g hg ∧
        (nerve (OrderedElements (functor M P)) ◁ stdSimplex.δ 0) ≫ σ =
          (linearMap g hg ▷ Δ[1]) ≫ (nerveAdjunctionOver hg gc).counit ∧
        (nerve (OrderedElements (functor M P)) ◁ stdSimplex.δ 1) ≫ σ =
          fst _ _ ≫ linearMap g hg) ∧
      ∃ τ : nerve (OrderedElements (functor M Q)) ⊗ Δ[2] ⟶ nerve (OrderedElements (functor M P)),
        τ ≫ toMonoid M P = fst _ _ ≫ toMonoid M Q ∧
        (nerve (OrderedElements (functor M Q)) ◁ stdSimplex.δ 2) ≫ τ =
          (nerveMap (rightFunctor hg gc) ▷ Δ[1]) ≫ (nerveAdjunctionOver hg gc).unit ∧
        (nerve (OrderedElements (functor M Q)) ◁ stdSimplex.δ 0) ≫ τ =
          (nerveAdjunctionOver hg gc).counit ≫ nerveMap (rightFunctor hg gc) ∧
        (nerve (OrderedElements (functor M Q)) ◁ stdSimplex.δ 1) ≫ τ =
          fst _ _ ≫ nerveMap (rightFunctor hg gc) := by
  have hu : nerveHomotopy (adjunctionOver hg gc).unit ≫ toMonoid M P = fst _ _ ≫ toMonoid M P := by
    rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    have e : Functor.whiskerRight (adjunctionOver hg gc).unit
        (OrderedElements.mapFunctor (forget M P)) =
        𝟙 (OrderedElements.mapFunctor (forget M P)) := by
      ext x
      exact Subtype.ext rfl
    exact (congrArg nerveHomotopy e).trans (nerveHomotopy_id _)
  refine ⟨hu, nerveHomotopy_counitOver_comp hg gc, ?_, ?_⟩
  · refine ⟨nervePrism (Functor.whiskerRight (adjunctionOver hg gc).unit
      (OrderedElements.mapFunctor (ActionBar.map g hg)))
      (Functor.whiskerLeft (OrderedElements.mapFunctor (ActionBar.map g hg))
        (adjunctionOver hg gc).counit), ?_, ?_, ?_, ?_⟩
    · exact nervePrism_comp_eq _ _ (OrderedElements.mapFunctor (forget M Q))
        (OrderedElements.mapFunctor (forget M P)) rfl rfl rfl (by ext x; exact Subtype.ext rfl)
        (by ext x; exact Subtype.ext rfl)
    · exact (δ_two_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
    · exact (δ_zero_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
    · refine (δ_one_nervePrism _ _).trans ?_
      exact (congrArg nerveHomotopy (by ext x; exact Subtype.ext (Category.id_comp (𝟙 x.base)))).trans
        (nerveHomotopy_id (OrderedElements.mapFunctor (ActionBar.map g hg)))
  · refine ⟨nervePrism (Functor.whiskerLeft (rightFunctor hg gc) (adjunctionOver hg gc).unit)
      (Functor.whiskerRight (adjunctionOver hg gc).counit (rightFunctor hg gc)), ?_, ?_, ?_, ?_⟩
    · exact nervePrism_comp_eq _ _ (OrderedElements.mapFunctor (forget M P))
        (OrderedElements.mapFunctor (forget M Q)) rfl rfl rfl (by ext x; exact Subtype.ext rfl)
        (by ext x; exact Subtype.ext rfl)
    · exact (δ_two_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
    · exact (δ_zero_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
    · refine (δ_one_nervePrism _ _).trans ?_
      exact (congrArg nerveHomotopy (by ext x; exact Subtype.ext (Category.id_comp (𝟙 x.base)))).trans
        (nerveHomotopy_id (rightFunctor hg gc))

end InfinityCat.ActionBar
