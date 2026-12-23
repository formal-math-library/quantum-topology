import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MappingClasses
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Adjunctions between quasicategories of functors

A map `C ⊗ X ⟶ D` acts on the maps out of a simplicial set `K` and gives a map
`Fun(K, C) ⊗ X ⟶ Fun(K, D)`.  So an adjunction between quasicategories gives one between the
quasicategories of functors out of `K`, whose counit is invertible when the first one is.  As the
morphisms of the homotopy categories of these quasicategories compute the homotopy classes of maps
into mapping spaces, a right adjoint with invertible counit is fully faithful.

## Main results

* `InfinityCat.Adjunction.isInvertibleTransformation_counit_funQCat`: invertible counits pass
  to quasicategories of functors.
* `InfinityCat.Adjunction.isFullyFaithful_of_counit`: a right adjoint with invertible counit is
  fully faithful.
* `InfinityCat.Adjunction.isFullyFaithful_of_iso`: so is one whose composite with the left
  adjoint is isomorphic to the identity on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The transformation of functors of composition starts at composition with the start. -/
theorem ι₀_postcompTransformation (K : SSet.{u}) {h : X ⊗ Δ[1] ⟶ Y} {f : X ⟶ Y}
    (h₀ : ι₀ ≫ h = f) : ι₀ ≫ postcompTransformation K h = (ihom K).map f :=
  (lift_const_postcompTransformation _ h).trans (congrArg (ihom K).map h₀)

/-- The transformation of functors of composition ends at composition with the end. -/
theorem ι₁_postcompTransformation (K : SSet.{u}) {h : X ⊗ Δ[1] ⟶ Y} {f : X ⟶ Y}
    (h₁ : ι₁ ≫ h = f) : ι₁ ≫ postcompTransformation K h = (ihom K).map f :=
  (lift_const_postcompTransformation _ h).trans (congrArg (ihom K).map h₁)

attribute [local instance] TwoCells.homCategoryQCat

variable {C D : SSet.QCat.{u}} (K : SSet.{u})

/-- An invertible transformation gives an invertible transformation between the functors of
composition. -/
theorem isInvertibleTransformation_postcompTransformation {f g : C ⟶ D} {h : C.obj ⊗ Δ[1] ⟶ D.obj}
    (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (hh : IsInvertibleTransformation h) :
    IsInvertibleTransformation (postcompTransformation K h) := by
  have := TwoCells.isIso_twoCell h h₀ h₁ hh
  obtain ⟨b, b₀, b₁, hb⟩ := TwoCells.exists_twoCell_eq (inv (TwoCells.twoCell h h₀ h₁))
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (TwoCells.twoCell_comp_twoCell_iff h b (fst C.obj Δ[1] ≫ f.hom)
    h₀ h₁ b₀ b₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
      (by rw [hb, IsIso.hom_inv_id, TwoCells.twoCell_fst])
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := (TwoCells.twoCell_comp_twoCell_iff b h (fst C.obj Δ[1] ≫ g.hom)
    b₀ b₁ h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
      (by rw [hb, IsIso.inv_hom_id, TwoCells.twoCell_fst])
  let H := TwoCells.twoCell (f := funQCatMap K f) (g := funQCatMap K g) (postcompTransformation K h)
    (ι₀_postcompTransformation K h₀) (ι₁_postcompTransformation K h₁)
  let B := TwoCells.twoCell (f := funQCatMap K g) (g := funQCatMap K f) (postcompTransformation K b)
    (ι₀_postcompTransformation K b₀) (ι₁_postcompTransformation K b₁)
  have face : ∀ (i : Fin 3) (ρ : C.obj ⊗ Δ[2] ⟶ D.obj) (d : C.obj ⊗ Δ[1] ⟶ D.obj),
      (C.obj ◁ stdSimplex.δ i) ≫ ρ = d →
      ((funQCat K C).obj ◁ stdSimplex.δ i) ≫ postcompTransformation K ρ = postcompTransformation K d :=
    fun i ρ d hd => (whiskerLeft_postcompTransformation _ ρ).trans (congrArg _ hd)
  have : IsIso H := ⟨B,
    ((TwoCells.twoCell_comp_twoCell_iff (k := funQCatMap K f) _ _ _ _ _ _ _ (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _)).2 ⟨postcompTransformation K σ, face 2 σ h hσ₂, face 0 σ b hσ₀,
        (face 1 σ _ hσ₁).trans (postcompTransformation_fst_comp f.hom)⟩).trans (TwoCells.twoCell_fst _ _ _),
    ((TwoCells.twoCell_comp_twoCell_iff (k := funQCatMap K g) _ _ _ _ _ _ _ (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _)).2 ⟨postcompTransformation K τ, face 2 τ b hτ₂, face 0 τ h hτ₀,
        (face 1 τ _ hτ₁).trans (postcompTransformation_fst_comp g.hom)⟩).trans (TwoCells.twoCell_fst _ _ _)⟩
  exact TwoCells.isInvertibleTransformation_of_isIso_twoCell (f := funQCatMap K f)
    (g := funQCatMap K g) (postcompTransformation K h) _ _

namespace Adjunction

variable {F : C ⟶ D} {G : D ⟶ C}

/-- The adjunction between quasicategories of functors has invertible counit when the given one
does. -/
theorem isInvertibleTransformation_counit_funQCat (adj : InfinityCat.Adjunction F G)
    (h : IsInvertibleTransformation adj.counit) :
    IsInvertibleTransformation (adj.funQCat K).counit :=
  isInvertibleTransformation_postcompTransformation K (f := G ≫ F) (g := 𝟙 D) adj.ι₀_counit
    adj.ι₁_counit h

/-- A right adjoint of quasicategories with invertible counit is fully faithful. -/
theorem isFullyFaithful_of_counit (adj : InfinityCat.Adjunction F G)
    (h : IsInvertibleTransformation adj.counit) : IsFullyFaithful G.hom :=
  have := C.property
  have := D.property
  isFullyFaithful_of_bijective G.hom fun K x y => by
    obtain ⟨ff⟩ := (adj.funQCat K).isInvertibleTransformation_counit_iff_fullyFaithful.1
      (adj.isInvertibleTransformation_counit_funQCat K h)
    exact ff.map_bijective _ _

/-- A right adjoint is fully faithful as soon as, on homotopy categories, its composite with the
left adjoint is isomorphic to the identity by any natural isomorphism, be it the counit or not. -/
theorem isFullyFaithful_of_iso (adj : InfinityCat.Adjunction F G)
    (e : HoCat.functor G ⋙ HoCat.functor F ≅ 𝟭 _) : IsFullyFaithful G.hom :=
  adj.isFullyFaithful_of_counit (adj.isInvertibleTransformation_counit_iff.2
    (adj.homotopyCategoryAdjunction.isIso_counit_of_iso e))

/-- A right adjoint that is fully faithful on homotopy categories is fully faithful. -/
theorem isFullyFaithful_of_fullyFaithful (adj : InfinityCat.Adjunction F G)
    (h : (HoCat.functor G).FullyFaithful) : IsFullyFaithful G.hom :=
  adj.isFullyFaithful_of_counit
    (adj.isInvertibleTransformation_counit_iff_fullyFaithful.2 ⟨h⟩)

end Adjunction

end InfinityCat
