import Canon.Lemmas.Links.LocalModule.LaxLift

/-!
# Restriction of local modules along a morphism of algebras

A morphism of algebras `f : A ⟶ A'` in a braided monoidal category makes every local module over
`A'` a local module over `A`.

* `FurtherTheorems.RelativeProduct.restrictScalars f`: the functor.
* `FurtherTheorems.RelativeProduct.restrictScalarsBraided f`: when `f` is an isomorphism, the functor
  is a braided equivalence.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj TensorCat TensorCat.LocalMod
  Published.LocalModule

namespace FurtherTheorems.RelativeProduct

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P] {A A' : P}
  [MonObj A] [MonObj A']

/-- A local module over `A'`, as a local module over `A` along a morphism of algebras. -/
abbrev restrict (f : A ⟶ A') [IsMonHom f] (N : LocalMod A') : LocalMod A where
  X := N.X
  act := N.X ◁ f ≫ N.act
  act_one := by rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, N.act_one]
  act_mul := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp, Category.assoc, N.act_mul,
      comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def,
      whiskerLeft_comp]
    simp
  act_local := by
    rw [← BraidedCategory.braiding_naturality_left_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc, N.act_local]

/-- Restriction of local modules along a morphism of algebras. -/
def restrictScalars (f : A ⟶ A') [IsMonHom f] : LocalMod A' ⥤ LocalMod A where
  obj N := restrict f N
  map {M N} g := ⟨g.1, by
    change (M.X ◁ f ≫ M.act) ≫ g.1 = g.1 ▷ A ≫ N.X ◁ f ≫ N.act
    rw [Category.assoc, g.2, whisker_exchange_assoc]⟩

section Linear

variable [Preadditive P] [MonoidalPreadditive P] (f : A ⟶ A') [IsMonHom f]

instance restrictScalars_additive : (restrictScalars f).Additive where

instance restrictScalars_linear (k : Type w) [Semiring k] [Linear k P] [MonoidalLinear k P] :
    (restrictScalars f).Linear k where

end Linear

section Iso

variable (f : A ⟶ A') [IsMonHom f] [IsIso f]

instance restrictScalars_faithful : (restrictScalars f).Faithful where
  map_injective h := hom_ext (congrArg (fun f => f.1) h)

instance restrictScalars_full : (restrictScalars f).Full where
  map_surjective {M N} g := by
    obtain ⟨g, hg⟩ : { h : M.X ⟶ N.X //
      (M.X ◁ f ≫ M.act) ≫ h = h ▷ A ≫ N.X ◁ f ≫ N.act } := g
    refine ⟨⟨g, ?_⟩, rfl⟩
    rw [← cancel_epi (M.X ◁ f), ← Category.assoc, hg, whisker_exchange_assoc]

instance restrictScalars_essSurj : (restrictScalars f).EssSurj where
  mem_essImage N :=
    have : IsMonHom (inv f) := inferInstanceAs (IsMonHom (asIso f).inv)
    ⟨restrict (inv f) N, ⟨isoMk (Iso.refl N.X) (by
      change (N.X ◁ f ≫ N.X ◁ inv f ≫ N.act) ≫ 𝟙 N.X = 𝟙 N.X ▷ A ≫ N.act
      simp)⟩⟩

instance restrictScalars_isEquivalence : (restrictScalars f).IsEquivalence where

variable [IsCommMonObj A] [IsCommMonObj A'] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The underlying object of the restriction of a local module is lax monoidal. -/
@[instance_reducible]
noncomputable def restrictScalarsForgetLaxMonoidal :
    (restrictScalars f ⋙ forget A).LaxMonoidal :=
  inferInstanceAs (forget A').LaxMonoidal

attribute [local instance] restrictScalarsForgetLaxMonoidal

/-- Restriction along an isomorphism of algebras respects the tensor products of local modules. -/
theorem isLaxLift_restrictScalars : IsLaxLift (restrictScalars f) := by
  have hβ (N : LocalMod A') : (β_ A N.X).hom ≫ (restrict f N).act =
      f ▷ N.X ≫ (β_ A' N.X).hom ≫ N.act :=
    (BraidedCategory.braiding_naturality_left_assoc f N.X N.act).symm
  refine .mk (fun M N => ?_) (fun M N => ?_) (fun M N => ?_) ?_
  · change (restrict f M).act ▷ N.X ≫ tensorπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ (restrict f N).act) ≫ tensorπ M N
    rw [hβ, comp_whiskerRight, Category.assoc, tensorπ_condition,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
  · change tensorπ M N ▷ A ≫ (M ⊗ N).X ◁ f ≫ (M ⊗ N).act =
      (α_ M.X N.X A).hom ≫ M.X ◁ (N.X ◁ f ≫ N.act) ≫ tensorπ M N
    rw [← whisker_exchange_assoc, tensorπ_act]
    simp
  · have h : M.act ▷ N.X ≫ tensorπ (restrict f M) (restrict f N) =
        (α_ M.X A' N.X).hom ≫ M.X ◁ ((β_ A' N.X).hom ≫ N.act) ≫
          tensorπ (restrict f M) (restrict f N) := by
      rw [← cancel_epi ((M.X ◁ f) ▷ N.X), ← comp_whiskerRight_assoc]
      refine (tensorπ_condition (restrict f M) (restrict f N)).trans ?_
      rw [hβ, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
    exact isIso_of_epi (tensorπ (restrict f M) (restrict f N)) (tensorπ M N)
      (tensorπ_descTensor _ _) (tensorπ_desc _ h)
  · change IsIso ((λ_ A).inv ≫ η[A'] ▷ A ≫ A' ◁ f ≫ μ[A'])
    rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    infer_instance

/-- Restriction along an isomorphism of algebras is braided. -/
@[instance_reducible]
noncomputable def restrictScalarsBraided : (restrictScalars f).Braided :=
  (isLaxLift_restrictScalars f).braided fun M N => tensorπ_braiding M N

end Iso

end FurtherTheorems.RelativeProduct
