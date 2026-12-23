import Canon.Lemmas.GeometricCanonicalBasis.Duality.SelfExtension
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The action of an extension of the unit object on the derived category

Let `C` be a monoidal abelian category. An extension of the unit object by itself whose tensor
products are exact gives a natural extension `K ⟶ K ⊗ E ⟶ K` of the identity functor by itself.

## Main definitions and results

* `UnitExtension`: an extension of the unit object by itself with exact tensor products.
* `UnitExtension.selfExtension`: the natural extension of the identity functor.
* `UnitExtension.map_actionPlus_app`: the actions on derived categories are compatible with the
  right derived functor of the right adjoint of a monoidal functor.
-/

open CategoryTheory MonoidalCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section Adjunction

open Functor

variable {L : C ⥤ D} [L.Monoidal] {R : D ⥤ C} (adj : L ⊣ R) (E : C)

/-- The projection morphism `R K ⊗ E ⟶ R (K ⊗ L E)` for a right adjoint `R` of a monoidal functor
`L`. -/
noncomputable def projectionMap : R ⋙ tensorRight E ⟶ tensorRight (L.obj E) ⋙ R where
  app K := adj.homEquiv (R.obj K ⊗ E) (K ⊗ L.obj E)
    (OplaxMonoidal.δ L (R.obj K) E ≫ adj.counit.app K ▷ L.obj E)
  naturality K K' f := by
    change R.map f ▷ E ≫ _ = _ ≫ R.map (f ▷ L.obj E)
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
    refine congrArg _ ?_
    rw [← OplaxMonoidal.δ_natural_left_assoc, Category.assoc, ← comp_whiskerRight,
      ← comp_whiskerRight]
    exact congrArg (fun g ↦ _ ≫ g ▷ _) (adj.counit.naturality f)

/-- The morphism that belongs to the projection morphism under the adjunction. -/
theorem homEquiv_symm_projectionMap (K : D) :
    (adj.homEquiv (R.obj K ⊗ E) (K ⊗ L.obj E)).symm ((projectionMap adj E).app K) =
      OplaxMonoidal.δ L (R.obj K) E ≫ adj.counit.app K ▷ L.obj E :=
  Equiv.symm_apply_apply _ _

/-- The projection morphism is compatible with morphisms from the unit object to `E`. -/
theorem whiskerLeft_comp_projectionMap (i : 𝟙_ C ⟶ E) (K : D) :
    ((ρ_ (R.obj K)).inv ≫ R.obj K ◁ i) ≫ (projectionMap adj E).app K =
      R.map ((ρ_ K).inv ≫ K ◁ (LaxMonoidal.ε L ≫ L.map i)) := by
  apply (adj.homEquiv (R.obj K) (K ⊗ L.obj E)).symm.injective
  refine (adj.homEquiv_naturality_left_symm _ _).trans
    ((congrArg (_ ≫ ·) (homEquiv_symm_projectionMap adj E K)).trans ?_)
  rw [adj.homEquiv_counit, adj.counit_naturality, Functor.map_comp, Category.assoc,
    ← OplaxMonoidal.δ_natural_right_assoc, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, whisker_exchange, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp]
  rfl

/-- The projection morphism is compatible with morphisms from `E` to the unit object. -/
theorem projectionMap_comp_whiskerLeft (p : E ⟶ 𝟙_ C) (K : D) :
    (projectionMap adj E).app K ≫ R.map (K ◁ (L.map p ≫ OplaxMonoidal.η L) ≫ (ρ_ K).hom) =
      R.obj K ◁ p ≫ (ρ_ (R.obj K)).hom := by
  apply (adj.homEquiv (R.obj K ⊗ E) K).symm.injective
  refine (adj.homEquiv_naturality_right_symm _ _).trans
    ((congrArg (· ≫ _) (homEquiv_symm_projectionMap adj E K)).trans ?_)
  rw [adj.homEquiv_counit, Functor.map_comp, Category.assoc, Functor.Monoidal.map_rightUnitor,
    Category.assoc, Category.assoc, ← OplaxMonoidal.δ_natural_right_assoc, Category.assoc,
    ← rightUnitor_naturality, whisker_exchange_assoc, whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Adjunction

variable [Abelian C] [Abelian D] [MonoidalPreadditive C] [MonoidalPreadditive D]

/-- An extension of the unit object by itself whose tensor products with all objects are exact. -/
structure UnitExtension (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] where
  /-- The middle term. -/
  obj : C
  /-- The inclusion. -/
  i : 𝟙_ C ⟶ obj
  /-- The projection. -/
  p : obj ⟶ 𝟙_ C
  comp_eq_zero : i ≫ p = 0
  shortExact (K : C) : (ShortComplex.mk (K ◁ i) (K ◁ p) (by
    rw [← MonoidalCategory.whiskerLeft_comp, comp_eq_zero,
      MonoidalPreadditive.whiskerLeft_zero])).ShortExact

namespace UnitExtension

/-- The extension of the identity functor by the tensor products with an extension of the unit
object. -/
@[simps]
noncomputable def selfExtension (S : UnitExtension C) : SelfExtension C where
  functor := tensorRight S.obj
  additive := inferInstance
  ι :=
    { app K := (ρ_ K).inv ≫ K ◁ S.i
      naturality X Y f := by
        change f ≫ (ρ_ Y).inv ≫ Y ◁ S.i = ((ρ_ X).inv ≫ X ◁ S.i) ≫ f ▷ S.obj
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, Category.assoc] }
  π :=
    { app K := K ◁ S.p ≫ (ρ_ K).hom
      naturality X Y f := by
        change f ▷ S.obj ≫ Y ◁ S.p ≫ (ρ_ Y).hom = (X ◁ S.p ≫ (ρ_ X).hom) ≫ f
        rw [← whisker_exchange_assoc, Category.assoc, rightUnitor_naturality] }
  comp_eq_zero K := by
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, S.comp_eq_zero]
  shortExact K := ShortComplex.shortExact_of_iso (ShortComplex.isoMk (ρ_ K) (Iso.refl (K ⊗ S.obj))
    (ρ_ K) (by simp) (by simp)) (S.shortExact K)

/-- An extension of the unit object by itself is exact. -/
theorem shortExact_self (S : UnitExtension C) :
    (ShortComplex.mk S.i S.p S.comp_eq_zero).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk (λ_ (𝟙_ C)) (λ_ S.obj) (λ_ (𝟙_ C)))
    (S.shortExact (𝟙_ C))

open Functor DerivedCategory

/-- Two extensions that differ by an automorphism of the unit object on both ends have the same
action. -/
theorem actionPlus_congr [HasDerivedCategory C] {S S' : UnitExtension C} (w : 𝟙_ C ⟶ 𝟙_ C) [IsIso w]
    (e : S.obj ⟶ S'.obj) (h₁ : S.i ≫ e = w ≫ S'.i) (h₂ : e ≫ S'.p = S.p ≫ w) :
    S.selfExtension.actionPlus = S'.selfExtension.actionPlus := by
  let w' : 𝟭 C ⟶ 𝟭 C :=
    { app K := (ρ_ K).inv ≫ K ◁ w ≫ (ρ_ K).hom
      naturality X Y f := by
        change f ≫ (ρ_ Y).inv ≫ Y ◁ w ≫ (ρ_ Y).hom = ((ρ_ X).inv ≫ X ◁ w ≫ (ρ_ X).hom) ≫ f
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, Category.assoc,
          Category.assoc, rightUnitor_naturality] }
  have (K : C) : IsIso (w'.app K) := inferInstanceAs (IsIso ((ρ_ K).inv ≫ K ◁ w ≫ (ρ_ K).hom))
  refine SelfExtension.actionPlus_congr _ w' ((curriedTensor C).flip.map e) ?_ ?_
  · ext K
    change ((ρ_ K).inv ≫ K ◁ S.i) ≫ K ◁ e =
      ((ρ_ K).inv ≫ K ◁ w ≫ (ρ_ K).hom) ≫ (ρ_ K).inv ≫ K ◁ S'.i
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h₁]
    simp
  · ext K
    change K ◁ e ≫ K ◁ S'.p ≫ (ρ_ K).hom =
      (K ◁ S.p ≫ (ρ_ K).hom) ≫ (ρ_ K).inv ≫ K ◁ w ≫ (ρ_ K).hom
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂]
    simp

attribute [local instance] commShiftRightDerivedFunctorPlus

/-- Let `L` be a monoidal functor with a right adjoint `R`. The right derived functor of `R` is
compatible with the actions of two extensions of unit objects if `L` maps one of them to the
other. -/
theorem map_actionPlus_app [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives D]
    {L : C ⥤ D} [L.Monoidal] {R : D ⥤ C} [R.Additive] (adj : L ⊣ R) {S : UnitExtension C}
    {S' : UnitExtension D} (e : L.obj S.obj ⟶ S'.obj) (h₁ : LaxMonoidal.ε L ≫ L.map S.i ≫ e = S'.i)
    (h₂ : e ≫ S'.p = L.map S.p ≫ OplaxMonoidal.η L) (K : Plus D) :
    ShiftedHom.map (S'.selfExtension.actionPlus.app K : ShiftedHom K K (1 : ℤ))
      R.rightDerivedFunctorPlus =
        S.selfExtension.actionPlus.app (R.rightDerivedFunctorPlus.obj K) := by
  let θ : tensorRight (L.obj S.obj) ⟶ tensorRight S'.obj := (curriedTensor D).flip.map e
  refine S.selfExtension.map_actionPlus_app S'.selfExtension R
    (projectionMap adj S.obj ≫ whiskerRight θ R) (fun K ↦ ?_) (fun K ↦ ?_) K
  · change ((ρ_ (R.obj K)).inv ≫ R.obj K ◁ S.i) ≫ (projectionMap adj S.obj).app K ≫ R.map (K ◁ e) =
      R.map ((ρ_ K).inv ≫ K ◁ S'.i)
    rw [← Category.assoc, whiskerLeft_comp_projectionMap, ← R.map_comp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Category.assoc, h₁]
  · change ((projectionMap adj S.obj).app K ≫ R.map (K ◁ e)) ≫ R.map (K ◁ S'.p ≫ (ρ_ K).hom) =
      R.obj K ◁ S.p ≫ (ρ_ (R.obj K)).hom
    rw [Category.assoc, ← R.map_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂,
      projectionMap_comp_whiskerLeft]

end UnitExtension

end ComparisonTheorems.GeometricCanonicalBasis
