import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionUnits
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalDuality
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Tensor

/-!
# The derivation of a split thickening

Let `I : D ⥤ C` be monoidal with right adjoint `S`, and let `R : C ⥤ D` be a monoidal functor with
`R ⋙ I` the identity, such as the pullbacks along a closed embedding of spaces and along a
retraction of it.  Let the unit `𝟙 ⟶ S 𝟙` sit in a distinguished triangle with connecting map
`S 𝟙 ⟶ S L`.  By the projection formula `S N` is `R N ⊗ S 𝟙`, so that the connecting map has a
version with coefficients in `N`.  The unit of the adjunction at `P` followed by the connecting
map with coefficients in `I P` is the transpose of a map `I P ⟶ I P ⊗ L`.  It measures how far the
maps out of `I P` are from lifting to `P`, it is zero on the objects `R N`, and it is a derivation
in `P` when the connecting map is one.

## Main definitions and results

* `LanglandsSpectral.RankOne.UnitTriangle.splitBoundary`: the connecting map with coefficients.
* `UnitTriangle.derivation`: the derivation of a split thickening.
* `UnitTriangle.homEquiv_comp_boundary`: maps to the unit, followed by the connecting map.
* `UnitTriangle.derivation_app_obj`: it is zero on objects lifted by `R`.
* `UnitTriangle.IsDerivation.derivation_tensor`: the Leibniz rule.
* `UnitTriangle.IsBaseChange.derivation_app`: base change.
-/

noncomputable section

open CategoryTheory Category Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne.UnitTriangle

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Action

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} (adj : I ⊣ S) {R : C ⥤ D} (r : R ⋙ I ≅ 𝟭 C)

/-- Objects lifted by `R` act on the images of `S`. -/
def splitAction (N M : C) : R.obj N ⊗ S.obj M ⟶ S.obj (N ⊗ M) :=
  adj.projectionMap (R.obj N) M ≫ S.map (r.hom.app N ▷ M)

instance [∀ B A, IsIso (adj.projectionMap B A)] (N M : C) : IsIso (splitAction adj r N M) :=
  inferInstanceAs (IsIso (adj.projectionMap (R.obj N) M ≫ S.map (r.hom.app N ▷ M)))

/-- The action is natural in the first variable. -/
theorem splitAction_naturality_left {N N' : C} (f : N ⟶ N') (M : C) :
    R.map f ▷ S.obj M ≫ splitAction adj r N' M = splitAction adj r N M ≫ S.map (f ▷ M) := by
  have h := r.hom.naturality f
  simp only [Functor.comp_map, Functor.id_map] at h
  rw [splitAction, splitAction, ← assoc, adj.projectionMap_naturality_left, assoc, assoc,
    ← S.map_comp, ← S.map_comp, ← comp_whiskerRight, ← comp_whiskerRight, h]

/-- The action is natural in the second variable. -/
theorem splitAction_naturality_right (N : C) {M M' : C} (g : M ⟶ M') :
    R.obj N ◁ S.map g ≫ splitAction adj r N M' = splitAction adj r N M ≫ S.map (N ◁ g) := by
  rw [splitAction, splitAction, ← assoc, adj.projectionMap_naturality_right, assoc, assoc,
    ← S.map_comp, ← S.map_comp, whisker_exchange]
  rfl

/-- The action on the unit of `S 𝟙` is the transpose of the identification `r`. -/
theorem homEquiv_splitAction_unit (N : C) :
    R.obj N ◁ adj.homEquiv _ _ (η I) ≫ splitAction adj r N (𝟙_ C) ≫ S.map (ρ_ N).hom =
      (ρ_ (R.obj N)).hom ≫ adj.homEquiv (R.obj N) N (r.hom.app N) := by
  have h : S.map (r.hom.app N ▷ 𝟙_ C) ≫ S.map (ρ_ N).hom =
      S.map (ρ_ (I.obj (R.obj N))).hom ≫ S.map (r.hom.app N) := by
    rw [← S.map_comp, ← S.map_comp]
    exact congrArg S.map (rightUnitor_naturality (r.hom.app N))
  rw [splitAction, assoc, h, ← assoc (adj.projectionMap _ _), ← assoc (R.obj N ◁ _),
    adj.homEquiv_projectionMap_unit, assoc]
  exact congrArg ((ρ_ (R.obj N)).hom ≫ ·) (adj.homEquiv_unit _ _ _).symm

/-- The unit acts by the unitor. -/
theorem splitAction_unit [R.Monoidal] [NatTrans.IsMonoidal r.hom] (M : C) :
    ε R ▷ S.obj M ≫ splitAction adj r (𝟙_ C) M ≫ S.map (λ_ M).hom = (λ_ (S.obj M)).hom := by
  have h := NatTrans.IsMonoidal.unit (τ := r.hom)
  simp only [comp_ε, id_ε, assoc] at h
  replace h : I.map (ε R) ≫ r.hom.app (𝟙_ C) = η I := by
    rw [← cancel_epi (ε I), h, Functor.Monoidal.ε_η]
  rw [splitAction, ← assoc, ← assoc, adj.projectionMap_naturality_left, assoc, assoc,
    ← S.map_comp, ← S.map_comp, ← assoc, ← comp_whiskerRight, h,
    ProperPushforward.projectionMap_leftUnitor]

variable [S.LaxMonoidal] [adj.IsMonoidal]

/-- The action through the lax structure of `S`. -/
theorem splitAction_eq (N M : C) :
    splitAction adj r N M = adj.homEquiv (R.obj N) N (r.hom.app N) ▷ S.obj M ≫ μ S N M := by
  have h := homEquiv_tensorHom (adj := adj) (A := N) (B := M) (r.hom.app N) (adj.counit.app M)
  rw [(adj.homEquiv_unit _ _ _).trans (adj.right_triangle_components M), tensorHom_id] at h
  rw [h, splitAction, Adjunction.projectionMap, ← adj.homEquiv_naturality_right, tensorHom_def',
    assoc]

/-- The action commutes with products on the right. -/
theorem splitAction_comp_μ (N M M' : C) :
    splitAction adj r N M ▷ S.obj M' ≫ μ S (N ⊗ M) M' ≫ S.map (α_ N M M').hom =
      (α_ _ _ _).hom ≫ R.obj N ◁ μ S M M' ≫ splitAction adj r N (M ⊗ M') := by
  rw [splitAction_eq, splitAction_eq, comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity,
    associator_naturality_left_assoc, whisker_exchange_assoc]

/-- Products with the images of `S` through the action. -/
theorem map_rightUnitor_comp_μ (N M : C) :
    (splitAction adj r N (𝟙_ C) ≫ S.map (ρ_ N).hom) ▷ S.obj M ≫ μ S N M =
      (α_ _ _ _).hom ≫ R.obj N ◁ (μ S (𝟙_ C) M ≫ S.map (λ_ M).hom) ≫ splitAction adj r N M := by
  rw [comp_whiskerRight_assoc, μ_natural_left, ← cancel_epi (α_ _ _ _).inv,
    Iso.inv_hom_id_assoc, ← triangle, S.map_comp, reassoc_of% splitAction_comp_μ adj r N (𝟙_ C) M,
    Iso.inv_hom_id_assoc, whiskerLeft_comp_assoc, splitAction_naturality_right]

/-- Two actions in a row are the action of the tensor product. -/
theorem splitAction_comp_splitAction [R.Monoidal] [NatTrans.IsMonoidal r.hom] (N N' M : C) :
    R.obj N ◁ splitAction adj r N' M ≫ splitAction adj r N (N' ⊗ M) =
      (α_ _ _ _).inv ≫ μ R N N' ▷ S.obj M ≫ splitAction adj r (N ⊗ N') M ≫
        S.map (α_ N N' M).hom := by
  have h : μ R N N' ≫ adj.homEquiv (R.obj (N ⊗ N')) (N ⊗ N') (r.hom.app (N ⊗ N')) =
      (adj.homEquiv (R.obj N) N (r.hom.app N) ⊗ₘ
        adj.homEquiv (R.obj N') N' (r.hom.app N')) ≫ μ S N N' := by
    have h := NatTrans.IsMonoidal.tensor (τ := r.hom) N N'
    simp only [comp_μ, id_μ, assoc] at h
    refine (adj.homEquiv_naturality_left _ _).symm.trans
      (.trans ?_ (homEquiv_tensorHom (adj := adj) (A := N) (B := N') _ _).symm)
    congr 1
    rw [← cancel_epi (μ I (R.obj N) (R.obj N')), h]
    simp
  rw [splitAction_eq, splitAction_eq, splitAction_eq, assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity, tensorHom_def',
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_naturality_middle_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp_assoc]

end Action

section Derivation

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} {adj : I ⊣ S} (T : UnitTriangle adj)
  {R : C ⥤ D} (r : R ⋙ I ≅ 𝟭 C) [∀ B A, IsIso (adj.projectionMap B A)]

/-- The connecting map with coefficients in an object `N`, which `R` lifts. -/
def splitBoundary (N : C) : S.obj N ⟶ S.obj (N ⊗ T.degree) :=
  S.map (ρ_ N).inv ≫ inv (splitAction adj r N (𝟙_ C)) ≫ R.obj N ◁ T.boundary ≫
    splitAction adj r N T.degree

/-- The defining property of the connecting map with coefficients. -/
theorem splitAction_splitBoundary (N : C) :
    splitAction adj r N (𝟙_ C) ≫ S.map (ρ_ N).hom ≫ T.splitBoundary r N =
      R.obj N ◁ T.boundary ≫ splitAction adj r N T.degree := by
  rw [splitBoundary, ← S.map_comp_assoc, Iso.hom_inv_id, S.map_id, id_comp, IsIso.hom_inv_id_assoc]

/-- The connecting map is natural in the coefficients. -/
theorem splitBoundary_naturality {N N' : C} (f : N ⟶ N') :
    S.map f ≫ T.splitBoundary r N' = T.splitBoundary r N ≫ S.map (f ▷ T.degree) := by
  rw [← cancel_epi (S.map (ρ_ N).hom), ← cancel_epi (splitAction adj r N (𝟙_ C)),
    ← S.map_comp_assoc, ← rightUnitor_naturality, S.map_comp, assoc,
    ← reassoc_of% splitAction_naturality_left adj r f, splitAction_splitBoundary,
    reassoc_of% (T.splitAction_splitBoundary r N), ← splitAction_naturality_left,
    whisker_exchange_assoc]

/-- **The derivation of a split thickening.** -/
def derivation : I ⟶ I ⋙ tensorRight T.degree where
  app P := (adj.homEquiv P (I.obj P ⊗ T.degree)).symm
    (adj.unit.app P ≫ T.splitBoundary r (I.obj P))
  naturality P Q f := by
    have h := adj.unit.naturality f
    simp only [Functor.id_map, Functor.comp_map] at h
    refine (adj.homEquiv_naturality_left_symm f _).symm.trans
      (.trans ?_ (adj.homEquiv_naturality_right_symm _ (I.map f ▷ T.degree)))
    rw [assoc, ← splitBoundary_naturality, ← assoc, h, assoc]
    rfl

/-- The transpose of the derivation. -/
theorem homEquiv_derivation_app (P : D) :
    adj.homEquiv P (I.obj P ⊗ T.degree) ((T.derivation r).app P) =
      adj.unit.app P ≫ T.splitBoundary r (I.obj P) :=
  (adj.homEquiv P (I.obj P ⊗ T.degree)).apply_symm_apply _

/-- Transposes followed by the connecting map with coefficients. -/
theorem homEquiv_derivation_comp (P : D) {N : C} (t : I.obj P ⟶ N) :
    adj.homEquiv P (N ⊗ T.degree) ((T.derivation r).app P ≫ t ▷ T.degree) =
      adj.homEquiv P N t ≫ T.splitBoundary r N := by
  refine (adj.homEquiv_naturality_right _ _).trans
    ((congrArg (· ≫ S.map (t ▷ T.degree)) (T.homEquiv_derivation_app r P)).trans ?_)
  rw [assoc, ← splitBoundary_naturality, adj.homEquiv_unit, assoc]

/-- Objects lifted by `R` have derivation zero. -/
theorem derivation_app_obj [Preadditive C] [MonoidalPreadditive D] [I.Additive] (N : C) :
    (T.derivation r).app (R.obj N) = 0 := by
  have := adj.right_adjoint_additive
  have h := (Iso.inv_comp_eq _).2 (homEquiv_splitAction_unit adj r N)
  refine (cancel_mono (r.hom.app N ▷ T.degree)).1 ((adj.homEquiv (R.obj N) (N ⊗ T.degree)).injective
    ((T.homEquiv_derivation_comp r (R.obj N) (r.hom.app N)).trans
      ((congrArg (· ≫ T.splitBoundary r N) h.symm).trans ?_)))
  rw [assoc, assoc, assoc, splitAction_splitBoundary, ← whiskerLeft_comp_assoc, unit_boundary,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, zero_comp, adj.homEquiv_unit,
    S.map_zero, comp_zero]

variable [R.Monoidal] [NatTrans.IsMonoidal r.hom]

/-- The connecting map with coefficients in the unit. -/
theorem splitBoundary_unit :
    T.splitBoundary r (𝟙_ C) ≫ S.map (λ_ T.degree).hom = T.boundary := by
  rw [← cancel_epi (λ_ (S.obj (𝟙_ C))).hom, ← splitAction_unit adj r (𝟙_ C), assoc, assoc,
    unitors_equal, reassoc_of% (T.splitAction_splitBoundary r (𝟙_ C)), ← whisker_exchange_assoc,
    splitAction_unit, ← unitors_equal, splitAction_unit, leftUnitor_naturality]

/-- Transposes followed by the connecting map. -/
theorem homEquiv_comp_boundary (P : D) (t : I.obj P ⟶ 𝟙_ C) :
    adj.homEquiv _ _ t ≫ T.boundary =
      adj.homEquiv _ _ ((T.derivation r).app P ≫ t ▷ T.degree ≫ (λ_ T.degree).hom) := by
  rw [← assoc, adj.homEquiv_naturality_right, homEquiv_derivation_comp, assoc,
    splitBoundary_unit]

end Derivation

section Leibniz

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D} [S.LaxMonoidal] {adj : I ⊣ S} {R : C ⥤ D} (r : R ⋙ I ≅ 𝟭 C)

section Monoidal

variable [I.Monoidal] [adj.IsMonoidal] {T : UnitTriangle adj}
  [∀ B A, IsIso (adj.projectionMap B A)]

/-- The connecting map with coefficients is linear over objects lifted by `R`. -/
theorem splitAction_comp_splitBoundary [R.Monoidal] [NatTrans.IsMonoidal r.hom] (N N' : C) :
    splitAction adj r N N' ≫ T.splitBoundary r (N ⊗ N') =
      R.obj N ◁ T.splitBoundary r N' ≫ splitAction adj r N (N' ⊗ T.degree) ≫
        S.map (α_ N N' T.degree).inv := by
  rw [← cancel_epi (R.obj N ◁ (splitAction adj r N' (𝟙_ C) ≫ S.map (ρ_ N').hom)),
    ← whiskerLeft_comp_assoc, assoc, splitAction_splitBoundary, whiskerLeft_comp_assoc,
    whiskerLeft_comp_assoc, reassoc_of% splitAction_comp_splitAction,
    reassoc_of% splitAction_naturality_right adj r N (ρ_ N').hom,
    reassoc_of% splitAction_comp_splitAction, ← S.map_comp_assoc, ← rightUnitor_tensor_hom,
    splitAction_splitBoundary, ← S.map_comp, Iso.hom_inv_id, S.map_id, comp_id,
    ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

variable [MonoidalPreadditive D] (hT : T.IsDerivation)

include hT in
/-- The Leibniz rule for products with `S 𝟙` on the right. -/
theorem IsDerivation.μ_splitBoundary_right (N : C) :
    μ S N (𝟙_ C) ≫ S.map (ρ_ N).hom ≫ T.splitBoundary r N =
      T.splitBoundary r N ▷ S.obj (𝟙_ C) ≫ μ S (N ⊗ T.degree) (𝟙_ C) ≫
          S.map (ρ_ (N ⊗ T.degree)).hom +
        S.obj N ◁ T.boundary ≫ μ S N T.degree := by
  rw [← cancel_epi ((splitAction adj r N (𝟙_ C) ≫ S.map (ρ_ N).hom) ▷ S.obj (𝟙_ C)),
    reassoc_of% map_rightUnitor_comp_μ, splitAction_splitBoundary, ← whiskerLeft_comp_assoc,
    assoc, hT, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add]
  congr 1
  · rw [← comp_whiskerRight_assoc, assoc, splitAction_splitBoundary, comp_whiskerRight_assoc,
      rightUnitor_tensor_hom, S.map_comp, reassoc_of% splitAction_comp_μ,
      ← splitAction_naturality_right, associator_naturality_middle_assoc]
    simp only [whiskerLeft_comp, assoc]
  · rw [← whisker_exchange_assoc, map_rightUnitor_comp_μ, associator_naturality_right_assoc,
      whiskerLeft_comp_assoc]

end Monoidal

variable [SymmetricCategory C] [SymmetricCategory D] [MonoidalPreadditive D] [I.Braided]
  [adj.IsMonoidal] {T : UnitTriangle adj} [∀ B A, IsIso (adj.projectionMap B A)]
  (hT : T.IsDerivation)

include hT

/-- The Leibniz rule for products with `S 𝟙` on the left. -/
theorem IsDerivation.μ_splitBoundary_left (N : C) :
    μ S (𝟙_ C) N ≫ S.map (λ_ N).hom ≫ T.splitBoundary r N =
      S.obj (𝟙_ C) ◁ T.splitBoundary r N ≫ μ S (𝟙_ C) (N ⊗ T.degree) ≫
          S.map (λ_ (N ⊗ T.degree)).hom +
        T.boundary ▷ S.obj N ≫ μ S T.degree N ≫ S.map (β_ _ _).hom := by
  rw [← braiding_rightUnitor, S.map_comp, assoc, reassoc_of% adj.μ_comp_map_braiding,
    hT.μ_splitBoundary_right, Preadditive.comp_add, adj.μ_comp_map_braiding,
    ← braiding_rightUnitor, S.map_comp, reassoc_of% adj.μ_comp_map_braiding,
    BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc]

variable [R.Monoidal] [NatTrans.IsMonoidal r.hom]

/-- The Leibniz rule for the connecting map with coefficients. -/
theorem IsDerivation.μ_splitBoundary (N N' : C) :
    μ S N N' ≫ T.splitBoundary r (N ⊗ N') =
      S.obj N ◁ T.splitBoundary r N' ≫ μ S N (N' ⊗ T.degree) ≫ S.map (α_ _ _ _).inv +
        T.splitBoundary r N ▷ S.obj N' ≫ μ S (N ⊗ T.degree) N' ≫
          S.map ((α_ _ _ _).hom ≫ N ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv) := by
  rw [← cancel_epi ((splitAction adj r N (𝟙_ C) ≫ S.map (ρ_ N).hom) ▷ S.obj N'),
    reassoc_of% map_rightUnitor_comp_μ, splitAction_comp_splitBoundary, ← whiskerLeft_comp_assoc,
    assoc, hT.μ_splitBoundary_left, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add]
  congr 1
  · rw [← whisker_exchange_assoc, reassoc_of% map_rightUnitor_comp_μ,
      associator_naturality_right_assoc, whiskerLeft_comp_assoc]
  · rw [← comp_whiskerRight_assoc, assoc, splitAction_splitBoundary, comp_whiskerRight_assoc,
      S.map_comp, S.map_comp, reassoc_of% splitAction_comp_μ,
      ← reassoc_of% splitAction_naturality_right, associator_naturality_middle_assoc]
    simp only [whiskerLeft_comp, assoc]

/-- **The Leibniz rule.** -/
theorem IsDerivation.derivation_tensor [Preadditive C] [I.Additive] (P Q : D) :
    μ I P Q ≫ (T.derivation r).app (P ⊗ Q) =
      (I.obj P ◁ (T.derivation r).app Q ≫ (α_ _ _ _).inv +
        (T.derivation r).app P ▷ I.obj Q ≫ (α_ _ _ _).hom ≫ I.obj P ◁ (β_ _ _).hom ≫
          (α_ _ _ _).inv) ≫ μ I P Q ▷ T.degree := by
  have := adj.right_adjoint_additive
  let u (P : D) : P ⟶ S.obj (I.obj P) := adj.homEquiv P (I.obj P) (𝟙 _)
  have h₁ (P : D) : u P ≫ T.splitBoundary r (I.obj P) =
      adj.homEquiv P (I.obj P ⊗ T.degree) ((T.derivation r).app P) :=
    (congrArg (· ≫ _) (adj.homEquiv_id P)).trans (T.homEquiv_derivation_app r P).symm
  have h₂ : (u P ⊗ₘ u Q) ≫ μ S _ _ =
      adj.homEquiv (P ⊗ Q) (I.obj P ⊗ I.obj Q) (δ I P Q) := by
    simpa only [id_tensorHom_id, comp_id] using
      homEquiv_tensorHom (adj := adj) (𝟙 (I.obj P)) (𝟙 (I.obj Q))
  have h₃ : (u P ⊗ₘ u Q) ≫ S.obj (I.obj P) ◁ T.splitBoundary r (I.obj Q) ≫
      μ S (I.obj P) (I.obj Q ⊗ T.degree) =
        adj.homEquiv (P ⊗ Q) (I.obj P ⊗ I.obj Q ⊗ T.degree)
          (δ I P Q ≫ I.obj P ◁ (T.derivation r).app Q) := by
    rw [← assoc, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id, h₁, ← id_tensorHom]
    exact homEquiv_tensorHom (adj := adj) (𝟙 (I.obj P)) ((T.derivation r).app Q)
  have h₄ : (u P ⊗ₘ u Q) ≫ T.splitBoundary r (I.obj P) ▷ S.obj (I.obj Q) ≫
      μ S (I.obj P ⊗ T.degree) (I.obj Q) =
        adj.homEquiv (P ⊗ Q) ((I.obj P ⊗ T.degree) ⊗ I.obj Q)
          (δ I P Q ≫ (T.derivation r).app P ▷ I.obj Q) := by
    rw [← assoc, ← tensorHom_id, tensorHom_comp_tensorHom, comp_id, h₁, ← tensorHom_id]
    exact homEquiv_tensorHom (adj := adj) ((T.derivation r).app P) (𝟙 (I.obj Q))
  have h : adj.homEquiv (P ⊗ Q) ((I.obj P ⊗ I.obj Q) ⊗ T.degree)
      ((T.derivation r).app (P ⊗ Q) ≫ δ I P Q ▷ T.degree) =
        adj.homEquiv (P ⊗ Q) ((I.obj P ⊗ I.obj Q) ⊗ T.degree)
          (δ I P Q ≫ (I.obj P ◁ (T.derivation r).app Q ≫ (α_ _ _ _).inv +
            (T.derivation r).app P ▷ I.obj Q ≫ (α_ _ _ _).hom ≫ I.obj P ◁ (β_ _ _).hom ≫
              (α_ _ _ _).inv)) := by
    rw [homEquiv_derivation_comp, ← h₂, assoc, hT.μ_splitBoundary r, Preadditive.comp_add,
      reassoc_of% h₃, reassoc_of% h₄, ← adj.homEquiv_naturality_right,
      ← adj.homEquiv_naturality_right]
    simp only [adj.homEquiv_unit, ← Preadditive.comp_add, ← S.map_add, assoc]
  rw [← cancel_mono (δ I P Q ▷ T.degree), assoc, (adj.homEquiv _ _).injective h, assoc,
    ← comp_whiskerRight]
  simp

end Leibniz

section BaseChange

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} {adj : I ⊣ S} {R : C ⥤ D} (r : R ⋙ I ≅ 𝟭 C)
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
  {I' : D' ⥤ C'} [I'.Monoidal] {S' : C' ⥤ D'} {adj' : I' ⊣ S'} {R' : C' ⥤ D'}
  (r' : R' ⋙ I' ≅ 𝟭 C') {F : D ⥤ D'} [F.Monoidal] {G : C ⥤ C'} [G.Monoidal]
  {c : F ⋙ I' ≅ I ⋙ G} [NatTrans.IsMonoidal c.hom] (φ : R ⋙ F ≅ G ⋙ R')
  (hφ : ∀ N, I'.map (φ.hom.app N) ≫ r'.hom.app (G.obj N) =
    c.hom.app (R.obj N) ≫ G.map (r.hom.app N))

include hφ in
/-- The action commutes with base change. -/
theorem map_splitAction (N M : C) :
    F.map (splitAction adj r N M) ≫ adj.exchangeMap adj' c.hom (N ⊗ M) ≫ S'.map (δ G N M) =
      δ F (R.obj N) (S.obj M) ≫ F.obj (R.obj N) ◁ adj.exchangeMap adj' c.hom M ≫
        φ.hom.app N ▷ S'.obj (G.obj M) ≫ splitAction adj' r' (G.obj N) (G.obj M) := by
  have hδ : G.map (r.hom.app N ▷ M) ≫ δ G N M =
      δ G (I.obj (R.obj N)) M ≫ G.map (r.hom.app N) ▷ G.obj M :=
    (δ_natural_left G (r.hom.app N) M).symm
  have hr : I'.map (φ.hom.app N) ▷ G.obj M ≫ r'.hom.app (G.obj N) ▷ G.obj M =
      c.hom.app (R.obj N) ▷ G.obj M ≫ G.map (r.hom.app N) ▷ G.obj M := by
    rw [← comp_whiskerRight, hφ, comp_whiskerRight]
  rw [splitAction, splitAction, F.map_comp, assoc,
    reassoc_of% adj.exchangeMap_naturality adj' c.hom (r.hom.app N ▷ M), ← S'.map_comp, hδ,
    S'.map_comp, reassoc_of% adj.map_projectionMap_exchangeMap adj' c.hom (R.obj N) M,
    reassoc_of% adj'.projectionMap_naturality_left (φ.hom.app N) (G.obj M), ← S'.map_comp,
    ← S'.map_comp, hr]

variable [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {T : UnitTriangle adj} [∀ B A, IsIso (adj.projectionMap B A)]
  [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D'] {T' : UnitTriangle adj'} [∀ B A, IsIso (adj'.projectionMap B A)]
  {l : G.obj T.degree ⟶ T'.degree} (h : T.IsBaseChange T' c l)

include h hφ

/-- The connecting map with coefficients commutes with base change. -/
theorem IsBaseChange.exchangeMap_splitBoundary (N : C) :
    adj.exchangeMap adj' c.hom N ≫ T'.splitBoundary r' (G.obj N) =
      F.map (T.splitBoundary r N) ≫ adj.exchangeMap adj' c.hom (N ⊗ T.degree) ≫
        S'.map (δ G N T.degree ≫ G.obj N ◁ l) := by
  have hρ : G.map (ρ_ N).hom = δ G N (𝟙_ C) ≫ G.obj N ◁ η G ≫ (ρ_ (G.obj N)).hom :=
    (right_unitality_hom G N).symm
  rw [← cancel_epi (F.map (splitAction adj r N (𝟙_ C) ≫ S.map (ρ_ N).hom)), ← F.map_comp_assoc,
    assoc, splitAction_splitBoundary, F.map_comp, F.map_comp, assoc, assoc,
    reassoc_of% adj.exchangeMap_naturality adj' c.hom (ρ_ N).hom, hρ, S'.map_comp, S'.map_comp,
    S'.map_comp, assoc, assoc, reassoc_of% map_splitAction r r' φ hφ N (𝟙_ C),
    reassoc_of% map_splitAction r r' φ hφ N T.degree,
    ← reassoc_of% splitAction_naturality_right adj' r' (G.obj N) (η G),
    ← splitAction_naturality_right, splitAction_splitBoundary, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← δ_natural_right_assoc]
  simp only [← whiskerLeft_comp_assoc]
  rw [h]

/-- **Derivations change base.** -/
theorem IsBaseChange.derivation_app (P : D) :
    (T'.derivation r').app (F.obj P) ≫ c.hom.app P ▷ T'.degree =
      c.hom.app P ≫ G.map ((T.derivation r).app P) ≫ δ G (I.obj P) T.degree ≫
        G.obj (I.obj P) ◁ l := by
  have h₁ : adj'.homEquiv (F.obj P) (G.obj (I.obj P)) (c.hom.app P) =
      F.map (adj.homEquiv P (I.obj P) (𝟙 _)) ≫ adj.exchangeMap adj' c.hom (I.obj P) := by
    rw [map_homEquiv_exchangeMap, G.map_id]
    exact congrArg _ (comp_id _).symm
  have h₂ : F.map (adj.homEquiv P (I.obj P) (𝟙 _)) ≫ F.map (T.splitBoundary r (I.obj P)) ≫
      adj.exchangeMap adj' c.hom (I.obj P ⊗ T.degree) =
        adj'.homEquiv (F.obj P) (G.obj (I.obj P ⊗ T.degree))
          (c.hom.app P ≫ G.map ((T.derivation r).app P)) := by
    rw [← F.map_comp_assoc, adj.homEquiv_id]
    exact (congrArg (F.map · ≫ _) (T.homEquiv_derivation_app r P).symm).trans
      (map_homEquiv_exchangeMap adj adj' c.hom _)
  refine (adj'.homEquiv _ _).injective ((T'.homEquiv_derivation_comp r' (F.obj P)
    (c.hom.app P)).trans ((congrArg (· ≫ T'.splitBoundary r' (G.obj (I.obj P))) h₁).trans ?_))
  rw [assoc, h.exchangeMap_splitBoundary r r' φ hφ, reassoc_of% h₂,
    ← adj'.homEquiv_naturality_right]
  simp only [assoc]
  rfl

end BaseChange

end LanglandsSpectral.RankOne.UnitTriangle

end
