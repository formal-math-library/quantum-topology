import Canon.Lemmas.GeometricCanonicalBasis.ProjectionArrow

/-!
# Sums of shifts of the unit

The finite direct sums of shifts of the unit, and their direct summands, are K-flat. They are
bounded above, and monoidal functors preserve them. The arrow of the projection formula is universal
for them.
-/

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {R : CochainComplex C ℤ}
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [MonoidalCategory C']

/-- A complex is a summand of a finite direct sum of shifts of the unit. -/
def IsUnitSummand (R : CochainComplex C ℤ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℤ) (π : ∀ a, R ⟶ (tensorUnit C (up ℤ))⟦n a⟧)
    (j : ∀ a, (tensorUnit C (up ℤ))⟦n a⟧ ⟶ R), ∑ a, π a ≫ j a = 𝟙 R

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- A finite direct sum of shifts of the unit satisfies `IsUnitSummand`. -/
theorem isUnitSummand_biproduct {m : ℕ} (n : Fin m → ℤ) :
    IsUnitSummand (⨁ fun a ↦ (tensorUnit C (up ℤ))⟦n a⟧) :=
  ⟨m, n, biproduct.π _, biproduct.ι _, biproduct.total⟩

/-- A shift of the unit satisfies `IsUnitSummand`. -/
theorem isUnitSummand_shift (n : ℤ) : IsUnitSummand ((tensorUnit C (up ℤ))⟦n⟧) :=
  ⟨1, fun _ ↦ n, fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, by simp⟩

/-- The summands of finite direct sums of shifts of the unit are bounded above. -/
theorem IsUnitSummand.exists_isStrictlyLE (h : IsUnitSummand R) : ∃ n : ℤ, R.IsStrictlyLE n := by
  obtain ⟨m, n, π, j, h⟩ := h
  obtain ⟨b, hb⟩ := (Set.finite_range fun a ↦ -n a).bddAbove
  refine ⟨b, (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦ (IsZero.iff_id_eq_zero _).2 ?_⟩
  refine (congrArg (eval C (up ℤ) i).map h).symm.trans (((eval C (up ℤ) i).map_sum _ _).trans
    (Finset.sum_eq_zero fun a _ ↦ ?_))
  have h₁ : IsZero (((tensorUnit C (up ℤ))⟦n a⟧).X i) :=
    isZero_single_obj_X (up ℤ) 0 (𝟙_ C) (i + n a) (by have := hb ⟨a, rfl⟩; lia)
  exact (congrArg (· ≫ (j a).f i) (h₁.eq_zero_of_tgt ((π a).f i))).trans zero_comp

section Map

variable (G : C ⥤ C') [G.Additive] [G.Monoidal]

/-- A monoidal functor preserves the shifts of the unit. -/
def mapUnitShiftIso (n : ℤ) :
    (G.mapHomologicalComplex (up ℤ)).obj ((tensorUnit C (up ℤ))⟦n⟧) ≅ (tensorUnit C' (up ℤ))⟦n⟧ :=
  ((G.mapHomologicalComplex (up ℤ)).commShiftIso n).app _ ≪≫
    (shiftFunctor (CochainComplex C' ℤ) n).mapIso ((singleMapHomologicalComplex G (up ℤ) 0).app _ ≪≫
      (single C' (up ℤ) 0).mapIso (Functor.Monoidal.εIso G).symm)

/-- A monoidal functor preserves the summands of finite direct sums of shifts of the unit. -/
theorem IsUnitSummand.map (h : IsUnitSummand R) :
    IsUnitSummand ((G.mapHomologicalComplex (up ℤ)).obj R) := by
  obtain ⟨m, n, π, j, h⟩ := h
  refine ⟨m, n, fun a ↦ (G.mapHomologicalComplex (up ℤ)).map (π a) ≫ (mapUnitShiftIso G (n a)).hom,
    fun a ↦ (mapUnitShiftIso G (n a)).inv ≫ (G.mapHomologicalComplex (up ℤ)).map (j a), ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_sum, h,
    CategoryTheory.Functor.map_id]

end Map

variable [MonoidalPreadditive C] [HasCountableCoproducts C] [MonoidalPreadditive C']
  [HasCountableCoproducts C']

/-- The summands of finite direct sums of K-flat complexes are K-flat. -/
theorem isKFlat_of_sum {ι : Type*} [Fintype ι] {K : ι → CochainComplex C ℤ}
    (hK : ∀ a, (K a).IsKFlat) (π : ∀ a, R ⟶ K a) (j : ∀ a, K a ⟶ R)
    (h : ∑ a, π a ≫ j a = 𝟙 R) : R.IsKFlat := by
  intro L _ hL n
  let F := (curriedTensor C).map₂CochainComplex.flip.obj L ⋙ homologyFunctor C (up ℤ) n
  have h₁ : 𝟙 (F.obj R) = ∑ a, F.map (π a) ≫ F.map (j a) := by
    simp only [← F.map_comp, ← F.map_sum, h, F.map_id]
  refine (exactAt_iff_isZero_homology _ _).2 ((IsZero.iff_id_eq_zero _).2 (h₁.trans ?_))
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have h₂ : IsZero (F.obj (K a)) := (exactAt_iff_isZero_homology _ _).1 (hK a L hL n)
  rw [h₂.eq_zero_of_tgt (F.map (π a)), zero_comp]

/-- The summands of finite direct sums of shifts of the unit are K-flat. -/
theorem IsUnitSummand.isKFlat (h : IsUnitSummand R) : R.IsKFlat := by
  obtain ⟨m, n, π, j, h⟩ := h
  exact isKFlat_of_sum (fun a ↦ isKFlat_shift (isKFlat_tensorUnit C) (n a)) π j h

variable [BraidedCategory C] [HasDerivedCategory.{w} C] [BraidedCategory C']
  [HasDerivedCategory.{w'} C'] {G : C ⥤ C'} [G.Additive] [G.Monoidal]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) G] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {A : DerivedCategory C}
  {ε : G.mapDerivedCategory.obj A ⟶ DerivedCategory.Q.obj (tensorUnit C' (up ℤ))}
  {S : ObjectProperty (DerivedCategory C)}

/-- The arrow of the projection formula is universal for sums of shifts of the unit. -/
theorem IsUnitSummand.isUniversalFor (h : IsUnitSummand R) (hR : R.IsKFlat)
    (hR' : CochainComplex.IsKFlat ((G.mapHomologicalComplex (up ℤ)).obj R))
    (hS : ∀ (N : DerivedCategory C) (n : ℤ), S N → S (N⟦n⟧))
    (hε : IsUniversalFor G.mapDerivedCategory S ε) :
    IsUniversalFor G.mapDerivedCategory S (projectionArrow hR G hR' ε) := by
  obtain ⟨m, n, π, j, h⟩ := h
  refine isUniversalFor_of_sum hR G hR'
    (fun a ↦ isKFlat_shift (isKFlat_tensorUnit C) (n a))
    (fun a ↦ ((isUnitSummand_shift (n a)).map G).isKFlat) π j h fun a ↦ ?_
  let e := derivedTensorIsoShift (isKFlat_shift (isKFlat_tensorUnit C) (n a)) (n a) (Iso.refl _)
  have := Functor.isEquivalence_of_iso e.symm
  have := Functor.isEquivalence_of_iso (derivedTensorIsoShift
    ((isUnitSummand_shift (n a)).map G).isKFlat (n a) (mapUnitShiftIso G (n a))).symm
  exact isUniversalFor_projectionArrow _ G _ (fun N hN ↦ ⟨N⟦-n a⟧, hS N _ hN,
    ⟨e.app _ ≪≫ shiftNegShift N (n a)⟩⟩) hε

end ComparisonTheorems.GeometricCanonicalBasis
