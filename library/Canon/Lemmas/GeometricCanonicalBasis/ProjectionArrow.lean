import Canon.Lemmas.GeometricCanonicalBasis.TensorUnit

/-!
# The arrow of the projection formula

Let `G` be an exact monoidal functor, `Q` a K-flat complex and `ε` a morphism from `G A` to the
unit. It induces a morphism `G (A ⊗ Q) ⟶ G Q`, which is natural in `Q`. If `ε` is universal and `Q`
is a finite direct sum of shifts of the unit, then this morphism is universal too.

## Main definitions and results

* `IsUniversalFor`: morphisms from values of a functor which are universal for some objects.
* `projectionArrow`, `projectionArrow_naturality`: the morphism `G (A ⊗ Q) ⟶ G Q`.
* `isUniversalFor_projectionArrow`, `isUniversalFor_of_sum`: universality.
-/

universe w v u w' v' u'

open CategoryTheory Limits MonoidalCategory HomologicalComplex ComplexShape

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A morphism `L M ⟶ K` is universal for a class of objects if for every `N` in this class every
morphism `L N ⟶ K` is induced by exactly one morphism `N ⟶ M`. -/
def IsUniversalFor {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B) (S : ObjectProperty A)
    {M : A} {K : B} (v : L.obj M ⟶ K) : Prop :=
  ∀ ⦃N : A⦄, S N → Function.Bijective fun g : N ⟶ M ↦ L.map g ≫ v

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C] [BraidedCategory C] [HasDerivedCategory.{w} C]
  {P Q : CochainComplex C ℤ} {hP : P.IsKFlat} (hQ : Q.IsKFlat)
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [MonoidalCategory C'] [MonoidalPreadditive C']
  [HasCountableCoproducts C'] [BraidedCategory C'] [HasDerivedCategory.{w'} C'] (G : C ⥤ C')
  [G.Additive] [G.Monoidal] [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (hQ' : CochainComplex.IsKFlat ((G.mapHomologicalComplex (up ℤ)).obj Q))

/-- The morphism `G (A ⊗ Q) ⟶ G Q` given by a morphism from `G A` to the unit. -/
def projectionArrow {A : DerivedCategory C}
    (ε : G.mapDerivedCategory.obj A ⟶ DerivedCategory.Q.obj (tensorUnit C' (up ℤ))) :
    G.mapDerivedCategory.obj ((derivedTensor hQ).obj A) ⟶
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (up ℤ)).obj Q) :=
  (derivedTensorExchange hQ G hQ').hom.app A ≫ (derivedTensor hQ').map ε ≫
    (derivedTensorUnitIso hQ').hom

variable {A N : DerivedCategory C}
  (ε : G.mapDerivedCategory.obj A ⟶ DerivedCategory.Q.obj (tensorUnit C' (up ℤ)))

/-- The arrow of the projection formula is natural in the object `A`. -/
theorem map_map_projectionArrow (g : N ⟶ A) :
    G.mapDerivedCategory.map ((derivedTensor hQ).map g) ≫ projectionArrow hQ G hQ' ε =
      projectionArrow hQ G hQ' (G.mapDerivedCategory.map g ≫ ε) := by
  have h := (derivedTensorExchange hQ G hQ').hom.naturality g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  exact ((derivedTensor hQ').map_comp_assoc _ _ _).symm

/-- The arrow of the projection formula is natural in the K-flat complex. -/
theorem projectionArrow_naturality {hP' : CochainComplex.IsKFlat
    ((G.mapHomologicalComplex (up ℤ)).obj P)} (φ : P ⟶ Q) :
    G.mapDerivedCategory.map ((derivedTensorMap φ).app A) ≫ projectionArrow hQ G hQ' ε =
      projectionArrow hP G hP' ε ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (up ℤ)).map φ) := by
  have h₁ := derivedTensorExchange_naturality (G := G) (hP := hP) (hQ := hQ) (hQ' := hQ')
    (hP' := hP') φ A
  have h₂ := (derivedTensorMap ((G.mapHomologicalComplex (up ℤ)).map φ) :
    derivedTensor hP' ⟶ derivedTensor hQ').naturality ε
  have h₃ := derivedTensorUnitIso_naturality (hP := hP') (hQ := hQ')
    ((G.mapHomologicalComplex (up ℤ)).map φ)
  rw [projectionArrow, reassoc_of% h₁, ← reassoc_of% h₂, h₃, projectionArrow]
  simp

/-- If the tensor product with `G Q` is an equivalence, every morphism `G (A ⊗ Q) ⟶ G Q` comes from
exactly one morphism from `G A` to the unit. -/
theorem bijective_projectionArrow [(derivedTensor hQ').IsEquivalence] :
    Function.Bijective (projectionArrow hQ G hQ' (A := A)) := by
  refine ⟨fun x y h ↦ (derivedTensor hQ').map_injective ((cancel_mono _).1 ((cancel_epi _).1 h)),
    fun y ↦ ⟨(derivedTensor hQ').preimage (((derivedTensorExchange hQ G hQ').inv.app A ≫ y) ≫
      (derivedTensorUnitIso hQ').inv), ?_⟩⟩
  rw [projectionArrow, Functor.map_preimage, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)

variable {ε}

/-- The arrow of the projection formula is universal if the tensor products with `Q` and `G Q` are
equivalences. -/
theorem isUniversalFor_projectionArrow [(derivedTensor hQ).IsEquivalence]
    [(derivedTensor hQ').IsEquivalence] {S : ObjectProperty (DerivedCategory C)}
    (hS : ∀ N, S N → ∃ N', S N' ∧ Nonempty ((derivedTensor hQ).obj N' ≅ N))
    (hε : IsUniversalFor G.mapDerivedCategory S ε) :
    IsUniversalFor G.mapDerivedCategory S (projectionArrow hQ G hQ' ε) := by
  intro N hN
  obtain ⟨N', hN', ⟨e⟩⟩ := hS N hN
  have h₁ : Function.Bijective fun g : N' ⟶ A ↦ e.inv ≫ (derivedTensor hQ).map g :=
    ((Iso.homFromEquiv e).bijective).comp ⟨(derivedTensor hQ).map_injective,
      (derivedTensor hQ).map_surjective⟩
  have h₂ : Function.Bijective fun x : G.mapDerivedCategory.obj N' ⟶ _ ↦
      G.mapDerivedCategory.map e.inv ≫ projectionArrow hQ G hQ' x :=
    ((Iso.homFromEquiv (G.mapDerivedCategory.mapIso e)).bijective).comp
      (bijective_projectionArrow hQ G hQ')
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  convert h₂.comp (hε hN') using 1
  funext g
  simp only [Function.comp_apply, Functor.map_comp, Category.assoc, map_map_projectionArrow]

/-- The map of derived tensor products induced by a finite sum. -/
theorem derivedTensorMap_sum {ι : Type*} [Fintype ι] (φ : ι → (P ⟶ Q)) :
    (derivedTensorMap (∑ i, φ i) : derivedTensor hP ⟶ derivedTensor hQ) =
      ∑ i, derivedTensorMap (φ i) :=
  map_sum (AddMonoidHom.mk' (fun φ : P ⟶ Q ↦ (derivedTensorMap φ : derivedTensor hP ⟶
    derivedTensor hQ)) derivedTensorMap_add) _ _

/-- The arrow of the projection formula is universal for a finite direct sum of K-flat complexes if
it is so for the summands. -/
theorem isUniversalFor_of_sum {ι : Type*} [Fintype ι] {R : ι → CochainComplex C ℤ}
    (hR : ∀ i, (R i).IsKFlat)
    (hR' : ∀ i, CochainComplex.IsKFlat ((G.mapHomologicalComplex (up ℤ)).obj (R i)))
    {S : ObjectProperty (DerivedCategory C)} (π : ∀ i, Q ⟶ R i) (j : ∀ i, R i ⟶ Q)
    (hπ : ∑ i, π i ≫ j i = 𝟙 Q)
    (h : ∀ i, IsUniversalFor G.mapDerivedCategory S (projectionArrow (hR i) G (hR' i) ε)) :
    IsUniversalFor G.mapDerivedCategory S (projectionArrow hQ G hQ' ε) := by
  intro N hN
  have h₁ : ∑ i, (derivedTensorMap (π i) : _ ⟶ derivedTensor (hR i)).app A ≫
      (derivedTensorMap (j i) : _ ⟶ derivedTensor hQ).app A = 𝟙 _ := by
    have h := congr_app (derivedTensorMap_sum (hP := hQ) hQ fun i ↦ π i ≫ j i) A
    rw [hπ, derivedTensorMap_id, NatTrans.app_sum] at h
    simpa only [derivedTensorMap_comp (hQ := hR _), NatTrans.comp_app, NatTrans.id_app] using h.symm
  have h₂ : ∑ i, DerivedCategory.Q.map ((G.mapHomologicalComplex (up ℤ)).map (π i)) ≫
      DerivedCategory.Q.map ((G.mapHomologicalComplex (up ℤ)).map (j i)) = 𝟙 _ := by
    simp only [← Functor.map_comp, ← Functor.map_sum, hπ, CategoryTheory.Functor.map_id]
  have h₃ (i : ι) := projectionArrow_naturality (hP := hQ) (hR i) G (hR' i) ε (hP' := hQ') (π i)
  have h₄ (i : ι) := projectionArrow_naturality (hP := hR i) hQ G hQ' ε (hP' := hR' i) (j i)
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h₅ (i : ι) : x ≫ (derivedTensorMap (π i) : _ ⟶ derivedTensor (hR i)).app A =
        y ≫ (derivedTensorMap (π i) : _ ⟶ derivedTensor (hR i)).app A := by
      refine (h i hN).1 ?_
      simp only [Functor.map_comp, Category.assoc, h₃]
      exact (Category.assoc _ _ _).symm.trans ((hxy =≫ _).trans (Category.assoc _ _ _))
    rw [← Category.comp_id x, ← Category.comp_id y, ← h₁, Preadditive.comp_sum,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [reassoc_of% h₅]
  · choose g hg using fun i ↦ (h i hN).2
      (y ≫ DerivedCategory.Q.map ((G.mapHomologicalComplex (up ℤ)).map (π i)))
    refine ⟨∑ i, g i ≫ (derivedTensorMap (j i) : _ ⟶ derivedTensor hQ).app A, ?_⟩
    simp only [Functor.map_sum, Preadditive.sum_comp, Functor.map_comp, Category.assoc, h₄]
    refine (Finset.sum_congr rfl fun i _ ↦ (Category.assoc _ _ _).symm.trans
      ((hg i =≫ _).trans (Category.assoc _ _ _))).trans ?_
    rw [← Preadditive.comp_sum, h₂, Category.comp_id]

end ComparisonTheorems.GeometricCanonicalBasis
