import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ComplexFunctor
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.Homology.DerivedTensor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.DerivedSums
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The projection formula in derived categories

Let `f` be a monoidal functor of abelian categories with a left adjoint `l`. The projection formula
says that the canonical maps `l (f a ⊗ b) ⟶ a ⊗ l b` are isomorphisms, or, what is the same, that
`f a ⊗ b ⟶ f (a ⊗ l b)` is a universal arrow to `f`. If it holds for objects, then it does so for
complexes, and in the derived categories if both functors are exact.

## Main results

* `DerivedTensor.isUniversalArrowTo_complexes`: the projection formula for complexes.
* `DerivedTensor.isUniversalArrowTo_whiskerLeft`: the projection formula in the derived category.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex DerivedCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open ComplementaryLemmas.TensorComplexes

noncomputable section

namespace CategoryTheory

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [MonoidalCategory A] [MonoidalCategory A'] [MonoidalCategory B] [MonoidalCategory B']
  {P : A ⥤ A'} {Q : B ⥤ B'} {F : A ⥤ B} {F' : A' ⥤ B'} [P.Monoidal] [Q.Monoidal] [F.LaxMonoidal]
  [F'.LaxMonoidal] (e : P ⋙ F' ≅ F ⋙ Q) [NatTrans.IsMonoidal e.hom]

/-- In a square of monoidal functors, the tensor product of an object with an arrow to a value of
one functor gives the one for the parallel functor. -/
theorem whiskerLeft_comp_μ_square (K R : A) {N : B} (u : N ⟶ F.obj R) {X : A'} (c : P.obj R ⟶ X) :
    F'.obj (P.obj K) ◁ (Q.map u ≫ e.inv.app R ≫ F'.map c) ≫ μ F' (P.obj K) X =
      (e.hom.app K ▷ Q.obj N ≫ μ Q (F.obj K) N) ≫
        (Q.map (F.obj K ◁ u ≫ μ F K R) ≫ e.inv.app (K ⊗ R)) ≫ F'.map (δ P K R ≫ P.obj K ◁ c) := by
  let i (Y : A) : F'.obj (P.obj Y) ≅ Q.obj (F.obj Y) := e.app Y
  have h : μ F' (P.obj K) (P.obj R) ≫ F'.map (μ P K R) ≫ (i (K ⊗ R)).hom =
      ((i K).hom ⊗ₘ (i R).hom) ≫ μ Q (F.obj K) (F.obj R) ≫ Q.map (μ F K R) := by
    simpa using! NatTrans.IsMonoidal.tensor (τ := e.hom) K R
  have h₁ : μ Q (F.obj K) (F.obj R) ≫ Q.map (μ F K R) ≫ (i (K ⊗ R)).inv ≫ F'.map (δ P K R) =
      ((i K).inv ⊗ₘ (i R).inv) ≫ μ F' (P.obj K) (P.obj R) := by
    rw [← cancel_epi ((i K).hom ⊗ₘ (i R).hom), ← reassoc_of% h]
    simp [← F'.map_comp]
  change F'.obj (P.obj K) ◁ (Q.map u ≫ (i R).inv ≫ F'.map c) ≫ μ F' (P.obj K) X =
      ((i K).hom ▷ Q.obj N ≫ μ Q (F.obj K) N) ≫
        (Q.map (F.obj K ◁ u ≫ μ F K R) ≫ (i (K ⊗ R)).inv) ≫ F'.map (δ P K R ≫ P.obj K ◁ c)
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, ← μ_natural_right_assoc,
    F'.map_comp, reassoc_of% h₁, ← μ_natural_right, ← whisker_exchange_assoc, tensorHom_def,
    Category.assoc, ← comp_whiskerRight_assoc]
  simp

/-- Whether the projection formula holds does not depend on isomorphisms of the objects. -/
theorem Adjunction.isUniversalArrowTo_whiskerLeft_of_iso {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] {F : A ⥤ B} {L : B ⥤ A} [F.LaxMonoidal]
    (adj : L ⊣ F) {K K' : A} {N N' : B} (a : K ≅ K') (b : N ≅ N')
    (h : F.IsUniversalArrowTo (F.obj K ◁ adj.unit.app N ≫ μ F K (L.obj N))) :
    F.IsUniversalArrowTo (F.obj K' ◁ adj.unit.app N' ≫ μ F K' (L.obj N')) := by
  have hb : adj.unit.app N' = b.inv ≫ adj.unit.app N ≫ F.map (L.map b.hom) :=
    (Iso.eq_inv_comp b).2 (adj.unit.naturality b.hom)
  have e : F.obj K' ◁ adj.unit.app N' ≫ μ F K' (L.obj N') = (F.map a.inv ⊗ₘ b.inv) ≫
      (F.obj K ◁ adj.unit.app N ≫ μ F K (L.obj N)) ≫ F.map (a.hom ⊗ₘ L.map b.hom) := by
    rw [hb, Category.assoc, ← μ_natural, tensorHom_def, tensorHom_def', Category.assoc,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      ← F.map_comp, a.inv_hom_id, F.map_id, id_whiskerRight, Category.id_comp, Category.assoc]
  rw [e, Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.postcomp_iff]
  exact h

end CategoryTheory

namespace DerivedTensor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {f : A ⥤ B} [f.Additive]
  {l : B ⥤ A} [l.Additive]

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits f]
  [PreservesFiniteColimits f] [PreservesFiniteLimits l] [PreservesFiniteColimits l] (adj : l ⊣ f)

include adj in
/-- Universal arrows of complexes are universal in the derived category. -/
theorem isUniversalArrowTo_derived {M : CochainComplex B ℤ} {R : CochainComplex A ℤ}
    {η : M ⟶ (f.mapHomologicalComplex (ComplexShape.up ℤ)).obj R}
    (h : (f.mapHomologicalComplex (ComplexShape.up ℤ)).IsUniversalArrowTo η) :
    f.mapDerivedCategory.IsUniversalArrowTo
      (Q.map η ≫ f.mapDerivedCategoryFactors.inv.app R) := by
  rw [adj.mapDerived.isUniversalArrowTo_iff, Adjunction.homEquiv_counit,
    WebsterWilliamson.Adjunction.mapDerived_counit_app, ← Functor.map_comp_assoc]
  have h₁ : (Q.map η ≫ f.mapDerivedCategoryFactors.inv.app R) ≫
      f.mapDerivedCategoryFactors.hom.app R = Q.map η :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (f.mapDerivedCategoryFactors.inv_hom_id_app R)).trans (Category.comp_id _))
  have := (adj.mapComplexes.isUniversalArrowTo_iff η).1 h
  have h₂ : l.mapDerivedCategory.map (Q.map η) ≫ l.mapDerivedCategoryFactors.hom.app _ ≫
      Q.map (adj.mapComplexes.counit.app R) =
        l.mapDerivedCategoryFactors.hom.app M ≫ Q.map ((adj.mapComplexes.homEquiv _ _).symm η) := by
    rw [Adjunction.homEquiv_counit, Functor.map_comp]
    exact l.mapDerivedCategoryFactors.hom.naturality_assoc η _
  rw [h₁, h₂]
  infer_instance

/-- The unit of the adjunction of derived categories, for complexes. -/
theorem mapDerived_unit_app (N : CochainComplex B ℤ) : adj.mapDerived.unit.app (Q.obj N) =
    Q.map (adj.mapComplexes.unit.app N) ≫ f.mapDerivedCategoryFactors.inv.app _ ≫
      f.mapDerivedCategory.map (l.mapDerivedCategoryFactors.inv.app N) :=
  letI : CatCommSq (f.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q f.mapDerivedCategory :=
    ⟨f.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (l.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q l.mapDerivedCategory :=
    ⟨l.mapDerivedCategoryFactors.symm⟩
  Adjunction.localization_unit_app ..

end Derived

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalPreadditive A] [MonoidalPreadditive B]
  [SymmetricCategory A] [SymmetricCategory B] [HasColimitsOfSize.{0, 0} A]
  [HasColimitsOfSize.{0, 0} B] [∀ X : A, PreservesColimitsOfSize.{0, 0} ((curriedTensor A).obj X)]
  [∀ X : B, PreservesColimitsOfSize.{0, 0} ((curriedTensor B).obj X)] [f.Monoidal]
  [PreservesColimitsOfSize.{0, 0} f] (adj : l ⊣ f)
  (h : ∀ a b, f.IsUniversalArrowTo (f.obj a ◁ adj.unit.app b ≫ μ f a (l.obj b)))

attribute [local instance] DerivedTensor.complexMonoidal DerivedTensor.complexSymmetric
  ComplementaryLemmas.TensorComplexes.complexMonoidal DerivedTensor.monoidalCategory
  DerivedTensor.braidedQ

include h

/-- If a monoidal functor with a left adjoint satisfies the projection formula, then so does the
functor that it induces on complexes. -/
theorem isUniversalArrowTo_complexes
    (K : CochainComplex A ℤ) (N : CochainComplex B ℤ) :
    (f.mapHomologicalComplex (ComplexShape.up ℤ)).IsUniversalArrowTo
      ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ◁ adj.mapComplexes.unit.app N ≫
        μ (f.mapHomologicalComplex (ComplexShape.up ℤ)) K
          ((l.mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) := by
  simp only [adj.isUniversalArrowTo_iff] at h
  rw [adj.mapComplexes.isUniversalArrowTo_iff]
  have : PreservesColimitsOfSize.{0, 0} l := adj.leftAdjoint_preservesColimits
  let F := f.mapHomologicalComplex (ComplexShape.up ℤ)
  let L := l.mapHomologicalComplex (ComplexShape.up ℤ)
  let η : F.obj K ⊗ N ⟶ F.obj (K ⊗ L.obj N) :=
    F.obj K ◁ adj.mapComplexes.unit.app N ≫ μ F K (L.obj N)
  let π (p q : ℤ) : l.obj (f.obj (K.X p) ⊗ N.X q) ⟶ K.X p ⊗ l.obj (N.X q) :=
    (adj.homEquiv _ _).symm (f.obj (K.X p) ◁ adj.unit.app (N.X q) ≫ μ f (K.X p) (l.obj (N.X q)))
  have hη (p q n : ℤ) (hn : p + q = n) : ιTensorObj (F.obj K) N p q n hn ≫ η.f n =
      (f.obj (K.X p) ◁ adj.unit.app (N.X q) ≫ μ f (K.X p) (l.obj (N.X q))) ≫
        f.map (ιTensorObj K (L.obj N) p q n hn) := by
    have h₁ : ιTensorObj (F.obj K) N p q n hn ≫ (F.obj K ◁ adj.mapComplexes.unit.app N).f n =
        f.obj (K.X p) ◁ adj.unit.app (N.X q) ≫ ιOn f K (L.obj N) p q n hn := by
      refine (ι_mapBifunctorMap (𝟙 _) _ (curriedTensor B) (ComplexShape.up ℤ) p q n hn).trans ?_
      rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rfl
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ complexMuX f K (L.obj N) n) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (ιOn_complexMuX f K (L.obj N) p q n hn)).trans (Category.assoc _ _ _).symm)))
  have hψ (p q n : ℤ) (hn : p + q = n) : l.map (ιTensorObj (F.obj K) N p q n hn) ≫
      ((adj.mapComplexes.homEquiv _ _).symm η).f n = π p q ≫ ιTensorObj K (L.obj N) p q n hn := by
    have h₂ : ((adj.mapComplexes.homEquiv _ _).symm η).f n = (adj.homEquiv _ _).symm (η.f n) :=
      (congrArg (fun φ ↦ Hom.f φ n) (adj.mapComplexes.homEquiv_counit _ _ _)).trans
        (adj.homEquiv_counit _ _ _).symm
    exact (congrArg (l.map _ ≫ ·) h₂).trans ((adj.homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg (adj.homEquiv _ _).symm (hη p q n hn)).trans
        (adj.homEquiv_naturality_right_symm _ _)))
  let ρ (p q : ℤ) : K.X p ⊗ l.obj (N.X q) ⟶ l.obj (f.obj (K.X p) ⊗ N.X q) :=
    @inv _ _ _ _ (π p q) (h _ _)
  have hρ (p q : ℤ) : π p q ≫ ρ p q = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ (π p q) (h _ _)
  have hρ' (p q : ℤ) : ρ p q ≫ π p q = 𝟙 _ := @IsIso.inv_hom_id _ _ _ _ (π p q) (h _ _)
  have hiso (n : ℤ) : IsIso (((adj.mapComplexes.homEquiv _ _).symm η).f n) := by
    let d : (K ⊗ L.obj N).X n ⟶ l.obj ((F.obj K ⊗ N).X n) :=
      mapBifunctorDesc fun p q hn ↦ ρ p q ≫ l.map (ιTensorObj (F.obj K) N p q n hn)
    have hd (p q : ℤ) (hn : p + q = n) : ιTensorObj K (L.obj N) p q n hn ≫ d =
        ρ p q ≫ l.map (ιTensorObj (F.obj K) N p q n hn) := ι_mapBifunctorDesc _ p q hn
    refine ⟨d, map_tensorObj_ext fun p q hn ↦ ?_, mapBifunctor.hom_ext fun p q hn ↦ ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) (hψ p q n hn)).trans
        ((Category.assoc _ _ _).trans ((congrArg (π p q ≫ ·) (hd p q hn)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hρ p q)).trans
            ((Category.id_comp _).trans (Category.comp_id _).symm))))))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hd p q hn)).trans
        ((Category.assoc _ _ _).trans ((congrArg (ρ p q ≫ ·) (hψ p q n hn)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hρ' p q)).trans
            ((Category.id_comp _).trans (Category.comp_id _).symm))))))
  exact @Hom.isIso_of_components _ _ _ _ _ _ _ _ hiso

/-- If a monoidal functor with a left adjoint satisfies the projection formula and both functors are
exact, then so does the functor that it induces on derived categories. -/
theorem isUniversalArrowTo_whiskerLeft [HasDerivedCategory A] [HasDerivedCategory B]
    [(quasiIso A (ComplexShape.up ℤ)).IsMonoidal] [(quasiIso B (ComplexShape.up ℤ)).IsMonoidal]
    [PreservesFiniteLimits f] [PreservesFiniteColimits f] [PreservesFiniteLimits l]
    [PreservesFiniteColimits l] [f.mapDerivedCategory.LaxMonoidal]
    [NatTrans.IsMonoidal f.mapDerivedCategoryFactors.hom]
    (K : DerivedCategory A) (N : DerivedCategory B) :
    f.mapDerivedCategory.IsUniversalArrowTo
      (f.mapDerivedCategory.obj K ◁ adj.mapDerived.unit.app N ≫
        μ f.mapDerivedCategory K (l.mapDerivedCategory.obj N)) := by
  suffices h' : ∀ (K : CochainComplex A ℤ) (N : CochainComplex B ℤ),
      f.mapDerivedCategory.IsUniversalArrowTo
        (f.mapDerivedCategory.obj (Q.obj K) ◁ adj.mapDerived.unit.app (Q.obj N) ≫
          μ f.mapDerivedCategory (Q.obj K) (l.mapDerivedCategory.obj (Q.obj N))) from
    adj.mapDerived.isUniversalArrowTo_whiskerLeft_of_iso (Q.objObjPreimageIso K)
      (Q.objObjPreimageIso N) (h' _ _)
  intro K N
  rw [mapDerived_unit_app]
  refine (iff_of_eq (congrArg f.mapDerivedCategory.IsUniversalArrowTo (whiskerLeft_comp_μ_square
    f.mapDerivedCategoryFactors K _ _ _))).2 ?_
  rw [Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.postcomp_iff]
  exact isUniversalArrowTo_derived adj (isUniversalArrowTo_complexes adj h K N)

end DerivedTensor
