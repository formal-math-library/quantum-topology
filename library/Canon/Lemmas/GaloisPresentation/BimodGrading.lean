import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.Bimod.SolvableGrading
import Canon.Lemmas.Bimod.UnitEnd

/-!
# The bimodules over a connected special Frobenius algebra of degree one

Let `γ` be a faithful grading of a fusion category `D` whose component of degree `1` is
solvable, and `B` a connected special Frobenius algebra of `D` of degree `1`. The
`B`-`B`-bimodules form a fusion category, graded by the degree of the underlying object; this
grading is faithful and its component of degree `1`, the bimodules over `B` in the component of
degree `1` of `D`, is solvable.

* `CategoryTheory.Mon.toFullSubcategory P B hB`: an algebra whose underlying object lies in a
  full monoidal subcategory `P`, as an algebra of `P`.
* `TensorCat.BimodCatB.exists_grading_of_mem_one`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C)
  [P.IsMonoidal]

/-- An algebra of the ambient category whose underlying object lies in a full monoidal
subcategory, as an algebra of the subcategory: the same object with the same unit and
multiplication. -/
def Mon.toFullSubcategory (B : Mon C) (hB : P B.X) : Mon P.FullSubcategory where
  X := ⟨B.X, hB⟩
  mon :=
    { one := ObjectProperty.homMk η[B.X]
      mul := ObjectProperty.homMk μ[B.X]
      one_mul := ObjectProperty.hom_ext _ (MonObj.one_mul B.X)
      mul_one := ObjectProperty.hom_ext _ (MonObj.mul_one B.X)
      mul_assoc := ObjectProperty.hom_ext _ (MonObj.mul_assoc B.X) }

end CategoryTheory

namespace TensorCat

/-- A special Frobenius algebra whose underlying object lies in a full monoidal subcategory is
a special Frobenius algebra of the subcategory: the same form and the same copairing. -/
theorem isSpecialFrobenius_toFullSubcategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (P : ObjectProperty C) [P.IsMonoidal] {B : Mon C} (hB : P B.X)
    (h : IsSpecialFrobenius B.X) : IsSpecialFrobenius (Mon.toFullSubcategory P B hB).X := by
  obtain ⟨ε, b, h1, h2, h3, h4⟩ := h
  exact ⟨ObjectProperty.homMk ε, ObjectProperty.homMk b, ObjectProperty.hom_ext _ h1,
    ObjectProperty.hom_ext _ h2, ObjectProperty.hom_ext _ h3, ObjectProperty.hom_ext _ h4⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type (max u v)} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsFusion k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The statement of `BimodCatB.exists_grading_of_mem_one` for an algebra of the component of
degree `1`, read in the whole category. -/
theorem BimodCatB.exists_grading_ofFullSubcategory {G : Type} [Group G]
    (γ : Grading G D) (hγ : γ.IsFaithful)
    (hsol : IsSolvable k (γ.component 1).FullSubcategory)
    (B₁ : Mon (γ.component 1).FullSubcategory) (hfrob₁ : IsSpecialFrobenius B₁.X)
    (hconn₁ : Module.finrank k (𝟙_ (γ.component 1).FullSubcategory ⟶ B₁.X) = 1) :
    ∃ (_ : IsFusion k (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)))
      (γ' : Grading G (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁))),
      (∀ (g : G) (M : BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)),
        γ'.component g M ↔ γ.component g M.X) ∧ γ'.IsFaithful ∧
        IsSolvable k (γ'.component 1).FullSubcategory := by
  -- the component of degree `1`, a fusion category, and the bimodules of the component
  have hfus₁ : IsFusion k (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
  have hadd₁ := IsMultitensor.monoidalPreadditiveB (k := k) (C := (γ.component 1).FullSubcategory)
  have hlin₁ := IsMultitensor.monoidalLinear (k := k) (C := (γ.component 1).FullSubcategory)
  have hco₁ := IsMultitensor.hasCoequalizers k (γ.component 1).FullSubcategory
  have hL₁ := IsMultitensor.preservesColimits_tensorLeft k (C := (γ.component 1).FullSubcategory)
  have hR₁ := IsMultitensor.preservesColimits_tensorRight k (C := (γ.component 1).FullSubcategory)
  have hfusB₁ : IsFusion k (BimodCatB B₁) :=
    BimodCatB.isFusion k B₁ hfrob₁ (BimodCatB.bijective_algebraMap_end_unit k B₁ hconn₁)
  have hdual : IsAlgebraDual k (BimodCatB B₁) (γ.component 1).FullSubcategory :=
    ⟨hadd₁, hlin₁, hco₁, hL₁, hR₁, B₁, hfrob₁, hconn₁, hfusB₁, IsTensorEquivalent.refl k _⟩
  have hsolB₁ : IsSolvable k (BimodCatB B₁) := (hdual.isSolvable_iff k).2 hsol
  -- the inclusion of the component preserves coequalizers: quotients keep their degree
  have hpres : PreservesColimitsOfShape WalkingParallelPair (γ.component 1).ι :=
    ObjectProperty.preservesColimitsOfShape_walkingParallelPair_ι _ (fun f _ hX => γ.of_epi f hX)
  -- the algebra of `D` and its category of bimodules, a fusion category
  have hfrobB := isSpecialFrobenius_ofFullSubcategory (γ.component 1) hfrob₁
  have hunit : Function.Bijective (algebraMap k
      (End (𝟙_ (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁))))) :=
    bijective_algebraMap_end_unit_of_fullyFaithful k
      (BimodCatB.ofFullSubcategoryFunctor (γ.component 1) B₁) hfusB₁.unit_end
  have hfusB := BimodCatB.isFusion k _ hfrobB hunit
  -- the grading of the bimodules by the degree of the underlying object
  have hic : IsIdempotentComplete D := by
    let := IsLocallyFinite.toAbelian k D
    infer_instance
  have : IsIdempotentComplete (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)) :=
    Bimod.isIdempotentComplete
  obtain ⟨γ', hγ'⟩ := BimodCatB.exists_grading γ (Mon.ofFullSubcategory (γ.component 1) B₁)
    B₁.X.property
  -- the algebra is not zero: the identity of the unit bimodule is not zero
  have hB0 : ¬ IsZero (Mon.ofFullSubcategory (γ.component 1) B₁).X := by
    intro h0
    have h1 : 𝟙 (𝟙_ (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁))) = 0 :=
      Bimod.hom_ext _ _ (h0.eq_of_src _ _)
    have h2 : algebraMap k (End (𝟙_ (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)))) 1 =
        algebraMap k _ 0 := by
      rw [map_one, map_zero]
      exact h1
    exact one_ne_zero (hunit.1 h2)
  -- faithful: the free bimodule on a non-zero object of degree `g`
  have hfaith : γ'.IsFaithful := by
    intro g
    obtain ⟨X, hX, hX0⟩ := hγ g
    refine ⟨Bimod.free _ _ X, (hγ' g _).2 ?_, fun h0 => ?_⟩
    · have h1 := γ.tensor_mem B₁.X.property (γ.tensor_mem hX B₁.X.property)
      rwa [_root_.one_mul, _root_.mul_one] at h1
    · exact Bimod.not_isZero_free k _ hB0 hX0
        ((Bimod.forget (A := _) (B := _)).map_isZero h0)
  -- the component of degree `1` is the category of bimodules of the component
  have hD : IsTensorEquivalent k (BimodCatB B₁) (γ'.component 1).FullSubcategory :=
    SubcategoryLift.isTensorEquivalent (γ'.component 1)
      (BimodCatB.ofFullSubcategoryFunctor (γ.component 1) B₁)
      (fun M => (hγ' 1 _).2 M.X.property)
      (fun N hN => ⟨Bimod.toFullSubcategory _ N ((hγ' 1 N).1 hN), ⟨Iso.refl _⟩⟩)
  exact ⟨hfusB, γ', hγ', hfaith, IsSolvable.of_isTensorEquivalent' k hsolB₁ hD.symm⟩

/-- The bimodules over a connected special Frobenius algebra of degree `1` of a fusion
category with a faithful grading whose component of degree `1` is solvable: a fusion category
with a faithful grading, by the degree of the underlying object, whose component of degree `1`
is solvable. -/
theorem BimodCatB.exists_grading_of_mem_one {G : Type} [Group G]
    (γ : Grading G D) (hγ : γ.IsFaithful)
    (hsol : IsSolvable k (γ.component 1).FullSubcategory) (B : Mon D)
    (hB : γ.component 1 B.X) (hfrob : IsSpecialFrobenius B.X)
    (hconn : Module.finrank k (𝟙_ D ⟶ B.X) = 1) :
    ∃ (_ : IsFusion k (BimodCatB B)) (γ' : Grading G (BimodCatB B)),
      (∀ (g : G) (M : BimodCatB B), γ'.component g M ↔ γ.component g M.X) ∧ γ'.IsFaithful ∧
        IsSolvable k (γ'.component 1).FullSubcategory :=
  BimodCatB.exists_grading_ofFullSubcategory k γ hγ hsol
    (Mon.toFullSubcategory (γ.component 1) B hB)
    (isSpecialFrobenius_toFullSubcategory (γ.component 1) hB hfrob)
    (hconn ▸ LinearEquiv.finrank_eq (InducedCategory.homLinearEquiv (R := k)))

end TensorCat
