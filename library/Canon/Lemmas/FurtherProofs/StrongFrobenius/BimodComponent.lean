/-
The grading of the bimodules over an algebra of degree one.
-/
import Canon.Lemmas.GaloisPresentation.BimodGrading

/-!
# The grading of the bimodules over an algebra of degree one

Let `γ` be a faithful grading of a fusion category `D` and `B` a connected special Frobenius algebra
of degree `1`.  The degree of the underlying object is a faithful grading of the bimodules over `B`,
whose component of degree `1` is the category of bimodules over `B` in the component of degree `1`
of `D` (`exists_grading_bimodCatB`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Module TensorCat

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace FurtherProofs.StrongFrobenius

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type (max u v)} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The statement of `exists_grading_bimodCatB` for an algebra of the component of degree `1`. -/
theorem exists_grading_ofFullSubcategory {G : Type} [Group G] (γ : Grading G D) (hγ : γ.IsFaithful)
    (B₁ : Mon (γ.component 1).FullSubcategory) (hfrob₁ : IsSpecialFrobenius B₁.X)
    (hconn₁ : finrank k (𝟙_ (γ.component 1).FullSubcategory ⟶ B₁.X) = 1) :
    ∃ (_ : IsFusion k (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)))
      (γ' : Grading G (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁))),
      (∀ (g : G) (M : BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)),
        γ'.component g M ↔ γ.component g M.X) ∧ γ'.IsFaithful ∧
        IsAlgebraDual k (γ'.component 1).FullSubcategory (γ.component 1).FullSubcategory := by
  have hfus₁ : IsFusion k (γ.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ.component 1)
  have hadd₁ := IsMultitensor.monoidalPreadditiveB (k := k) (C := (γ.component 1).FullSubcategory)
  have hlin₁ := IsMultitensor.monoidalLinear (k := k) (C := (γ.component 1).FullSubcategory)
  have hco₁ := IsMultitensor.hasCoequalizers k (γ.component 1).FullSubcategory
  have hL₁ := IsMultitensor.preservesColimits_tensorLeft k (C := (γ.component 1).FullSubcategory)
  have hR₁ := IsMultitensor.preservesColimits_tensorRight k (C := (γ.component 1).FullSubcategory)
  have hfusB₁ : IsFusion k (BimodCatB B₁) :=
    BimodCatB.isFusion k B₁ hfrob₁ (BimodCatB.bijective_algebraMap_end_unit k B₁ hconn₁)
  have hpres : PreservesColimitsOfShape WalkingParallelPair (γ.component 1).ι :=
    ObjectProperty.preservesColimitsOfShape_walkingParallelPair_ι _ (fun f _ hX => γ.of_epi f hX)
  have hunit := bijective_algebraMap_end_unit_of_fullyFaithful k
    (BimodCatB.ofFullSubcategoryFunctor (γ.component 1) B₁) hfusB₁.unit_end
  have hfusB := BimodCatB.isFusion k _
    (isSpecialFrobenius_ofFullSubcategory (γ.component 1) hfrob₁) hunit
  have hic : IsIdempotentComplete D := by
    let := IsLocallyFinite.toAbelian k D
    infer_instance
  have : IsIdempotentComplete (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)) :=
    Bimod.isIdempotentComplete
  obtain ⟨γ', hγ'⟩ := BimodCatB.exists_grading γ (Mon.ofFullSubcategory (γ.component 1) B₁)
    B₁.X.property
  have hB0 : ¬ IsZero (Mon.ofFullSubcategory (γ.component 1) B₁).X := fun h0 =>
    id_ne_zero_of_bijective_algebraMap hunit (Bimod.hom_ext _ _ (h0.eq_of_src _ _))
  have hfaith : γ'.IsFaithful := fun g => by
    obtain ⟨X, hX, hX0⟩ := hγ g
    refine ⟨Bimod.free _ _ X, (hγ' g _).2 ?_, fun h0 => ?_⟩
    · have h1 := γ.tensor_mem B₁.X.property (γ.tensor_mem hX B₁.X.property)
      rwa [_root_.one_mul, _root_.mul_one] at h1
    · exact Bimod.not_isZero_free k _ hB0 hX0
        ((Bimod.forget (A := _) (B := _)).map_isZero h0)
  have hD : IsTensorEquivalent k (BimodCatB B₁) (γ'.component 1).FullSubcategory :=
    SubcategoryLift.isTensorEquivalent (γ'.component 1)
      (BimodCatB.ofFullSubcategoryFunctor (γ.component 1) B₁)
      (fun M => (hγ' 1 _).2 M.X.property)
      (fun N hN => ⟨Bimod.toFullSubcategory _ N ((hγ' 1 N).1 hN), ⟨Iso.refl _⟩⟩)
  exact ⟨hfusB, γ', hγ', hfaith, hadd₁, hlin₁, hco₁, hL₁, hR₁, B₁, hfrob₁, hconn₁, hfusB₁, hD.symm⟩

/-- The bimodules over a connected special Frobenius algebra `B` of degree `1` are graded by the
degree of the underlying object; the grading is faithful if that of `D` is, and its component of
degree `1` is the category of bimodules over an algebra of the component of degree `1` of `D`. -/
theorem exists_grading_bimodCatB {G : Type} [Group G] (γ : Grading G D) (hγ : γ.IsFaithful)
    {B : Mon D} (hB : γ.component 1 B.X) (hfrob : IsSpecialFrobenius B.X)
    (hconn : finrank k (𝟙_ D ⟶ B.X) = 1) :
    ∃ (_ : IsFusion k (BimodCatB B)) (γ' : Grading G (BimodCatB B)),
      (∀ (g : G) (M : BimodCatB B), γ'.component g M ↔ γ.component g M.X) ∧ γ'.IsFaithful ∧
        IsAlgebraDual k (γ'.component 1).FullSubcategory (γ.component 1).FullSubcategory :=
  exists_grading_ofFullSubcategory k γ hγ (Mon.toFullSubcategory (γ.component 1) B hB)
    (isSpecialFrobenius_toFullSubcategory (γ.component 1) hB hfrob)
    (hconn ▸ LinearEquiv.finrank_eq (InducedCategory.homLinearEquiv (R := k)))

end FurtherProofs.StrongFrobenius
