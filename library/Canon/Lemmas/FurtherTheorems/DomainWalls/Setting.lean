/-
The multifusion category of bimodules over a pair and its components, with their structures.
-/
import Canon.Lemmas.DefectTQFT.Walls.UnderlyingPivotal
import Canon.Lemmas.DefectTQFT.Walls.WittTrivialisation
import Canon.TensorCat.IndecomposableMultifusion

/-!
# The setting of the bicategories of domain walls

* `FurtherTheorems.DomainWalls.exists_spherical_component`: the bimodules over a pair of algebras of a
  modular category, and the components of simple summands of the unit, have all the structures that
  the bicategories of algebras and of module categories use, and the components are spherical
  fusion categories.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj ComonObj TensorCat DefectTQFT

namespace FurtherTheorems.DomainWalls

open DefectTQFT.Walls

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [BraidedCategory E] [RightRigidCategory E] {θ : 𝟭 E ≅ 𝟭 E} (hE : IsModular k θ) {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (hA : IsPhaseAlgebra k θ hE.1.2.1 A) (hB : IsPhaseAlgebra k θ hE.1.2.1 B)

/-- The bimodules over a pair of algebras of a modular category are indecomposable multifusion with
a pivotal structure from the modular category, and each component is spherical fusion with the
restricted pivotal structure. -/
theorem exists_spherical_component :
    letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
    ∃ _ : IsIdempotentComplete E,
      let M := BimodulesOverPair hA.2.comul_mul hB.2.comul_mul
      IsIndecomposableMultifusion k M ∧
      ∃ (_ : RightRigidCategory M) (p : PivotalCategoryB M) (_ : HasCoequalizers M)
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
        (_ : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
        IsUnderlyingPivotal p ∧
        ∀ {U : M} (R : Retract U (𝟙_ M)) [Simple U],
          let W := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory
          ∃ (_ : MonoidalPreadditive W) (_ : MonoidalLinear k W) (_ : RightRigidCategory W)
            (_ : PivotalCategoryB W)
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
            (_ : ∀ X : W, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
            IsRestrictedPivotal R ∧ IsSphericalFusion k W := by
  let _ : PivotalCategoryB E := twistPivotal θ hE.1.2.1
  have := hE.1.1
  have : IsIdempotentComplete E := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : HasCoequalizers E := IsMultitensor.hasCoequalizers k E
  have : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  refine ⟨inferInstance, ?_⟩
  intro M
  let p : PivotalCategoryB M := BimodulesOverPair.pivotalCategory _ _ hA.2 hB.2
  have hmf : IsMultifusion k M := isMultifusion_bimodulesOverPair _ _ k
  have hind := isIndecomposableMultifusion_bimodulesOverPair hA.2.comul_mul hB.2.comul_mul k
    (hasTrivialMugerCenter_of_isModular (k := k) hE) hA.1 hB.1
  refine ⟨hind, inferInstance, p, IsMultitensor.hasCoequalizers k M,
    IsMultitensor.preservesColimits_tensorLeft k, IsMultitensor.preservesColimits_tensorRight k,
    isUnderlyingPivotal_pivotalCategory _ _ hA.2 hB.2, ?_⟩
  intro U R hU W
  obtain ⟨-, htA⟩ := isCondensable_and_twist_app_eq_id (k := k) hE.1.2 A hA.2 hA.1
  obtain ⟨-, htB⟩ := isCondensable_and_twist_app_eq_id (k := k) hE.1.2 B hB.2 hB.1
  obtain ⟨rW, pW, hR, hs⟩ := exists_isRibbonWittTrivialisation hE hA hB
    (θA := LocalMod.twistIso hE.1.2.1 htA) (θB := LocalMod.twistIso hE.1.2.1 htB)
    (fun _ => rfl) (fun _ => rfl) hA.2.comul_mul hB.2.comul_mul R hU
  have hs : IsSphericalFusion k W := hs.1
  exact ⟨inferInstance, inferInstance, rW.toRightRigidCategory, pW,
    IsMultitensor.preservesColimits_tensorLeft k, IsMultitensor.preservesColimits_tensorRight k,
    hR, hs⟩

end FurtherTheorems.DomainWalls
