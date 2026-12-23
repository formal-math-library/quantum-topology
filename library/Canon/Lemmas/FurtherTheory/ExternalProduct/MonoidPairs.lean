import Canon.Lemmas.FurtherTheory.ExternalProduct.Entries
import Canon.Lemmas.FurtherTheory.ModuleAlong.MonoidHom
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique

/-!
# Pairs of elements of a monoid in the bar construction

A monoid is a monoidal infinity-category with only identity morphisms.  Every pair of elements is an
object over `[0]` of the bar construction of its two actions on itself.

## Main results

* `FurtherTheory.MonoidPairs.exists_pair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat MonoidNerve

namespace FurtherTheory.MonoidPairs

variable (M : Type u) [Monoid M]

/-- **Pairs of elements** are objects of the bar construction over `[0]`. -/
theorem exists_pair : ∃ e : (fibre (barToBase (proj M)
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal (proj M)) (𝟙 _))
      (leftModuleOfFunctor.toAlgebra (proj M) (𝟙 _))) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗ (deltaUnderlying 1 (proj M) : SSet.{u}),
    e ≫ ((deltaUnderlying 1 (proj M)).ι ⊗ₘ (deltaUnderlying 1 (proj M)).ι) =
      (fibre _ _).ι ≫ lift
        (pullback.fst _ _ ≫ leftModuleOfFunctor.source (reversedMonoidal (proj M)) (𝟙 _))
        (pullback.snd _ _ ≫ leftModuleOfFunctor.source (proj M) (𝟙 _)) ∧
    ∀ a b : M, ∃ z, e.app _ z = (object M a, object M b) := by
  have hM := isDeltaMonoidal_proj M
  have hid : IsMonoidalFunctor (proj M) _ (𝟙 _) := ⟨Category.id_comp _, fun _ he => he⟩
  obtain ⟨e, he, -, -, K, -, hK⟩ := exists_isEquivalence_entries hM hM hM hid hid
  refine ⟨e, he, fun a b => ⟨K.app _ (object M a, object M b), ?_⟩⟩
  have hz : ∀ s : (deltaUnderlying 1 (proj M) : SSet.{u}) ⊗
        (deltaUnderlying 1 (proj M) : SSet.{u}) ⟶ (deltaUnderlying 1 (proj M) : SSet.{u}),
      s.app _ (e.app _ (K.app _ (object M a, object M b))) = s.app _ (object M a, object M b) :=
    fun s => Subtype.ext (app_eq_of_areNaturallyEquivalent M
      (hK.comp_right (s ≫ (deltaUnderlying 1 (proj M)).ι)) (object M a, object M b))
  exact Prod.ext (hz (fst _ _)) (hz (snd _ _))

/-- The tensor product of the monoidal infinity-category of a monoid is its multiplication. -/
theorem element_tensor {T} (hT : IsMonoidalProduct (proj M) T) (a b : M) :
    element M (T.app (op ⦋0⦌) (object M a, object M b)) = a * b := by
  refine (congrArg (element M) (Subtype.ext (app_eq_of_areNaturallyEquivalent M
    ((FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT
      (ModuleAlong.isMonoidalProduct_mulMap M)).comp_right (deltaUnderlying 1 (proj M)).ι)
    (object M a, object M b)))).trans ?_
  exact (element_mulMap M _ _).trans (congrArg₂ (· * ·) (element_object M a) (element_object M b))

end FurtherTheory.MonoidPairs
