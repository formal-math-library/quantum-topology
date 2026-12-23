import Canon.Lemmas.FurtherTheory.IntegralTransform.Existence
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition

/-!
# Integral transforms with direct image along the identity

Let `f : A ⟶ B` and `hB : B ⟶ E` be monoidal functors.  If tensoring with the objects of `E`
preserves small colimits, there is an integral transform whose direct image is along the identity
of `E`.

## Main results

* `FurtherTheory.IntegralTransform.exists_isIntegralTransform_id`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor FurtherTheory.UnitValue

namespace FurtherTheory.IntegralTransform

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E}

/-- **The transform along the identity.**  It exists if tensoring with each kernel preserves small
colimits. -/
theorem exists_isIntegralTransform_id (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f) (hh : IsMonoidalFunctor qB qE hB)
    {g : A ⟶ E} (hfg : f ≫ hB = g) {hC : E ⟶ E} (hC₁ : hC = 𝟙 E) (h : hC ≫ qE = qE)
    (hcolim : ∀ P, IsMonoidalProduct qE P → ∀ K, SSet.PreservesSmallColimits.{w}
      (fibreMap hB hh.1 (NDelta.corolla 1) ≫ lift (𝟙 _) (SSet.const K) ≫ P)) :
    ∃ Φ, IsIntegralTransform.{w} p qB f g hB hC h Φ := by
  subst hC₁
  have hg : IsMonoidalFunctor p qE g := hfg ▸ isMonoidalFunctor_comp hf hh
  have := quasicategory_nDelta_one.{u}
  have := (hg.isCoCartesianFibration_module hp.isCoCartesianFibration hE.isCoCartesianFibration).1
  have hM := quasicategory_of_innerFibration (toAlgebra qE g ≫ p)
  have hl : IsLinearFunctor p (toAlgebra qE g) (toAlgebra qE g) (𝟙 _) :=
    ⟨Category.id_comp _, fun _ he => he⟩
  refine exists_isIntegralTransform hp hqB hE hE hf hg hh (isMonoidalFunctor_id qE)
    (hfg.trans (Category.comp_id g).symm) (φ := 𝟙 _) (R := 𝟙 _) (hM := hM) (hN := hM)
    (adj := InfinityCat.Adjunction.identity ⟨_, hM⟩) ?_ ?_ ?_ hcolim
  · rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact ⟨hl, hl, rfl, rfl, ⟨fst _ _, rfl, rfl, rfl, rfl⟩, fst _ _, rfl, rfl, rfl, rfl⟩
  · have e : hl.underlying = 𝟙 _ := rfl
    exact e ▸ PresentableObj.preservesSmallColimits_id _

end FurtherTheory.IntegralTransform
