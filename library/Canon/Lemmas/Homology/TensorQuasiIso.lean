import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ComplexFunctor
import Canon.Lemmas.Homology.DerivedTensor
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Exact tensor products and monoidal functors

Whether tensor products preserve monomorphisms, or quasi-isomorphisms of complexes, can be checked
after exact monoidal functors that jointly reflect isomorphisms, for instance on stalks of sheaves.

## Main results

* `DerivedTensor.preservesMonomorphisms_tensorRight`: monomorphisms.
* `DerivedTensor.isMonoidal_quasiIso`: quasi-isomorphisms of complexes.
-/

universe v

open CategoryTheory Limits MonoidalCategory HomologicalComplex Functor.LaxMonoidal

noncomputable section

namespace DerivedTensor

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasColimitsOfSize.{0, 0} C]
  {I : Type*} {D : I → Type*} [∀ i, Category.{v} (D i)] [∀ i, MonoidalCategory (D i)]
  {F : ∀ i, C ⥤ D i} [∀ i, (F i).Monoidal]

/-- Graded objects have tensor products. -/
theorem hasTensor (X Y : GradedObject ℤ C) : GradedObject.HasTensor X Y :=
  inferInstance

omit [HasColimitsOfSize.{0, 0} C] in
/-- Tensor products preserve monomorphisms if they do so after monoidal functors that jointly
reflect monomorphisms. -/
theorem preservesMonomorphisms_tensorRight (hF : JointlyReflectMonomorphisms F)
    [∀ i, (F i).PreservesMonomorphisms] [∀ i (M : D i), (tensorRight M).PreservesMonomorphisms]
    (M : C) : (tensorRight M).PreservesMonomorphisms where
  preserves f _ := (hF.mono_iff _).2 fun i ↦ by
    have : Mono ((F i).map f ▷ (F i).obj M) := (tensorRight ((F i).obj M)).map_mono ((F i).map f)
    exact (Functor.Monoidal.map_whiskerRight (F i) f M).symm ▸ inferInstance

variable [Abelian C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).flip.obj X)]
  [∀ i, Abelian (D i)] [∀ i, MonoidalPreadditive (D i)] [∀ i, HasColimitsOfSize.{0, 0} (D i)]
  [∀ i (X : D i), PreservesColimitsOfSize.{0, 0} ((curriedTensor (D i)).obj X)]
  [∀ i (X : D i), PreservesColimitsOfSize.{0, 0} ((curriedTensor (D i)).flip.obj X)]
  [∀ i, (F i).Additive] [∀ i, PreservesFiniteLimits (F i)]
  [∀ i, PreservesColimitsOfSize.{0, 0} (F i)] [∀ i, PreservesFiniteColimits (F i)]

attribute [local instance] ComplementaryLemmas.TensorComplexes.complexMonoidal

/-- Tensor products of complexes preserve quasi-isomorphisms if they do so after exact monoidal
functors that jointly reflect isomorphisms. -/
theorem isMonoidal_quasiIso (hF : JointlyReflectIsomorphisms F)
    [∀ i, (quasiIso (D i) (ComplexShape.up ℤ)).IsMonoidal] :
    (quasiIso C (ComplexShape.up ℤ)).IsMonoidal where
  whiskerLeft K L M f hf := by
    rw [mem_quasiIso_iff, hF.quasiIso_iff] at hf ⊢
    intro i
    let Φ := (F i).mapHomologicalComplex (ComplexShape.up ℤ)
    rw [← mem_quasiIso_iff, ← (quasiIso _ _).cancel_left_of_respectsIso (μ Φ K L),
      ← μ_natural_right, (quasiIso _ _).cancel_right_of_respectsIso]
    exact (quasiIso _ _).whiskerLeft_mem _ _ (hf i)
  whiskerRight f hf K := by
    rw [mem_quasiIso_iff, hF.quasiIso_iff] at hf ⊢
    intro i
    let Φ := (F i).mapHomologicalComplex (ComplexShape.up ℤ)
    rw [← mem_quasiIso_iff, ← (quasiIso _ _).cancel_left_of_respectsIso (μ Φ _ K),
      ← μ_natural_left, (quasiIso _ _).cancel_right_of_respectsIso]
    exact (quasiIso _ _).whiskerRight_mem _ (hf i) _

end DerivedTensor
