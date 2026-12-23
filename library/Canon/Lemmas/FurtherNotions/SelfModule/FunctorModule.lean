import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.FurtherNotions.SelfModule.Basic
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# The module of a symmetric monoidal functor

A symmetric monoidal functor `f : V ⟶ B` makes `B` a module over `V`.  Its objects over
`{1, …, n}` are the families of `n + 1` objects of `B` whose first `n` members are the images of
the objects that act, and these act by the tensor product of `B`.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.isCommutativeModule_functorModule`
* `FurtherNotions.isEquivalence_functorModuleFamily_zero`
* `FurtherNotions.areNaturallyEquivalent_functorModuleFamily`
* `FurtherNotions.areNaturallyEquivalent_functorModule_toAlgebra`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V B : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- **A symmetric monoidal functor makes its target a module over its source.** -/
theorem isCommutativeModule_functorModule (hq : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB) (hf : IsSymMonFunctor q qB f) :
    IsCommutativeModule q (functorModule.toBase qB f) (functorModule.toAlgebra qB f) :=
  isCommutativeModule_restrictAlong (isCommutativeModule_selfModule hB) hq hf

variable (qB f) in
/-- The family of `n + 1` objects of `B` that an object of the module is over `{1, …, n}`. -/
noncomputable def functorModuleFamily (n : ℕ) :
    (fibre (functorModule.toBase qB f) (NMarked.pt n) : SSet.{u}) ⟶ fibre qB (NFin.pt (n + 1)) :=
  fibreMap (pullback.fst _ _) (q := selfModule.toBase qB) rfl (NMarked.pt n) ≫
    selfModuleFamily qB n

/-- The underlying infinity-category of the module is that of `B`. -/
theorem isEquivalence_functorModuleFamily_zero (hq : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB) (hf : IsSymMonFunctor q qB f) :
    IsEquivalence (functorModuleFamily qB f 0) :=
  (isEquivalence_fibreMap_restrictAlong (isCommutativeModule_selfModule hB) hq hf).comp
    (isEquivalence_selfModuleFamily hB 0)

/-- **The action on the module is the tensor product of `B`.** -/
theorem areNaturallyEquivalent_functorModuleFamily (hq : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB) (hf : IsSymMonFunctor q qB f) {m n : ℕ}
    (φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n)
    {F : (fibre (functorModule.toBase qB f) (NMarked.pt m) : SSet.{u}) ⟶
      fibre (functorModule.toBase qB f) (NMarked.pt n)}
    (hF : IsAssociatedFunctor (functorModule.toBase qB f) (nerve.edgeMk φ) F)
    {G : (fibre qB (NFin.pt (m + 1)) : SSet.{u}) ⟶ fibre qB (NFin.pt (n + 1))}
    (hG : IsAssociatedFunctor qB (nerve.edgeMk (MarkedFin.withMarked.map φ)) G) :
    AreNaturallyEquivalent (F ≫ functorModuleFamily qB f n) (functorModuleFamily qB f m ≫ G) := by
  have hs := isCommutativeModule_selfModule hB
  have := hB.isCoCartesianFibration.1
  have := quasicategory_fibre qB (NFin.pt (n + 1))
  obtain ⟨F₀, hF₀⟩ := hs.isCoCartesianFibration.exists_isAssociatedFunctor
    (nerve.edgeMk φ : Edge (NMarked.pt.{u} (ι := Unit) m) (NMarked.pt n))
  have h₁ := (areNaturallyEquivalent_restrictAlong hs hq hf hF hF₀).comp_right
    (selfModuleFamily qB n)
  have h₂ := (areNaturallyEquivalent_selfModuleFamily hB φ hF₀ hG).comp_left
    (fibreMap (pullback.fst (selfModule.toAlgebra qB) f) (q := selfModule.toBase qB) rfl
      (NMarked.pt m))
  exact (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (Category.assoc _ _ _).symm).mp
    (h₁.trans ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm rfl).mp h₂))

/-- The objects that act do so through their images in `B`. -/
theorem areNaturallyEquivalent_functorModule_toAlgebra (hB : IsSymmetricMonoidal qB)
    (hf : f ≫ qB = q) (n : ℕ)
    (e : functorModule.toAlgebra qB f ≫ q = functorModule.toBase qB f ≫ NMarked.collapse)
    {G : (fibre qB (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre qB (NFin.pt n)}
    (hG : IsAssociatedFunctor qB
      (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n)) G) :
    AreNaturallyEquivalent
      (fibreMapOver NMarked.collapse (functorModule.toAlgebra qB f) e (NMarked.pt n) ≫
        fibreMap f hf (NFin.pt n))
      (functorModuleFamily qB f n ≫ G) := by
  have h := (areNaturallyEquivalent_toAlgebra hB n hG).comp_left
    (fibreMap (pullback.fst (selfModule.toAlgebra qB) f) (q := selfModule.toBase qB) rfl
      (NMarked.pt n))
  refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.assoc _ _ _).symm).mp h
  refine (cancel_mono (fibre qB _).ι).1 ?_
  simp only [fibreMapOver, fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  exact congrArg ((fibre (functorModule.toBase qB f) (NMarked.pt n)).ι ≫ ·) pullback.condition

end FurtherNotions
