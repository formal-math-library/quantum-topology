import Canon.Lemmas.FurtherTheory.PrLAlgebra.Segal
import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.ModuleCategory.SegalProjections

/-!
# Algebras among presentable infinity-categories are symmetric monoidal

A commutative algebra in the operad of presentable infinity-categories is a diagram of
infinity-categories on `N(Fin_*)`, whose value at `{*, 1, …, n}` is the product of its `n` members.
So the fibration that it classifies is a symmetric monoidal infinity-category.

## Main results

* `InfinityCat.PrLTensor.isSymmetricMonoidal_catElementsProj`
* `InfinityCat.PrLTensor.isSymmetricMonoidal_of_isClassifyingEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open FurtherTheory.PrLAlgebra (keep_eq_some_iff)

noncomputable section

namespace InfinityCat.PrLTensor

/-- **A commutative algebra among presentable infinity-categories is a symmetric monoidal
infinity-category.** -/
theorem isSymmetricMonoidal_catElementsProj {O : NFin.{u + 1} ⟶ PrLTensor.{w, u}}
    (hO : IsOperadMap (𝟙 _) proj O) : IsSymmetricMonoidal (catElements.proj (diagram O)) := by
  have hP := isCoCartesianFibration_catElementsProj (diagram O)
  refine ⟨hP, fun n => ?_⟩
  choose F hF using fun i : Fin n =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hP (NFin.rho.{u} n i)
  have hρ : ∀ i, NFin.ofULift.app (op ⦋1⦌) ⟨(NFin.rho.{u} n i).edge⟩ =
      (NFin.rho.{u + 1} n i).edge := fun i =>
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  have hn : NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩ = NFin.pt n := ComposableArrows.ext₀ rfl
  have hp : ∀ {d} (x : NFin.{u + 1}.obj d), proj.{w, u}.app _ (O.app _ x) = x := fun x =>
    ConcreteCategory.congr_hom (congr_app hO.1 _) x
  have key := isEquivalence_pi_functor_of_rho (Equiv.refl (Fin n)) (hp (NFin.pt n))
    (fun i => (NFin.rho.{u + 1} n i).map O)
    (fun i => (hO.2 (NFin.rho.{u + 1} n i).edge ⟨(fun j => ⟨i, (keep_eq_some_iff i i j).2 rfl,
      fun l hl => (keep_eq_some_iff i l j).1 hl⟩ : FinPtd.IsInert (FinPtd.rho.{u + 1} n i)),
        isCoCartesianEdge_id _⟩).2) fun i => hp _
  refine ⟨F, hF, isEquivalence_pi_lift_of_functor _ _ (isEquivalence_pi_functor_congr ?_
    (fun i => ?_) key) hF⟩
  · exact congrArg ((O ≫ inclusion ≫ CatInftyTimes.product).app (op ⦋0⦌)) hn.symm
  · exact congrArg ((O ≫ inclusion ≫ CatInftyTimes.product).app (op ⦋1⦌)) (hρ i).symm

/-- The symmetric monoidal infinity-category that an algebra classifies. -/
theorem isSymmetricMonoidal_of_isClassifyingEquivalence {O : NFin.{u + 1} ⟶ PrLTensor.{w, u}}
    (hO : IsOperadMap (𝟙 _) proj O) {D : SSet.{u}} {q : D ⟶ NFin.{u}}
    {c : catElements (diagram O) ⟶ D} (h : IsClassifyingEquivalence (diagram O) q c) :
    IsSymmetricMonoidal q :=
  (isSymmetricMonoidal_catElementsProj hO).of_isEquivalenceOver h.1 h.2

end InfinityCat.PrLTensor
