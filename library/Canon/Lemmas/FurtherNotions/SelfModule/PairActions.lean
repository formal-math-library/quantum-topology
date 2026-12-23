import Canon.Lemmas.InfinityCat.BilinearDomain.Ends
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# The two actions on the pairs of objects of two modules

Symmetric monoidal functors `V ⟶ B` and `V ⟶ C` make `B` and `C` modules over `V`.  Over the empty
set the domain of the bilinear functors out of them is the product of the two underlying
infinity-categories, and an object of `V` acts on the first factor or on the second, as it is sent
to the first marked point or to the second.

## Main results

* `FurtherNotions.isEquivalence_lift_families`
* `FurtherNotions.areNaturallyEquivalent_act_fst`, `FurtherNotions.areNaturallyEquivalent_act_snd`
* `FurtherNotions.exists_pairActions`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V B C : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}}
  {fB : V ⟶ B} {fC : V ⟶ C}

/-- **Over the empty set the pairs are the product** of the two underlying infinity-categories. -/
theorem isEquivalence_lift_families (hq : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
    (hC : IsSymmetricMonoidal qC) (hfB : IsSymMonFunctor q qB fB)
    (hfC : IsSymMonFunctor q qC fC) :
    IsEquivalence (lift (fstFamily qB qC fB fC 0) (sndFamily qB qC fB fC 0)) := by
  have hb := isEquivalence_functorModuleFamily_zero hq hB hfB
  have hc := isEquivalence_functorModuleFamily_zero hq hC hfC
  have := hb.2.1
  have := hc.1
  have h := (bilinearDomain.isEquivalence_ends (isCommutativeModule_functorModule hq hB hfB)
    (isCommutativeModule_functorModule hq hC hfC)).comp
      ((hb.whiskerRight _).comp (isEquivalence_id_tensorHom hc))
  refine (congrArg IsEquivalence (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).mp h
  · rw [lift_fst, Category.assoc, Category.assoc, tensorHom_fst, Category.comp_id, whiskerRight_fst]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _))
  · rw [lift_snd, Category.assoc, Category.assoc, tensorHom_snd, whiskerRight_snd_assoc]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))

/-- The edge that sends the one object that acts to a marked point. -/
abbrev actOn (i : Fin 2) : Edge (NMarked.pt.{u} (ι := Fin 2) 1) (NMarked.pt 0) :=
  nerve.edgeMk (fun _ => .marked i : MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0)

section Act

variable (hq : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB) (hC : IsSymmetricMonoidal qC)
  (hfB : IsSymMonFunctor q qB fB) (hfC : IsSymMonFunctor q qC fC)
  {A : (fibre (pairsToBase qB qC fB fC) (NMarked.pt 1) : SSet.{u}) ⟶
    fibre (pairsToBase qB qC fB fC) (NMarked.pt 0)}

include hq hB hC hfB hfC

/-- An object sent to the first marked point acts on the first variable and leaves the second. -/
theorem areNaturallyEquivalent_act_fst
    (hA : IsAssociatedFunctor (pairsToBase qB qC fB fC) (actOn 0) A)
    {T : (fibre qB (NFin.pt 2) : SSet.{u}) ⟶ fibre qB (NFin.pt 1)}
    (hT : IsAssociatedFunctor qB (NFin.fold 2) T)
    {R : (fibre qC (NFin.pt 2) : SSet.{u}) ⟶ fibre qC (NFin.pt 1)}
    (hR : IsAssociatedFunctor qC (NFin.rho 2 1) R) :
    AreNaturallyEquivalent (A ≫ fstFamily qB qC fB fC 0) (fstFamily qB qC fB fC 1 ≫ T) ∧
      AreNaturallyEquivalent (A ≫ sndFamily qB qC fB fC 0) (sndFamily qB qC fB fC 1 ≫ R) := by
  have e₁ : MarkedFin.withMarked.map ((MarkedFin.relabel NMarked.keepFst).map (fun _ => .marked 0 :
      MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0)) = FinPtd.fold 2 := by
    funext i
    fin_cases i <;> rfl
  have e₂ : MarkedFin.withMarked.map ((MarkedFin.relabel NMarked.keepSnd).map (fun _ => .marked 0 :
      MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0)) = FinPtd.rho 2 1 := by
    funext i
    fin_cases i <;> rfl
  exact ⟨areNaturallyEquivalent_fstFamily hq hB hC hfB hfC _ hA (e₁ ▸ hT),
    areNaturallyEquivalent_sndFamily hq hB hC hfB hfC _ hA (e₂ ▸ hR)⟩

/-- An object sent to the second marked point acts on the second variable and leaves the first. -/
theorem areNaturallyEquivalent_act_snd
    (hA : IsAssociatedFunctor (pairsToBase qB qC fB fC) (actOn 1) A)
    {R : (fibre qB (NFin.pt 2) : SSet.{u}) ⟶ fibre qB (NFin.pt 1)}
    (hR : IsAssociatedFunctor qB (NFin.rho 2 1) R)
    {T : (fibre qC (NFin.pt 2) : SSet.{u}) ⟶ fibre qC (NFin.pt 1)}
    (hT : IsAssociatedFunctor qC (NFin.fold 2) T) :
    AreNaturallyEquivalent (A ≫ fstFamily qB qC fB fC 0) (fstFamily qB qC fB fC 1 ≫ R) ∧
      AreNaturallyEquivalent (A ≫ sndFamily qB qC fB fC 0) (sndFamily qB qC fB fC 1 ≫ T) := by
  have e₁ : MarkedFin.withMarked.map ((MarkedFin.relabel NMarked.keepFst).map (fun _ => .marked 1 :
      MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0)) = FinPtd.rho 2 1 := by
    funext i
    fin_cases i <;> rfl
  have e₂ : MarkedFin.withMarked.map ((MarkedFin.relabel NMarked.keepSnd).map (fun _ => .marked 1 :
      MarkedFin.of.{u} (ι := Fin 2) 1 ⟶ MarkedFin.of 0)) = FinPtd.fold 2 := by
    funext i
    fin_cases i <;> rfl
  exact ⟨areNaturallyEquivalent_fstFamily hq hB hC hfB hfC _ hA (e₁ ▸ hR),
    areNaturallyEquivalent_sndFamily hq hB hC hfB hfC _ hA (e₂ ▸ hT)⟩

/-- **The pairs of objects of two modules are a product with two actions.** -/
theorem exists_pairActions :
    ∃ (s : functorPairs qB qC fB fC ⟶ NMarked.{u} (Fin 2))
      (F : ∀ n, (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre qB (NFin.pt (n + 1)))
      (G : ∀ n, (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre qC (NFin.pt (n + 1))),
      IsCoCartesianFibration s ∧ IsEquivalence (lift (F 0) (G 0)) ∧
        (∀ A T R, IsAssociatedFunctor s (actOn 0) A → IsAssociatedFunctor qB (NFin.fold 2) T →
          IsAssociatedFunctor qC (NFin.rho 2 1) R →
            AreNaturallyEquivalent (A ≫ F 0) (F 1 ≫ T) ∧
              AreNaturallyEquivalent (A ≫ G 0) (G 1 ≫ R)) ∧
        ∀ A R T, IsAssociatedFunctor s (actOn 1) A → IsAssociatedFunctor qB (NFin.rho 2 1) R →
          IsAssociatedFunctor qC (NFin.fold 2) T →
            AreNaturallyEquivalent (A ≫ F 0) (F 1 ≫ R) ∧
              AreNaturallyEquivalent (A ≫ G 0) (G 1 ≫ T) :=
  have hN := isCommutativeModule_functorModule hq hB hfB
  ⟨pairsToBase qB qC fB fC, fstFamily qB qC fB fC, sndFamily qB qC fB fC,
    bilinearDomain.isCoCartesianFibration_toBase hN.comp_eq hN.isCoCartesianFibration
      hN.isCoCartesianEdge_map (isCommutativeModule_functorModule hq hC hfC),
    isEquivalence_lift_families hq hB hC hfB hfC,
    fun _ _ _ hA hT hR => areNaturallyEquivalent_act_fst hq hB hC hfB hfC hA hT hR,
    fun _ _ _ hA hR hT => areNaturallyEquivalent_act_snd hq hB hC hfB hfC hA hR hT⟩

end Act

end FurtherNotions
