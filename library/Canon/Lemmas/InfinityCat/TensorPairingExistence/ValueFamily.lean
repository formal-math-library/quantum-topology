import Canon.Lemmas.InfinityCat.LeftModuleUnderlying
import Canon.Lemmas.InfinityCat.ModuleUnit.ActionEnds
import Canon.Lemmas.InfinityCat.TensorPairingExistence.LimitSquares

/-!
# The values of a pairing are the action on the values of the left module

For a pairing `P` of the left `A`-modules in `q` with a module `(s, r)`, the pair of the value at
`[k]` of a left module `N` and an object `m`, moved to the set with the `k` steps, is a natural
family of pairs, and the action on it is naturally equivalent to the value at `[k]` of `P (N, m)`
(Lurie, *Higher algebra*, Theorem 4.8.4.6).

## Main results

* `InfinityCat.pairingPairs.IsTensor.exists_valueFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry uncurry_natural_left uncurry_natural_right)

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

namespace pairingPairs

variable (q s r A) in
/-- The sets with steps under the pairs, with two marked points. -/
noncomputable abbrev stepSets : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ NMarked.{u} (Fin 2) :=
  (NDelta.{u} 1 ◁ pairingPairs.set q s r A) ≫ nervePairMap (MarkedFin.addSteps (0 : Fin 2))

end pairingPairs

/-- The edges of a transformation after a functor of two variables. -/
theorem nervePairArrow_whiskerLeft {C D C' E : Type u} [Category.{0} C] [Category.{0} D]
    [Category.{0} C'] [Category.{0} E] {F : C × D ⥤ C'} {H K : C' ⥤ E} (α : H ⟶ K) :
    nervePairArrow (Functor.whiskerLeft F α) = nervePairMap F ≫ transformationArrow α :=
  (nervePairMap_comp_curry α).symm

/-- **The values of a pairing.**  There is a natural family `Z` of pairs of the values of a left
module and an object, with coCartesian edges `H` from the objects to the one given, and the
action on it is naturally equivalent over both bases to the values of the pairing. -/
theorem pairingPairs.IsTensor.exists_valueFamily (h : IsCommutativeModule q s r)
    {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A} (hP : pairingPairs.IsTensor h P)
    {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act) :
    ∃ (Z : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfDomain q s r)
      (H : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M),
      Z ≫ selfDomain.toBase q s r = pairingPairs.stepSets q s r A ∧
      Z ≫ selfDomain.fstVar q s r = (NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫
        algebraModules.evaluation q A ≫ fst _ _ ∧
      ι₀ ≫ H = Z ≫ selfDomain.sndVar q s r ∧
      ι₁ ≫ H = snd _ _ ≫ pairingPairs.object q s r A ∧
      H ≫ s = lift (snd _ _) (fst _ _) ≫ uncurry ((NDelta.{u} 1 ◁ pairingPairs.set q s r A) ≫
        nervePairArrow MarkedFin.forgetStepsRight) ∧
      H ≫ r = lift (snd _ _) (fst _ _) ≫ uncurry ((NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫
        algebraModules.coefficientEdge q A) ∧
      (∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
      AreNaturallyEquivalentOver h.toAlgebraOver (Z ≫ act)
        ((NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _) := by
  obtain ⟨-, F, hF, hFP⟩ := hP
  obtain ⟨G, hFG, hG⟩ := (isLimitFamily_iff h).1 hF
  obtain ⟨H₁, h₁c, h₁₀, h₁₁, h₁s, h₁r⟩ := hasCoCartesianEdges_iff.1 hFG
  obtain ⟨H₂, h₂c, h₂₀, h₂₁, h₂s, h₂r⟩ := hasCoCartesianEdges_iff.1 hG
  obtain ⟨E, hEc, hE₀, hE₁, hEs, hEr⟩ := hasCoCartesianEdges_iff.1 hFP
  -- the families as lifts in which the left module is an ordinary point
  let ℓ := TransformationArrows.mk H₁ (pairingPairs.stepSets q s r A) (h₁s.trans (by
    rw [nervePairArrow_whiskerLeft]
    exact (congrArg arrowHomotopy (Category.assoc _ _ _).symm).trans
      (swap_uncurry_transformationArrow MarkedFin.forgetPromoted _))) h₁c
  have hℓ : ℓ ▷ Δ[1] ≫ promotedLifts.homotopy s = H₁ := TransformationArrows.mk_homotopy _ _ _ _
  have hℓb : ℓ ≫ promotedLifts.toBase s = pairingPairs.stepSets q s r A :=
    TransformationArrows.mk_toBase _ _ _ _
  refine ⟨ℓ ≫ promotedLifts.toDomain h, H₂, ?_, ?_, ?_, h₂₁, h₂s, h₂r, h₂c, ?_⟩
  · rw [Category.assoc, promotedLifts.toDomain_toBase, hℓb]
  · rw [Category.assoc, promotedLifts.toDomain_fstVar]
    refine TransformationArrows.hom_ext ?_ ?_
    · refine (comp_whiskerRight_assoc _ _ _ _).trans ?_
      refine (congrArg (ℓ ▷ Δ[1] ≫ ·) (promotedLifts.toSelf_homotopy h)).trans ?_
      rw [← Category.assoc (ℓ ▷ Δ[1]), hℓ, h₁r]
      refine Eq.trans ?_ (whiskerRight_arrowHomotopy _ (selfModule.arrow q)).symm
      simp only [algebraModules.markedEdge, algebraModules.evaluation, Category.assoc]
    · refine ((Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) (promotedLifts.toSelf_toBase h)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ NMarked.relabel NMarked.keepFst) hℓb)))).trans ?_
      refine Eq.symm ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) leftModuleFamily.evaluation_fst_comp)).trans ?_
      refine (whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
      refine (congrArg (fun φ => (NDelta.{u} 1 ◁ φ) ≫ uncurry (NMarked.addSteps ()))
        (pairingPairs.module_toBase q s r A)).trans ?_
      refine (whiskerLeft_comp_assoc _ _ _ _).trans ?_
      refine (congrArg (_ ≫ ·)
        (pairingPairs.relabel_uncurry_addSteps _ (by simp [NMarked.keepFst]))).trans ?_
      exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, promotedLifts.toDomain_sndVar, ← ι₁_comp_assoc, hℓ, h₁₁, h₂₀]
  · rw [Category.assoc, ← hE₁]
    refine ha.areNaturallyEquivalentOver_end ℓ hEc (hEs.trans ?_) ?_ ?_
    · rw [hℓb, nervePairArrow_whiskerLeft]
      exact (congrArg arrowHomotopy (Category.assoc _ _ _).symm).trans
        (swap_uncurry_transformationArrow MarkedFin.mergePromoted _)
    · rw [← Category.assoc (ℓ ▷ Δ[1]), hℓ, h₁r, hEr]
    · rw [← ι₀_comp_assoc, hℓ, hE₀, h₁₀]

end InfinityCat
