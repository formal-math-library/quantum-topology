import Canon.FurtherTheory.RelativeTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.BalancedFunctors
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CoconeFunctors
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.UniversalFunctors

/-!
# Universal balanced functors are colimits of the bar construction

Let `M` and `N` be infinity-categories tensored over `A` from the right and from the left, and let
`Q` be a class of infinity-categories with small colimits. A balanced functor on `M ×_A N` is
universal among those with values in `Q` exactly when it comes from a colimit of the bar construction
in the infinity-category of infinity-categories in `Q` and cocontinuous functors.

## Main results

* `InfinityCat.BarRealization.IsBarConstruction.universal_balanced_iff`

See more: Lurie, *Higher Algebra*, Section 4.8.4.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet Limits
open MonoidalClosed (pre)
open FurtherTheory FurtherTheory.StableRelativeTensor FurtherTheorems.SmallTensor

namespace InfinityCat.BarRealization

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {Q : SSet.{u} → Prop}
  {B : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u}}
  {θ : pullback r l ⟶ catElements B}

/-- **The geometric realisation of the bar construction.** Let `M` and `N` be tensored over `A` from
the right and from the left, the latter by an action that preserves small colimits in each variable,
and let `B` be their bar construction in a class `Q` of infinity-categories with small colimits.
Then a functor `P` from `M ×_A N` to `T` is universal among the balanced functors to
infinity-categories in `Q` that preserve small colimits in each variable exactly when `T` is a
colimit of `B`, by a cocone whose functor `i` out of the elements of `B` is `P` on `M ×_A N`. -/
theorem IsBarConstruction.universal_balanced_iff (h : IsBarConstruction.{w} p r l Q B θ)
    (hQ : ∀ E : SSet.{u}, Q E → ∃ _ : Quasicategory E, SSet.IsCocomplete.{w} E)
    (hQ' : ∀ E : SSet.{u}, Q E → ∀ n : ℕ, Q ((ihom Δ[n]).obj E))
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l)
    (hla : ∀ t, IsActionFunctor p l t → PreservesColimitsInEachVariable.{w} t)
    {T : CatObj.{u}} (hT : CoherentNerve.vertexOf (C := CatObj.{u}) T ∈
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌))
    (P : pullback r l ⟶ T.carrier) :
    (diagramVertex P ∈ balancedWithin (barToBase p r l) (barEnds p r l)
        (fun H => PreservesColimitsInEachVariable.{w} H) ∧
      ∀ E : SSet.{u}, Q E → IsEquivalenceBetween ((pre P).app E) (cocontinuousMaps.{w} T.carrier E)
        (balancedWithin (barToBase p r l) (barEnds p r l)
          fun H => PreservesColimitsInEachVariable.{w} H)) ↔
      ∃ (i : catElements B ⟶ T.carrier) (hi : InvertsTransport _ i),
        AreNaturallyEquivalent P (θ ≫ i) ∧
          ∃ c : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⊗ Δ[1] ⟶
              (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1}),
            c ≫ (edgeSubcomplex _ _).ι = mapCocone B i hi ∧ IsColimitCocone c ⟨_, hT⟩ := by
  obtain ⟨t, ht⟩ := exists_isActionFunctor_of_isLeftTensored hl
  have hrp := RightTensored.isCoCartesianFibration hr
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have hrc := RightTensored.isCoCartesianEdge_map hr
  have hbar := (isCoCartesianFibration_and_components hp hrp hl.isCoCartesianFibration hrc
    hl.isCoCartesianEdge_map hl.isIsofibration).1
  have := InfinityCat.quasicategory_nDelta_one.{u}
  have := hbar.1
  have := quasicategory_of_innerFibration (barToBase p r l)
  refine universal_iff_exists_isColimitCocone hQ hQ' (Subcomplex.lift_ι B h.range_le)
    (fun E _ a b hab ha => mem_balancedWithin_of_vertexIso _ _ hab ha) (fun E hE => ?_) hT P
  obtain ⟨_, -⟩ := hQ E hE
  exact isEquivalenceBetween_pre_balanced hp hrp hl.isCoCartesianFibration hrc
    hl.isCoCartesianEdge_map hl.isIsofibration (isEquivalence_barEnds_of_isLeftTensored hrp hl) ht
    (hla t ht) (fun e => ((edge_mem_cocontinuousEdges (e.map B)).1
      (edge_mem_of_mem_edgeSubcomplex (h.range_le _ ⟨_, rfl⟩))).2.2)
    h.comp_proj h.isCoCartesianEdge_app fun n => h.universal n E hE

end InfinityCat.BarRealization
