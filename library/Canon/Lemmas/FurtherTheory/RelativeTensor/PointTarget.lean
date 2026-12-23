import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# When the point is universal among balanced functors

Every functor from a two-sided bar construction to the point is balanced.  If all balanced functors
to an infinity-category with small colimits have initial values, restriction along it is an
equivalence.

## Main results

* `FurtherTheory.isBalancedCocontinuous_toPoint`
* `FurtherTheory.isEquivalence_balancedRestriction_toPoint`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

/-- An infinity-category with small colimits has an initial object. -/
theorem exists_isHomInitial_of_hasSmallColimits {E : SSet.{u}} (hE : HasSmallColimits.{w} E) :
    ∃ z : E _⦋0⦌, IsHomInitial E z := by
  have hK := SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))
  obtain ⟨c, hc⟩ := hE _ (fun n => by
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun x => x.2⟩
    infer_instance) (hK.to E)
  exact ⟨coconeApex c, (isColimitCocone_iff_isHomInitial_of_isInitial hK _ c).1 hc⟩

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- Every functor from a bar construction to the point is balanced. -/
theorem isBalancedCocontinuous_toPoint (P : pullback r l ⟶ nerve PUnit.{u + 1}) :
    IsBalancedCocontinuous.{w} p r l P := by
  have hT := ZeroCategory.isTerminalPoint.{u}
  refine ⟨fun s _ => ?_, hT.from _, ZeroCategory.preservesColimitsInEachVariable _, ?_⟩
  · refine isInvertibleEdge_of_edge_eq
      (f := Edge.id ((nerve PUnit.{u + 1}).δ 1 (P.app _ s))) ?_ (isInvertibleEdge_id _)
    exact SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
  · rw [hT.hom_ext (_ ≫ P) (barEnds _ _ _ ≫ hT.from _)]
    exact areNaturallyEquivalent_refl _

/-- **When balanced functors have initial values, the point is universal.** -/
theorem isEquivalence_balancedRestriction_toPoint (P : pullback r l ⟶ nerve PUnit.{u + 1})
    {E : SSet.{u}} [Quasicategory E] (hE : HasSmallColimits.{w} E)
    (h : ∀ G : pullback r l ⟶ E, IsBalancedCocontinuous.{w} p r l G →
      ∀ v, IsHomInitial E (G.app (op ⦋0⦌) v)) :
    InfinityCat.IsEquivalence
      (balancedRestriction (isBalancedCocontinuous_toPoint.{w} (p := p) P) E) := by
  let hP := isBalancedCocontinuous_toPoint.{w} (p := p) P
  obtain ⟨z, hz⟩ := exists_isHomInitial_of_hasSmallColimits hE
  have hc : SSet.PreservesSmallColimits.{w} (SSet.const z : nerve PUnit.{u + 1} ⟶ E) :=
    preservesSmallColimits_const_of_isHomInitial hz
  let x : (cocontinuousFunctors.{w} (nerve PUnit.{u + 1}) E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E (SSet.const z), (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  refine isEquivalence_of_initialValued ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩
    ⟨((balancedRestriction hP E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((balancedRestriction hP E).app _ x).2⟩
    (fun F hF a => ?_) (fun F hF b => h _ hF b) (balancedRestriction hP E)
  exact isHomInitial_app_of_preservesSmallColimits
    ((mem_cocontinuousFunctors_iff F).1 ((vertex_mem_fullSubcomplex_iff _).2 hF))
    (isZeroVertex_of_isTerminal ZeroCategory.isTerminalPoint a).1

end FurtherTheory
