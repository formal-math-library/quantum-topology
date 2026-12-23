/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.OfValues
import Canon.Lemmas.InfinityCat.PartlyMarked.PairOfModules
import Canon.Lemmas.InfinityCat.PartlyMarked.PairReading
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.Operations
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.PairSegal
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.PresentableLift
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.PresentableMembers

/-!
# Two modules as an object over two points

Presentable modules `N` and `M` over a presentably symmetric monoidal infinity-category are an
object over `⟨2⟩` of the modules over a commutative algebra among presentable infinity-categories:
its values at the semi-inert maps out of `⟨2⟩` are the fibres of the family of the two modules over
the finite sets with some of two marked points.

## Main results

* `InfinityCat.PrLTensor.exists_pair_isReading`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}

/-- **Two presentable modules are an object over `⟨2⟩`.** -/
theorem PrLTensor.exists_pair_isReading
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM) :
    ∃ (B : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
      (c : catElements (PrLTensor.algebraDiagram B) ⟶ V)
      (X : (commutativeModulesOver PrLTensor.proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
      (hX : (commutativeModulesOver.proj PrLTensor.proj.{w, u} B).app _ X = NFin.pt 2)
      (m : catElements (PrLTensor.markedDiagram X hX (id : Fin 2 → Fin 2)) ⟶
        modulePairs sN rN sM rM),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) q c ∧
        PrLTensor.IsReading X hX id q c (bilinearDomain.toBase sN rN sM rM)
          (bilinearDomain.toAlgebra sN rN sM rM) m := by
  obtain ⟨hs, hV⟩ := id hq
  let F := PartlyMarked.pairFamily hN.1 hM.1
  obtain ⟨t, f, ht, hi, hf⟩ := PartlyMarked.exists_lift.{w} (SemiInertFrom.toPartlyMarked 2)
    SemiInertFrom.placeEquiv (fun g x => SemiInertFrom.right_placeEquiv g x)
    F.isCoCartesianFibration (F.isPresentable_member hq hN hM)
    (fun _ _ => F.isEquivalence_members hN.1 hM.1) fun d c h G H hG hH => by
      rcases c with _ | a
      · exact PartlyMarked.isOperation_none hs hV F.isCoCartesianFibration F.toAlgebra_comp
          F.isCoCartesianEdge_toAlgebra F.isPullback_ofAlgebra F.ofAlgebra_toAlgebra h hH hG
      · fin_cases a
        · exact PartlyMarked.isOperation_some hs hV hN F.isCoCartesianFibration F.toAlgebra_comp
            F.isCoCartesianEdge_toAlgebra F.isPullback_ofAlgebra F.ofAlgebra_toAlgebra
            F.isPullback_ofFst F.ofFst_toAlgebra h hH hG
        · exact PartlyMarked.isOperation_some hs hV hM F.isCoCartesianFibration F.toAlgebra_comp
            F.isCoCartesianEdge_toAlgebra F.isPullback_ofAlgebra F.ofAlgebra_toAlgebra
            F.isPullback_ofSnd F.ofSnd_toAlgebra h hH hG
  obtain ⟨B, X, hX, h⟩ := PrLTensor.exists_valuesDiagram_eq t ht hi
  obtain ⟨f', hf'⟩ : ∃ f', IsClassifyingEquivalence
      (PrLTensor.valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of.{u} 2)) X hX)
      (pullback.snd F.proj (nerveMap (SemiInertFrom.toPartlyMarked 2))) f' := by
    rw [h]
    exact ⟨f, hf⟩
  obtain ⟨c, m, hc, hm, -⟩ := F.exists_isReading hs hf'
  exact ⟨B, c, X, hX, m, hc, hm⟩

end InfinityCat
