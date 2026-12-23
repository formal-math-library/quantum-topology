import Canon.Lemmas.InfinityCat.ModuleCategory.FoldColimits
import Canon.Lemmas.InfinityCat.ModuleCategory.Values

/-!
# Left modules among presentable infinity-categories

The tensor products of presentable infinity-categories stand for functors that preserve colimits in
each variable, so the left-tensored infinity-category of a module is presentably left tensored.

## Main results

* `InfinityCat.IsModuleCategory.isPresentablyLeftTensored`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits

noncomputable section

namespace InfinityCat

open coCartesianArrowsOver

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  [IsDeltaMonoidal 1 (pullback.snd q (NDelta.cut.{u + 1} 1))]
  {A : NDelta.{u + 1} 1 ⟶ pullback q (NDelta.cut.{u + 1} 1)}
  {N : NDelta.{u + 1} 1 ⟶ (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
  {T M : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T}

/-- **A left module among presentable infinity-categories is presentably left tensored.** -/
theorem IsModuleCategory.isPresentablyLeftTensored (hq : IsCoCartesianFibration q)
    (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
    (hN : IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) A N)
    (h : IsModuleCategory (moduleDiagram q U N) p r) : IsPresentablyLeftTensored.{w} p r := by
  let I : Fin 1 → SimplexCategory := fun _ => ⦋2⦌
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) := by
    ext i
    fin_cases i
    rfl
  -- the three edges of the family `(A, M)`
  have h₀ := IsLeftModuleObject.isCoCartesianEdge_of_cell hq hU I (fun _ => (0 : Fin 2))
    (s := (edgeAt (N ≫ Subcomplex.ι _) (NDelta.corolla 1)).edge)
    (selfTensored.isCoCartesianEdge_vertex _) ((hN.snd_app_edgeAt 1).trans
      (congrArg (fun φ : DeltaN.corolla.{u + 1} 1 ⟶ DeltaN.of I => (nerve.edgeMk φ.op).edge)
        (funext fun k => by
          ext i : 3
          fin_cases i <;> rfl)))
  have h₁ := hN.isCoCartesianEdge_last 1
  rw [NDelta.lastVertexEdge, hδ] at h₁
  have h₁ := IsLeftModuleObject.isCoCartesianEdge_of_cell hq hU I (fun _ => (1 : Fin 2)) h₁.1 h₁.2
  have h₂ : PrLTensor.proj.{w, u}.app _ ((((NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).map
      (N ≫ selfTensored.source _)).map (pullback.fst _ _ ≫ U)).edge) =
        (NFin.fold.{u + 1} 2).edge := by
    let e := (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (1 : Fin 2))).edge
    refine (congrArg (fun φ : pullback q (NDelta.cut.{u + 1} 1) ⟶ NFin.{u + 1} => φ.app _
      ((N ≫ selfTensored.source _).app _ e)) (show (pullback.fst _ _ ≫ U) ≫ PrLTensor.proj.{w, u} =
        pullback.snd q (NDelta.cut.{u + 1} 1) ≫ NDelta.cut 1 by
          rw [Category.assoc, hU.1, pullback.condition])).trans ?_
    refine (congrArg (fun φ : NDelta.{u + 1} 1 ⟶ NDelta 1 => (NDelta.cut.{u + 1} 1).app _
      (φ.app _ e)) hN.comp_arrowEnd_zero).trans ?_
    refine (congrArg _ (nerveMap_app_mk₁ _ _)).trans ((nerveMap_app_mk₁ _ _).trans
      (congrArg ComposableArrows.mk₁ ?_))
    funext j
    fin_cases j <;> rfl
  obtain ⟨α, μ, hα, hμ, hT⟩ := h.exists_action
  have hx : PrLTensor.proj.{w, u}.app _ ((pullback.fst _ _ ≫ U).app _
      ((N ≫ selfTensored.source _).app _ (NDelta.corolla 1))) = NFin.pt 2 :=
    IsLeftModuleObject.proj_app_of_pt hU I ((congrArg (fun φ : NDelta.{u + 1} 1 ⟶ NDelta 1 =>
      φ.app _ (NDelta.corolla 1)) hN.comp_arrowEnd_zero).trans (ComposableArrows.ext₀ rfl))
  let g₀ := (edgeAt (N ≫ Subcomplex.ι _) (NDelta.corolla 1)).map (pullback.fst _ _ ≫ U)
  let g₁ := ((NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).map
    (N ≫ selfTensored.source _)).map (pullback.fst _ _ ≫ U)
  let g₂ := ((NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).map
    (N ≫ selfTensored.source _)).map (pullback.fst _ _ ≫ U)
  obtain ⟨_, hP⟩ := PrLTensor.isPresentable_of_rho hx g₁ h₁.1 h₁.2
  obtain ⟨_, _, ν, hμν, hνμ⟩ := id hμ
  refine ⟨h.1, ⟨inferInstance, hμ.isPresentable_iff.1 hP⟩, fun T hT' => ?_⟩
  obtain ⟨_, _, β, hαβ, hβα⟩ := id hα
  have hν : IsEquivalence ν := ⟨inferInstance, inferInstance, μ, hνμ.symm, hμν.symm⟩
  have hβ : IsEquivalence β := ⟨inferInstance, inferInstance, α, hβα.symm, hαβ.symm⟩
  have hc : ∀ c : Fin 2, (NFin.rho.{u + 1} 2 (DeltaN.cellEquiv I fun _ => c)).edge =
      (NFin.rho.{u + 1} 2 c).edge := fun c =>
    congrArg (fun i : Fin 2 => (NFin.rho.{u + 1} 2 i).edge)
      (Fin.ext (DeltaN.cellEquiv_one I fun _ => c))
  have hm := PrLTensor.preservesColimitsInEachVariable_of_fold hx (e₀ := g₀) (e₁ := g₁) (f := g₂)
    h₀.1 h₁.1 (h₀.2.trans (hc 0)) (h₁.2.trans (hc 1)) h₂ (m := (α ⊗ₘ μ) ≫ T ≫ ν) (by
      have e := ((hT T).1 hT').comp_right ν
      have e' := hμν.comp_left (functorUnder q U
        ((NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).map (N ≫ selfTensored.source _)))
      rw [Category.assoc] at e
      rw [Category.comp_id] at e'
      exact (e'.trans e).symm)
  refine FurtherTheory.ModuleAlong.preservesColimitsInEachVariable_of_comp hν
    hβ.preservesSmallColimits hν.preservesSmallColimits hm ?_
  have e := ((hβα.comp_left (fst _ _)).prod_lift (hνμ.comp_left (snd _ _))).comp_right (T ≫ ν)
  rw [Category.comp_id, Category.comp_id] at e
  exact e.symm

end InfinityCat
