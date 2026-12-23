import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.FoldClasses
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Universal
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases

/-!
# Relative tensor products among presentable infinity-categories are tensor products of modules

Let `f` be an edge of `Mod_B(Pr^L)^⊗` over the active map `⟨2⟩ ⟶ ⟨1⟩`, from the pair of the modules
`N` and `M` to `T`.  If its cocone on the bar construction `(M, B, …, B, N)` is an operadic colimit,
then its functor of pairs exhibits `T` as the tensor product of `M` and `N` over the symmetric
monoidal infinity-category of `B`.

## Main results

* `InfinityCat.PrLTensor.isModuleTensorProduct_of_isOperadicColimit`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory FurtherNotions.MarkedFin InfinityCat.BarRealization
open MonoidalClosed (pre)
open FurtherNotions (IsTransportToFibre)

noncomputable section

namespace InfinityCat.PrLTensor

section Cocone

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {X Y : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌} (f : Edge X Y)
  (hf : (commutativeModulesOver.proj proj.{w, u} B).app _ f.edge = (NFin.fold 2).edge)

/-- The values of an edge lie over the targets of the semi-inert maps. -/
theorem foldValues_comp_proj : foldValues f hf ≫ proj.{w, u} =
    liftedNerveMap (SemiInertOver.changeUniverse _ ⋙ SemiInertOver.toArrows _) ≫
      semiInertArrows.target :=
  (Category.assoc _ _ _).trans (congrArg (liftedNerveMap (SemiInertOver.changeUniverse _) ≫ ·)
    (commutativeModules.valueMap_comp _ _ _))

/-- The cocone of the steps lies over active maps. -/
theorem exists_fold_liftedCocone (k : (NDelta.{u} 1) _⦋0⦌) :
    ∃ n, proj.{w, u}.app _ (SSet.yonedaEquiv
      (lift (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1)) _⦋0⦌)) (𝟙 _) ≫
        liftedCocone (foldValues f hf) (nerveHomotopy SemiInertFrom.stepsToPoint))) =
          (NFin.fold n).edge := by
  have h := congrArg (fun φ => SSet.yonedaEquiv
    (lift (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1)) _⦋0⦌)) (𝟙 _) ≫
      liftedTime _ ≫ SSet.uliftFunctor.{u + 1, u}.map
        (nerveHomotopy SemiInertFrom.stepsToPoint) ≫ φ)) (foldValues_comp_proj f hf)
  exact ⟨(cutAround.obj (nerveEquiv k)).card + 2, Eq.trans rfl
    (h.trans (ComposableArrows.ext₁ rfl rfl (funext fun _ => rfl)))⟩

end Cocone

/-- The values at the steps are the part of the values of the edge over its source. -/
theorem stepValues_eq {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    {X Y : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
    (hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt 2) (f : Edge X Y)
    (hf : (commutativeModulesOver.proj proj.{w, u} B).app _ f.edge = (NFin.fold 2).edge) :
    SSet.uliftFunctor.{u + 1, u}.map (ι₀ ≫ nerveHomotopy SemiInertFrom.stepsToPoint.{u}) ≫
      foldValues f hf = stepValues X hX := by
  have h : valuesFrom X hX = SSet.uliftFunctor.{u + 1, u}.map (nerveMap SemiInertFrom.inclStart) ≫
      foldValues f hf := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (commutativeModulesOver.valuesOver_map (hf.trans (NFin.fold_edge_eq 2)) hX
      (SimplexCategory.δ 1) f.src_eq
      (SSet.stdSimplex.ext _ _ fun _ => congrArg (SimplexCategory.δ (n := 0) 1)
        (Subsingleton.elim (α := Fin 1) 0 _)) rfl).symm
  have hr : ι₀ ≫ nerveHomotopy SemiInertFrom.stepsToPoint.{u} = nerveMap cutAround ≫
      nerveMap (SemiInertFrom.marked id) ≫ nerveMap SemiInertFrom.inclStart := ι₀_nerveHomotopy _
  rw [hr, stepValues, h, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

variable {B : (operadAlgebras (𝟙 NFin.{w + 2}) proj.{w, w + 1} : SSet.{w + 2}) _⦋0⦌}
  {X Y : (commutativeModulesOver proj.{w, w + 1} B : SSet.{w + 2}) _⦋0⦌}
  (hX : X ∈ (fibre (commutativeModulesOver.proj proj.{w, w + 1} B) (NFin.pt 2)).obj (op ⦋0⦌))
  (hY : Y ∈ (fibre (commutativeModulesOver.proj proj.{w, w + 1} B) (NFin.pt 1)).obj (op ⦋0⦌))
  (f : Edge X Y)
  (hf : (commutativeModulesOver.proj proj.{w, w + 1} B).app _ f.edge = (NFin.fold 2).edge)
  {V N M T : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}} {sN : N ⟶ NMarked.{w + 1} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{w + 1} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{w + 1} Unit} {rT : T ⟶ V}
  {c : catElements (algebraDiagram B) ⟶ V}
  {mX : catElements (markedDiagram X ((vertex_mem_fibre_iff _ _ _).1 hX) (id : Fin 2 → Fin 2)) ⟶
    modulePairs sN rN sM rM}
  {mY : catElements (markedDiagram Y ((vertex_mem_fibre_iff _ _ _).1 hY) fun _ : Unit => 0) ⟶ T}
  {P : modulePairs sN rN sM rM ⟶ T}

/-- **An operadic colimit of the bar construction is a tensor product of modules**: if the cocone of
an edge `f` from a pair of modules to a module is an operadic colimit among presentable
infinity-categories, then the functor `P` of pairs of objects that `f` gives is universal among the
balanced functors that preserve colimits in each variable. -/
theorem isModuleTensorProduct_of_isOperadicColimit
    (hq : ∃ hq, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, hq⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM)
    (hT : IsPresentableCommutativeModule.{w} q sT rT)
    (hmX : IsReading X _ id q c (bilinearDomain.toBase sN rN sM rM)
      (bilinearDomain.toAlgebra sN rN sM rM) mX)
    (hmY : IsReading Y _ (fun _ : Unit => 0) q c sT rT mY)
    (hPr : P ≫ rT = bilinearDomain.toAlgebra sN rN sM rM)
    (hPs : P ≫ sT = bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
    (hPc : ∀ e, IsCoCartesianEdge (bilinearDomain.toBase sN rN sM rM) e →
      IsCoCartesianEdge sT (P.app _ e))
    (hPf : IsFoldFunctor _ _ f hf sT mX mY P)
    (h : IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair proj.{w, w + 1} B ⟨X, hX⟩)
      (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone proj.{w, w + 1} B f hf)
      ((moduleForget proj.{w, w + 1} B).app _ ⟨Y, hY⟩)) :
    IsModuleTensorProduct.{w} q sN rN sM rM sT rT P := by
  have : IsSymmetricMonoidal proj.{w, w + 1} :=
    isSymmetricMonoidal_proj hasUniversalBilinearMaps.{w, w + 1} hasUniversalObject.{w}
  have : Quasicategory (NDelta.{w + 1} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨Q, hQ⟩ := FurtherNotions.bilinearDomain.exists_isBalancedValue (q := q) (sN := sM) (rN := rM)
    (sM := sN) (rM := rN) (sT := sT) (hN := hM.1.comp_eq) (hM := hN.1.comp_eq)
    hT.1.isCoCartesianFibration (P := FurtherNotions.bilinearDomain.swap sM rM sN rN ≫ P) (by
      rw [Category.assoc, hPs, FurtherNotions.bilinearDomain.swap_toBase_assoc,
        FurtherNotions.NMarked.relabel_otherPoint_keepBoth])
  obtain ⟨t, ht, ⟨hψ, htm⟩, i, e, hi, he, hie⟩ := exists_transport_of_isFoldFunctor hN.1.comp_eq
    hM.1.comp_eq hmX.1 hmY.1 hPs hPf hQ (products_foldValues f hf)
    (ψ := products (SSet.uliftFunctor.{w + 2, w + 1}.map
      (ι₀ ≫ nerveHomotopy SemiInertFrom.stepsToPoint) ≫ foldValues f hf)) (Category.assoc _ _ _)
  have hcol := isOperadicColimit_foldValues f hf hX hY h
  have hQu {E : SSet.{w + 1}} (hE : IsCocompleteCategory.{w} E) :
      IsEquivalenceBetween ((pre Q).app E)
        (cocontinuousMaps.{w} (fibre sT (NMarked.pt 0) : SSet.{w + 1}) E)
        {G | IsBalancedCocontinuous.{w} (associativeMonoidal q)
          (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
          (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) (homOfVertex G)} := by
    have := hE.1
    have (ψ : SSet.uliftFunctor.{w + 2, w + 1}.obj (NDelta.{w + 1} 1) ⟶ CatInfty.{w + 1}) :
        Quasicategory (catElements ψ) :=
      have := (isCoCartesianFibration_catElementsProj ψ).1
      quasicategory_of_innerFibration (catElements.proj ψ)
    have := ((bilinearDomain.isCoCartesianFibration_toBase hM.1.comp_eq
      hM.1.isCoCartesianFibration hM.1.isCoCartesianEdge_map hN.1).of_isPullback
        (FurtherNotions.bilinearDomain.isPullback_ofBar q sM rM sN rN hM.1.comp_eq hN.1.comp_eq)).1
    have := quasicategory_of_innerFibration (FurtherNotions.bilinearDomain.bar.toDelta q sM rM sN rN
      hM.1.comp_eq hN.1.comp_eq)
    have hu := isEquivalenceBetween_of_isTransportToFibre (small_NDelta_obj 1)
      (NDelta.pt fun _ => ⦋0⦌) (G := foldValues f hf)
      (τ := nerveHomotopy SemiInertFrom.stepsToPoint) (s := nerveEquiv.symm SemiInertFrom.foldPoint)
      ((ι₁_nerveHomotopy _).trans (nerveMap_const _)) hcol (exists_fold_liftedCocone f hf) hi hE
    exact isEquivalenceBetween_pre_of_square ht.isEquivalence he hie
      (fun F => hmX.isBalancedCocontinuous_iff hN.1 hM.1 (stepValues_eq _ f hf) ht htm F)
      (fun h => inverts_and_separately_of_areNaturallyEquivalent _ h) hu
  have hQb : IsBalancedCocontinuous.{w} (associativeMonoidal q)
      (rightRestrictionToMonoidal q sM rM hM.1.comp_eq)
      (commutativeModuleRestrictionToMonoidal q sN rN hN.1.comp_eq) Q := by
    have hTq := isCocompleteCategory_underlying hT
    have := hTq.1
    have h := SatakeTheory.app_mem_of_isEquivalenceBetween (hQu hTq) (x := diagramVertex (𝟙 _))
      ((congrArg PreservesSmallColimits.{w} (homOfVertex_diagramVertex_eq _)).mpr
        (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits)
    rw [pre_app_diagramVertex, Category.comp_id] at h
    exact (congrArg _ (homOfVertex_diagramVertex_eq Q)).mp h
  refine ⟨hq, hN, hM, hT, ⟨hPr, hPs, hPc⟩, Q, hQ.of_swap, hQb, fun E hE hs => ?_⟩
  have h := hQu (E := E) ⟨hE, hs⟩
  simp only [← homVertexEquiv_symm_eq_homOfVertex] at h
  exact h

end InfinityCat.PrLTensor
