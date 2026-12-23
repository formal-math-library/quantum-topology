import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.LevelUniversal

/-!
# Functors out of coCartesian edges of presentable infinity-categories

A coCartesian edge over the fold map in the operad of presentable infinity-categories is a universal
functor of several variables out of its source: composition with it is an equivalence from the
functors that preserve small colimits to those that preserve them separately in each variable.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main results

* `InfinityCat.PrLTensor.isEquivalenceBetween_of_isCoCartesianEdge`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

section Fold

variable {n : ℕ} (C : Fin n → PresentableObj.{w, u}) {T : PresentableObj.{w, u}}
  (g : piSSet (fun i => (C i).carrier) ⟶ T.carrier)

/-- A functor of several variables, as an operation over the fold map. -/
def foldOperation (j : Fin 1) :
    piSSet (fun i : {i : Fin n // FinPtd.fold.{u} n i = some j} => (C i.1).carrier) ⟶ T.carrier :=
  piSSetLift (X := fun i => (C i).carrier) (fun i => piSSetProj
    (X := fun i : {i : Fin n // FinPtd.fold.{u} n i = some j} => (C i.1).carrier)
      ⟨i, congrArg some (Subsingleton.elim _ j)⟩) ≫ g

variable {g}

theorem isUniversalMultilinear_foldOperation
    (hg : IsUniversalMultilinear.{w} (Y := fun _ : Unit => T.carrier) (piSSetLift fun _ => g))
    (j : Fin 1) : IsUniversalMultilinear.{w} (Y := fun _ : Unit => T.carrier)
      (piSSetLift fun _ => foldOperation C g j) := by
  let σ (i : Fin n) : {i : Fin n // FinPtd.fold.{u} n i = some j} :=
    ⟨i, congrArg some (Subsingleton.elim _ j)⟩
  have hσ : Function.Bijective σ :=
    ⟨fun i i' h => congrArg Subtype.val h, fun i => ⟨i.1, Subtype.ext rfl⟩⟩
  refine (congrArg (fun r => IsUniversalMultilinear.{w} r) (piSSet_hom_ext fun k => ?_)).mp
    ((isUniversalMultilinear_reindex.{w} (X := fun i : {i : Fin n // FinPtd.fold.{u} n i =
      some j} => (C i.1).carrier) hσ).comp hg)
  rw [Category.assoc, piSSetLift_proj, piSSetLift_proj]
  rfl

/-- A universal functor of several variables is a universal morphism of families over the fold
map. -/
theorem exists_isUniversalHom_fold
    (hg : IsUniversalMultilinear.{w} (Y := fun _ : Unit => T.carrier) (piSSetLift fun _ => g)) :
    ∃ e : (show subcategory.{w, u}.Obj from ⟨n, C⟩) ⟶ single T,
      IsUniversalHom e ∧ CatFamily.index e.1 = FinPtd.fold.{u} n ∧
      CatFamily.productHom (show toCatFamily ⟨n, C⟩ ⟶ toCatFamily (single T) from e.1) =
        g ≫ piSSetLift (X := (toCatFamily (single T)).member) fun _ => 𝟙 _ := by
  refine ⟨familyHom C (fun _ : Fin 1 => T) (FinPtd.fold.{u} n) (foldOperation C g)
    fun j => (isUniversalMultilinear_foldOperation C hg j).preservesColimitsSeparately
      T.hasColimitsOfShape, fun j => ?_, rfl, ?_⟩
  · refine (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_).mp
      (isUniversalMultilinear_foldOperation C hg j)
    exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
      (X := toCatFamily ⟨n, C⟩) (Y := toCatFamily ⟨1, fun _ => T⟩) (FinPtd.fold.{u} n)
        (foldOperation C g) j).symm)
  · refine piSSet_hom_ext fun k => ?_
    refine (piSSetLift_proj _ k).trans ?_
    refine (congrArg (_ ≫ ·) (CatFamily.operation_homMk (X := toCatFamily ⟨n, C⟩)
      (Y := toCatFamily ⟨1, fun _ => T⟩) (FinPtd.fold.{u} n) (foldOperation C g) k)).trans ?_
    rfl

end Fold

/-- **A coCartesian edge over the fold map is a universal functor of several variables**: functors
out of its target that preserve small colimits are functors out of the product of its source that
preserve them separately in each variable. -/
theorem isEquivalenceBetween_of_isCoCartesianEdge {n : ℕ} {x y : PrLTensor.{w, w + 1} _⦋0⦌}
    (e : Edge x y) (he : IsCoCartesianEdge proj.{w, w + 1} e.edge)
    (hp : proj.{w, w + 1}.app _ e.edge = (NFin.fold.{w + 2} n).edge) {E : SSet.{w + 1}}
    (hE : BarRealization.IsCocompleteCategory.{w} E) :
    IsEquivalenceBetween ((pre (CatInfty.functor (e.map toCatInfty)).hom).app E)
      (cocontinuousMaps.{w} _ E)
      {F | PreservesColimitsSeparately.{w} (X := (toCatFamily (vertexFamily x)).member)
        (homOfVertex F)} := by
  obtain ⟨_, hE⟩ := hE
  have hE' : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hE hK
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨⟨n', C⟩, ⟨m', D⟩, f, rfl⟩ := exists_eq_homEdge s
  have h := (proj_app_edge_ofNerve _).symm.trans hp
  obtain rfl : n' = n := congrArg (fun z : ComposableArrows FinPtd.{w + 2} 1 => (z.obj 0).card) h
  obtain rfl : m' = 1 := congrArg (fun z : ComposableArrows FinPtd.{w + 2} 1 => (z.obj 1).card) h
  obtain ⟨T, g, hg⟩ := exists_isUniversalMultilinear hasUniversalBilinearMaps.{w, w + 1}
    hasUniversalObject.{w} (Fin n') C
  obtain ⟨e, he', hi, hge⟩ := exists_isUniversalHom_fold C hg
  let e₀ : Edge (X := PrLTensor.{w, w + 1}) (PrLTensor.{w, w + 1}.δ 1 (homEdge f))
      (PrLTensor.{w, w + 1}.δ 0 (homEdge e)) :=
    Edge.mk (homEdge e) ((δ_one_homEdge e).trans (δ_one_homEdge f).symm) rfl
  obtain ⟨_, s, -, hs, hiso⟩ := IsCoCartesianEdge.exists_comparison (p := proj.{w, w + 1})
    (e := e₀) (isCoCartesianEdge_of_isUniversalHom e he') (e₁ := Edge.mk (homEdge f) rfl rfl) he
    ((proj_app_edge_ofNerve e).trans ((congrArg (fun α => ComposableArrows.mk₁
      (X₀ := FinPtd.of.{w + 2} n') (X₁ := FinPtd.of 1) α) hi).trans hp.symm))
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₀ s _).2 hs
  have hs' : IsInvertibleEdge (s.map toCatInfty) :=
    ((isInvertibleEdge_iff_edge s).2 ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hiso)).map
      toCatInfty
  let δ : T.carrier ⟶ piSSet (toCatFamily (single T)).member := piSSetLift fun _ => 𝟙 _
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  have hc := CatTransfer.areNaturallyEquivalent_functor_compStruct (c.map toCatInfty)
  have key : (CatInfty.functor (e₀.map toCatInfty)).hom ≫
      (CatInfty.functor (s.map toCatInfty)).hom = g ≫ δ ≫
          (CatInfty.functor (s.map toCatInfty)).hom :=
    (congrArg (· ≫ (CatInfty.functor (s.map toCatInfty)).hom)
      ((mapOf_toCatInfty_homEdge e).trans hge)).trans (Category.assoc g δ _)
  have hε : IsEquivalence (δ ≫ (CatInfty.functor (s.map toCatInfty)).hom) :=
    (isEquivalence_of_isIso δ).comp (CatTransfer.isEquivalence_functor hs')
  have := hε.2.1
  have h₁ := BarExistence.isEquivalenceBetween_pre_comp
    (restrictsToEquivalence_of_isEquivalence hE' hε)
    (BarExistence.isEquivalenceBetween_of_isUniversalMultilinear hg hE')
  refine FurtherTheorems.SmallTensor.isEquivalenceBetween_of_areNaturallyEquivalent
    ((key ▸ hc).symm.pre (E := E)) (fun a b hab ha i z => ?_) h₁
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    ((areNaturallyEquivalent_iff_vertexIso.2 ?_).comp_left _)).1 (ha i z)
  have e (v : ((ihom (piSSet (toCatFamily ⟨n', C⟩).member)).obj E) _⦋0⦌) :
      homVertexEquiv _ E (homOfVertex v) = v := SSet.diagramVertex_homOfVertex_eq v
  exact (e a).symm ▸ (e b).symm ▸ hab

end InfinityCat.PrLTensor
