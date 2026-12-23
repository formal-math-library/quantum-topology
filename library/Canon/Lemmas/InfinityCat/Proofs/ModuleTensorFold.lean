import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianProj
import Canon.Lemmas.InfinityCat.Proofs.FoldBarDiagram
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorRealisation

/-!
# Transports along the fold compute relative tensor products

Let `X` be an object of `Mod_A(C)^⊗` over `⟨2⟩` and `e` a transport from it along the fold of
two points, over the identity of `A`.  The values of `e` at the semi-inert maps over `⟨1⟩` form a
colimit cone on the bar construction of `X`, so every object equivalent to the underlying object
of the end of `e` is the relative tensor product `M ⊗_A N` (compare Lurie, *Higher algebra*,
Theorem 4.5.2.1).

## Main results

* `InfinityCat.exists_isRelativeTensorProduct_of_fold`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver InfinityCat.KanExtension InfinityCat.commutativeModules

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The values of a module simplex at a point depend on the simplex and the point alone. -/
theorem CommutativeModuleSimplex.map_app_eq_of_eq {n : SimplexCategory}
    {x y : CommutativeModuleSimplex q n} (h : x = y) {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).obj Δ)
    (p' : (matchedPairs y.chain semiInertArrows.source : SSet.{u}).obj Δ) (hp : p.1 = p'.1) :
    x.map.app Δ p = y.map.app Δ p' := by
  subst h
  rw [Subtype.ext hp]

/-- The bar construction of the pair of modules of a vertex of a simplex is the restriction of
the simplex along the semi-inert maps of the bar construction at that vertex. -/
theorem nerveMap_comp_toNerve_eq_bar
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) {n : ℕ}
    {σ : ComposableArrows FinPtd.{u} n} (e : CommutativeModuleSimplex q ⦋n⦌)
    (he : e.chain = SSet.yonedaEquiv.symm σ) (α : ⦋0⦌ ⟶ ⦋n⦌) (hX : X.1.1 = e.restrict α)
    (Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ SemiInertOver σ) (hlev : ∀ Δ, lev (Φ.obj Δ) = α.toOrderHom 0)
    (hΦ : Φ ⋙ toArrows σ = DeltaN.bar.{u}.op ⋙ DeltaN.cutArrow.{u}) :
    nerveMap Φ ≫ e.toNerve he =
      NDelta.bar ≫ bimodulePair q A X ≫ Limits.pullback.snd (NDelta.cut.{u} 1) q := by
  refine Eq.trans ?_ (congrArg (NDelta.bar ≫ ·) (Limits.pullback.lift_snd _ _ _)).symm
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let p := (bimodulePairShape q A X).app m ((NDelta.bar).app m z)
  let p' : (matchedPairs (e.restrict α).chain semiInertArrows.source : SSet.{u}).obj m :=
    ⟨p.1, (congrArg (fun φ ↦ p.1 ∈ (matchedPairs φ semiInertArrows.source).obj m)
      (congrArg CommutativeModuleSimplex.chain hX)).mp p.2⟩
  refine Eq.trans ?_ (CommutativeModuleSimplex.map_app_eq_of_eq hX p p' rfl).symm
  refine congrArg (e.map.app m) (Subtype.ext (Prod.ext ?_ ?_))
  · induction m using Opposite.rec with | op k =>
    induction k using SimplexCategory.rec with | _ l =>
    refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    exact (hlev _).trans rfl
  · exact congrArg (fun F ↦ (nerveMap F).app m z) hΦ

namespace SemiInertOver

/-- The bar construction below the fold, as semi-inert maps. -/
abbrev foldBarMaps : (DeltaN.{u} 1)ᵒᵖ ⥤ SemiInertOver foldChain.{u} :=
  foldBar ⋙ CostructuredArrow.proj (ObjectProperty.ι IsStartPart) _ ⋙ ObjectProperty.ι _

/-- The semi-inert maps of the bar construction below the fold are those of the bar
construction. -/
theorem foldBarMaps_toArrows :
    foldBarMaps.{u} ⋙ toArrows foldChain = DeltaN.bar.{u}.op ⋙ DeltaN.cutArrow.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (foldChain.map_id 0) rfl))

end SemiInertOver

/-- **A transport along the fold computes the relative tensor product.** -/
theorem exists_isRelativeTensorProduct_of_fold [IsSymmetricMonoidal q]
    (hq : HasColimitsOfShape (NDelta.{u} 1) (fibre q (NFin.pt 1) : SSet.{u}))
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (e : (commutativeModules q) _⦋1⦌) (hX : (commutativeModules q).δ 1 e = X.1.1)
    (hech : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm foldChain.{u})
    (halg : CommutativeModuleSimplex.algebra e = SSet.const A)
    (ht : LabelledSemiInert.IsTransport q (edgeFamily q e))
    (x y : (fibre q (NFin.pt 1) : SSet.{u}) _⦋0⦌)
    (hx : x.1 = (CommutativeModuleSimplex.toNerve e hech).app (op ⦋0⦌)
      (ComposableArrows.mk₀ foldTop.{u}))
    (v : Edge x y) (hv : IsInvertibleEdge v) :
    ∃ z, IsRelativeTensorProduct (Limits.pullback.fst (NDelta.cut.{u} 1) q)
        (bimodulePair q A X) z ∧
      (Limits.pullback.snd (NDelta.cut.{u} 1) q).app _ z.1 = y.1 := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  let G : nerve (SemiInertOver foldChain.{u}) ⟶ C := CommutativeModuleSimplex.toNerve e hech
  have hG : IsInertPreserving foldChain q G :=
    CommutativeModuleSimplex.isInertPreserving_toNerve e hech
  have hnull : ∀ m (z : (nerve (SemiInertOver foldChain.{u})).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver foldChain.{u}) m.unop.len).obj t)) →
        G.app m z = (algebraPart (σ := foldChain.{u}) (SSet.const A)).app m z := fun m z hz ↦
    (CommutativeModuleSimplex.toNerve_of_isNull e hech z hz).trans (by rw [halg])
  have hcol := LabelledSemiInert.isColimitOver_cone_of_isTransport exists_foldChain_map hG A hnull
    ((commutativeModules.isTransport_toNerve_iff e hech).2 ht) foldTop not_isStartPart_foldTop
  let cn : Join (Below IsStartPart foldTop.{u}) (Fin 1) ⥤ SemiInertOver foldChain.{u} :=
    cone IsStartPart (ComposableArrows.mk₀ foldTop)
  refine exists_isRelativeTensorProduct_of_isColimitOver hq X foldBar isCofinal_nerveMap_foldBar
    (cn ⋙ ObjectProperty.ι _ ⋙ Comma.snd foldChain (𝟭 FinPtd.{u})) rfl
    (fun Δ i ↦ Option.some_ne_none (0 : Fin 1)) (nerveMap cn ≫ G) ?_ hcol ?_ x y
    (hx.trans ?_) v hv
  · rw [Category.assoc, hG.1]
    rfl
  · refine Eq.trans ?_ (nerveMap_comp_toNerve_eq_bar X e hech (SimplexCategory.δ 1) hX.symm
      foldBarMaps (fun _ ↦ rfl) foldBarMaps_toArrows)
    rfl
  · exact congrArg (G.app _) (ComposableArrows.ext₀ rfl)

end InfinityCat
