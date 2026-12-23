import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits

/-!
# Bar constructions and linear functors

A functor linear over `A` between right modules gives a map of their bar constructions with a
left module.  If its functor of underlying infinity-categories preserves colimits, balanced
functors pull back to balanced functors.

## Main results

* `FurtherTheory.moduleBarMap`: the map of bar constructions.
* `FurtherTheory.isBalancedCocontinuous_moduleBarMap_comp`: balanced functors pull back.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

variable {A M M' N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A}

/-- In a coCartesian fibration over `N(Δᵒᵖ)` every object has a coCartesian edge to one over
`[0]`. -/
theorem exists_isCoCartesianEdge_zero {φ : M ⟶ NDelta.{u} 1} (hφ : IsCoCartesianFibration φ)
    (x : M _⦋0⦌) : ∃ (y : (fibre φ (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) (e : Edge x y.1),
      IsCoCartesianEdge φ e.edge := by
  let o : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let g : nerveEquiv (φ.app _ x) ⟶ nerveEquiv o :=
    (show (nerveEquiv o).unop ⟶ (nerveEquiv (φ.app _ x)).unop from fun k =>
      SimplexCategory.const _ _ 0).op
  obtain ⟨y, e, hpe, he⟩ := hφ.exists_edge x g
  refine ⟨⟨y, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, e, he⟩
  refine (congrArg (φ.app _) e.tgt_eq.symm).trans ((δ_naturality_apply φ 0 e.edge).trans ?_)
  exact (congrArg _ hpe).trans ((nerve.edgeMk g).tgt_eq.trans (nerveEquiv.symm_apply_apply _))

/-- The map of bar constructions given by a map of right modules. -/
def moduleBarMap (l : N ⟶ A) {F : M' ⟶ M} (hF : F ≫ r = r') : pullback r' l ⟶ pullback r l :=
  pullback.lift (pullback.fst r' l ≫ F) (pullback.snd r' l)
    (by rw [Category.assoc, hF, pullback.condition])

variable {l : N ⟶ A} {F : M' ⟶ M} (hF : F ≫ r = r')

/-- The entry of the right module. -/
theorem moduleBarMap_fst : moduleBarMap l hF ≫ pullback.fst r l = pullback.fst r' l ≫ F :=
  pullback.lift_fst _ _ _

/-- The entry of the left module. -/
theorem moduleBarMap_snd : moduleBarMap l hF ≫ pullback.snd r l = pullback.snd r' l :=
  pullback.lift_snd _ _ _

/-- Maps of right modules whose composite is the identity give such maps of bar constructions. -/
theorem moduleBarMap_comp_eq_id {G : M ⟶ M'} (hG : G ≫ r' = r) (h : F ≫ G = 𝟙 M') :
    moduleBarMap l hF ≫ moduleBarMap l hG = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, moduleBarMap_fst, reassoc_of% moduleBarMap_fst hF, h, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, moduleBarMap_snd, moduleBarMap_snd, Category.id_comp]

/-- A map of bar constructions lies over the base. -/
theorem moduleBarMap_toBase : moduleBarMap l hF ≫ barToBase p r l = barToBase p r' l := by
  rw [barToBase, barToBase, reassoc_of% moduleBarMap_fst hF, ← Category.assoc F, hF]

/-- A linear functor carries coCartesian edges of bar constructions to such edges. -/
theorem isCoCartesianEdge_moduleBarMap (hr' : IsCoCartesianFibration (r' ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge p (r'.app _ e))
    (hl : IsLeftTensored p l) (hF' : IsLinearFunctor p r' r F) {e : (pullback r' l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r' l) e) :
    IsCoCartesianEdge (barToBase p r l) ((moduleBarMap l hF'.1).app _ e) := by
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have hc := (StableRelativeTensor.isCoCartesianFibration_and_components hp hr'
    hl.isCoCartesianFibration hrc hl.isCoCartesianEdge_map hl.isIsofibration).2 e he
  have : InnerFibration l := hl.isIsofibration.2.2.1
  refine isCoCartesianEdge_fibreProduct (IsPullback.of_hasPullback r l).flip (qY := l ≫ p) rfl hp.1
    hl.isCoCartesianEdge_map ?_ ?_
  · rw [← NatTrans.comp_app_apply, moduleBarMap_snd]
    exact hc.2
  · rw [← NatTrans.comp_app_apply, moduleBarMap_fst]
    exact hF'.2 _ hc.1

/-- The ends of a map of bar constructions. -/
theorem fibreMap_moduleBarMap_comp_barEnds (p : A ⟶ NDelta.{u} 1) :
    fibreMap (moduleBarMap l hF) (moduleBarMap_toBase hF) (NDelta.pt fun _ => ⦋0⦌) ≫ barEnds p r l =
      barEnds p r' l ≫
        fibreMap (p := r' ≫ p) (q := r ≫ p) F (by rw [← Category.assoc, hF]) _ ▷ _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (fibre (r ≫ p) _).ι).1 ?_)
    ((cancel_mono (fibre (l ≫ p) _).ι).1 ?_)
  · exact congrArg ((fibre (barToBase p r' l) _).ι ≫ ·) (moduleBarMap_fst hF)
  · exact congrArg ((fibre (barToBase p r' l) _).ι ≫ ·) (moduleBarMap_snd hF)

/-- **Balanced functors pull back along linear functors that preserve colimits.** -/
theorem isBalancedCocontinuous_moduleBarMap_comp (hr' : IsCoCartesianFibration (r' ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge p (r'.app _ e))
    (hl : IsLeftTensored p l) (hF' : IsLinearFunctor p r' r F)
    (hFc : SSet.PreservesSmallColimits.{w} hF'.underlying) {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) :
    IsBalancedCocontinuous.{w} p r' l (moduleBarMap l hF'.1 ≫ G) := by
  obtain ⟨hi, H, hH, hGH⟩ := hG
  refine ⟨fun e he => hi _ (isCoCartesianEdge_moduleBarMap hr' hrc hl hF' he),
    hF'.underlying ▷ _ ≫ H, ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
  · rw [lift_whiskerRight_assoc, Category.id_comp]
    have h := PresentableObj.preservesSmallColimits_comp hFc (hH.1 y)
    rwa [comp_lift_assoc, Category.comp_id, comp_const] at h
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hH.2 _
  · have h := hGH.comp_left (fibreMap (moduleBarMap l hF'.1) (moduleBarMap_toBase hF'.1) _)
    rw [← Category.assoc, ← Category.assoc, fibreMap_moduleBarMap_comp_barEnds] at h
    exact h

end FurtherTheory
