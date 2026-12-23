import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.LMLinear.KeptMorphisms
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.Tensored
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Linear functors over `LM^⊗`

Let `q : O ⟶ LM^⊗` and `q' : O' ⟶ LM^⊗` be coCartesian fibrations of infinity-operads, and let `w`
be a monoidal functor between their parts over `Assoc^⊗`.  A linear functor along `w` in the sense
of Lurie, *Higher algebra*, Definition 4.6.2.7, is an `LM^⊗`-monoidal functor `O ⟶ O'` that
restricts to `w`.  It sends inert edges of `O` to inert edges of `O'`, so it gives a map between the
infinity-categories `M^⊛` of Notation 4.2.2.17, which lies over the map of the monoidal
infinity-categories over `N(Δᵒᵖ)` that `w` gives.

## Main definitions

* `InfinityCat.LMLinear.IsLMLinear q q' w F`: the linear functors over `LM^⊗`.
* `InfinityCat.LMLinear.lmLinearFunctors q q' w`: their infinity-category.
* `InfinityCat.LMLinear.algebraMap hw`: the map of monoidal infinity-categories over `N(Δᵒᵖ)` that
  `w` gives.
* `InfinityCat.LMLinear.onInertArrows q q' w`: the values of linear functors on inert arrows.
* `InfinityCat.LMLinear.toLinearFunctors`: the functor from the linear functors over `LM^⊗` to
  those of the model over `N(Δᵒᵖ)`, `InfinityCat.linearFunctors`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry pre)
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

variable {O O' : SSet.{u}} (q : O ⟶ lmNerve.{u}) (q' : O' ⟶ lmNerve.{u})

/-- A functor `F : O ⟶ O'` over `LM^⊗` is *linear* along a functor `w` between the parts of `O` and
`O'` over `Assoc^⊗` if it carries coCartesian edges to coCartesian edges and restricts to `w`.
These are the `LM^⊗`-monoidal functors that restrict to `w`.  When `w` identifies the two parts with
one monoidal infinity-category `C^⊗`, they are the `C`-linear functors.

See more: lurie-ha p.623 -/
structure IsLMLinear (w : lmAlgebraPart q ⟶ lmAlgebraPart q') (F : O ⟶ O') : Prop where
  /-- The functor lies over `LM^⊗`. -/
  comp_eq : F ≫ q' = q
  /-- It carries coCartesian edges to coCartesian edges. -/
  isCoCartesianEdge_app : ∀ e : O _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e)
  /-- Over `Assoc^⊗` it is the given functor. -/
  restrict_eq : pullback.fst q assToLM ≫ F = w ≫ pullback.fst q' assToLM

/-- The infinity-category `LinFun_C(M, N)` of the linear functors along `w`: the families of
functors over `LM^⊗` that restrict to `w`, with linear members.

See more: lurie-ha p.623 -/
def lmLinearFunctors (w : lmAlgebraPart q ⟶ lmAlgebraPart q') : ((ihom O).obj O').Subcomplex :=
  fibre ((ihom O).map q') (homVertexEquiv O _ q) ⊓
    fibre ((pre (pullback.fst q assToLM)).app O')
      (homVertexEquiv _ _ (w ≫ pullback.fst q' assToLM)) ⊓
    fullSubcomplex _ {x | IsLMLinear q q' w ((homVertexEquiv O O').symm x)}

/-- The cut functor from `Δᵒᵖ` to `Assoc^⊗`. -/
def cutMap : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ assNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ AsSmall.down ⋙ SimplexCategory.cutFunctor)
  naturality _ _ _ := rfl

/-- In `LM^⊗` the cut functor is the end `1` of `N(Δᵒᵖ × [1])`. -/
theorem cutMap_comp : cutMap.{u} ≫ assToLM = deltaOpArrowEnd 1 ≫ lcutGammaNerve := by
  ext n x
  exact ULift.ext _ _ (Functor.hext (fun _ ↦ rfl) fun a b f ↦ heq_of_eq (Category.comp_id _).symm)

/-- The map from the monoidal infinity-category over `N(Δᵒᵖ)` to the part over `Assoc^⊗`. -/
def algebraPartMap : algebraPart q ⟶ lmAlgebraPart q :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ cutMap) (by
    rw [pullback.condition, Category.assoc, cutMap_comp])

variable {q q'} in
/-- The map of monoidal infinity-categories over `N(Δᵒᵖ)` given by a functor over `Assoc^⊗`. -/
def algebraMap {w : lmAlgebraPart q ⟶ lmAlgebraPart q'}
    (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) : algebraPart q ⟶ algebraPart q' :=
  pullback.lift (algebraPartMap q ≫ w ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hw, lmAlgebraProj,
      algebraPartMap, pullback.lift_snd_assoc, Category.assoc, cutMap_comp])

variable (w : lmAlgebraPart q ⟶ lmAlgebraPart q')

/-- The family of the linear functors lies over `LM^⊗`. -/
theorem uncurry_lmLinearFunctors_comp :
    uncurry (lmLinearFunctors q q' w).ι ≫ q' = fst O (lmLinearFunctors q q' w : SSet.{u}) ≫ q :=
  uncurry_sections_comp (Subcomplex.homOfLE
    (show lmLinearFunctors q q' w ≤ sections q' q from inf_le_left.trans inf_le_left))

/-- The family of the linear functors restricts to `w`. -/
theorem whiskerRight_uncurry_lmLinearFunctors :
    pullback.fst q assToLM ▷ (lmLinearFunctors q q' w : SSet.{u}) ≫
        uncurry (lmLinearFunctors q q' w).ι =
      fst _ _ ≫ w ≫ pullback.fst q' assToLM := by
  rw [← MonoidalClosed.uncurry_pre_app]
  have h : (lmLinearFunctors q q' w).ι ≫ (pre (pullback.fst q assToLM)).app O' =
      SSet.const (homVertexEquiv _ _ (w ≫ pullback.fst q' assToLM)) := by
    rw [← Subcomplex.homOfLE_ι (show lmLinearFunctors q q' w ≤
      fibre ((pre (pullback.fst q assToLM)).app O')
        (homVertexEquiv _ _ (w ≫ pullback.fst q' assToLM)) from inf_le_left.trans inf_le_right),
      Category.assoc, fibre_ι_comp, comp_const]
  have hc : curry (fst (lmAlgebraPart q) (lmLinearFunctors q q' w : SSet.{u}) ≫
      w ≫ pullback.fst q' assToLM) =
        SSet.const (homVertexEquiv _ _ (w ≫ pullback.fst q' assToLM)) := by
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    rfl
  rw [h, ← hc, MonoidalClosed.uncurry_curry]

/-- The inert arrows of the values of the linear functors. -/
def inertArrows : (lmNaturalInert q : SSet.{u}) ⊗ (lmLinearFunctors q q' w : SSet.{u}) ⟶
    lmNatural q' :=
  pullback.lift (curry ((α_ _ _ _).inv ≫ uncurry (arrowPart q) ▷ _ ≫
    uncurry (lmLinearFunctors q q' w).ι)) (fst _ _ ≫ basePart q) (by
      rw [← MonoidalClosed.curry_natural_right]
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc, uncurry_lmLinearFunctors_comp,
        whiskerRight_fst_assoc, ← MonoidalClosed.uncurry_natural_right, arrowPart_map,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      rfl)

/-- The inert arrows of the values are the values on inert arrows. -/
theorem inertArrows_fst : inertArrows q q' w ≫ pullback.fst _ _ =
    curry ((α_ _ _ _).inv ≫ uncurry (arrowPart q) ▷ _ ≫ uncurry (lmLinearFunctors q q' w).ι) :=
  pullback.lift_fst _ _ _

variable {q q' w}

/-- Linear functors carry inert edges to inert edges. -/
theorem IsLMLinear.isInertOver_app {F : O ⟶ O'} (hF : IsLMLinear q q' w F) {e : O _⦋1⦌}
    (he : IsInertOver (q ≫ lmProj) e) : IsInertOver (q' ≫ lmProj) (F.app _ e) := by
  obtain ⟨h₁, h₂⟩ := (isInertOver_comp_iff e).1 he
  refine (isInertOver_comp_iff _).2 ⟨?_, hF.isCoCartesianEdge_app e h₂⟩
  rwa [← NatTrans.comp_app_apply, hF.comp_eq]

/-- Linear functors carry inert arrows to inert arrows. -/
theorem range_inertArrows_le : Subcomplex.range (inertArrows q q' w) ≤ lmNaturalInert q' := by
  rintro n _ ⟨x, rfl⟩
  refine (mem_fullSubcomplex_iff_vertices _ _).2 fun v => ?_
  rw [← NatTrans.naturality_apply]
  generalize ((lmNaturalInert q : SSet.{u}) ⊗ (lmLinearFunctors q q' w : SSet.{u})).map v.op x = y
  have hm : IsInertOver (q ≫ lmProj) (edgeOfArrowVertex ((arrowPart q).app _ y.1)) :=
    (vertex_mem_fullSubcomplex_iff_pred _ _).1 y.1.2
  have hg : IsLMLinear q q' w ((homVertexEquiv O O').symm y.2.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 y.2.2.2
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (inertArrows_fst q q' w) (op ⦋0⦌)) y
  rw [NatTrans.comp_app_apply] at e
  convert hg.isInertOver_app hm using 1
  rw [e, edgeOfArrowVertex_eq, edgeOfArrowVertex_eq, ihomEdge_app, ihomEdge_app,
    MonoidalClosed.uncurry_curry, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (lmLinearFunctors q q' w).ι y.2
  change _ = _ ≫ (homVertexEquiv O O').symm ((lmLinearFunctors q q' w).ι.app _ y.2)
  rw [h]
  rfl

/-- The inert arrows of the values lie over the functor `w^⊛`. -/
theorem lift_inertArrows_toAlgebraPart (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) :
    Subcomplex.lift (inertArrows q q' w) range_inertArrows_le ≫ toAlgebraPart q' =
      fst _ _ ≫ toAlgebraPart q ≫ algebraMap hw := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toAlgebraPart, pullback.lift_fst, arrowPart, Category.assoc,
      Subcomplex.lift_ι_assoc, ← Category.assoc, inertArrows_fst, curry_arrowEnd, Category.assoc,
      Category.assoc, algebraMap, pullback.lift_fst]
    have h : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 ((lmNaturalInert q : SSet.{u}) ⊗ _)) ≫
        (α_ _ _ _).inv ≫ uncurry (arrowPart q) ▷ (lmLinearFunctors q q' w : SSet.{u}) =
          (toAlgebraPart q ≫ algebraPartMap q) ▷ _ ≫ pullback.fst q assToLM ▷ _ := by
      rw [← comp_whiskerRight, Category.assoc, algebraPartMap, pullback.lift_fst, toAlgebraPart,
        pullback.lift_fst, ← MonoidalClosed.curry_uncurry (arrowPart q), curry_arrowEnd,
        MonoidalClosed.curry_uncurry]
      rfl
    rw [reassoc_of% h, whiskerRight_uncurry_lmLinearFunctors, whiskerRight_fst_assoc,
      Category.assoc]
  · rw [Category.assoc, toAlgebraPart, pullback.lift_snd, basePart, Subcomplex.lift_ι_assoc,
      inertArrows, lmNaturalProj, pullback.lift_snd, Category.assoc, Category.assoc, algebraMap,
      pullback.lift_snd, toAlgebraPart, pullback.lift_snd]

variable (q q' w) in
/-- The values of the linear functors on inert arrows. -/
def onInertArrows : (lmLinearFunctors q q' w : SSet.{u}) ⟶
    (ihom (lmNaturalInert q : SSet.{u})).obj (lmNaturalInert q') :=
  curry (Subcomplex.lift _ range_inertArrows_le)

/-- The value of a linear functor on inert arrows is the map between the inert arrows. -/
theorem onInertArrows_arrowPart (g : (lmLinearFunctors q q' w : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ _).symm ((onInertArrows q q' w).app _ g) ≫ arrowPart q' =
      arrowPart q ≫ (ihom (Δ[1] : SSet.{u})).map ((homVertexEquiv O O').symm g.1) := by
  have hg := homVertexEquiv_symm_app_eq_lift_comp_uncurry (lmLinearFunctors q q' w).ι g
  change (homVertexEquiv O O').symm g.1 = _ at hg
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, onInertArrows, MonoidalClosed.uncurry_curry,
    arrowPart, Category.assoc, Subcomplex.lift_ι_assoc, inertArrows_fst, hg,
    ← MonoidalClosed.curry_natural_left]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right]
  rfl

/-- The map of monoidal infinity-categories lies over `N(Δᵒᵖ)`. -/
theorem algebraMap_algebraProj (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) :
    algebraMap hw ≫ algebraProj q' = algebraProj q := by
  rw [algebraProj, algebraMap, pullback.lift_snd_assoc, algebraProj]

/-- The functors on inert arrows are linear in the sense of `InfinityCat.IsLinearFunctor`. -/
theorem range_onInertArrows_le (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q')
    (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) : Subcomplex.range (onInertArrows q q' w) ≤
      linearFunctors (algebraProj q') (toAlgebraPart q ≫ algebraMap hw) (toAlgebraPart q') := by
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun g => ⟨?_, fun e he => ?_⟩)
  · rw [onInertArrows, ← MonoidalClosed.curry_natural_right, lift_inertArrows_toAlgebraPart hw]
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    rfl
  · rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, onInertArrows, MonoidalClosed.uncurry_curry,
      Category.assoc, lift_inertArrows_toAlgebraPart hw, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, algebraMap_algebraProj] at he
    exact (isCoCartesianEdge_algebraProj_iff _).2 (isCoCartesianEdge_basePart_app hq hq'
      (onInertArrows_arrowPart g) ((vertex_mem_fullSubcomplex_iff _).1 g.2.2).isCoCartesianEdge_app
      ((isCoCartesianEdge_algebraProj_iff _).1 he))

/-- The functor from the linear functors over `LM^⊗` to those of the model over `N(Δᵒᵖ)`: a linear
functor `O ⟶ O'` is sent to the map `M^⊛ ⟶ M'^⊛` that it gives on inert arrows.  Here `M^⊛`, the
simplicial set of the inert arrows of `O` over the paths `([n], 0) ⟶ ([n], 1)` of `N(Δᵒᵖ) × Δ¹`, is
that of Lurie, *Higher algebra*, Notation 4.2.2.17, and `lcutGammaNerve` is the functor
`γ : N(Δᵒᵖ) × Δ¹ ⟶ LM^⊗` of Remark 4.2.2.8. -/
def toLinearFunctors (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) : (lmLinearFunctors q q' w : SSet.{u}) ⟶
      linearFunctors (algebraProj q') (toAlgebraPart q ≫ algebraMap hw) (toAlgebraPart q') :=
  Subcomplex.lift _ (range_onInertArrows_le (isCoCartesianFibration_of_isLeftTensored hq)
    (isCoCartesianFibration_of_isLeftTensored hq') hw)

end InfinityCat.LMLinear
