import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointSquares
import Canon.Lemmas.FurtherTheory.InfinityCat.FreeFunctors
import Canon.Lemmas.FurtherTheory.InfinityCat.FunctorPresentable
import Canon.Lemmas.FurtherTheory.InfinityCat.FunctorZeros
import Canon.Lemmas.FurtherTheory.RelativeTensor.FreeModules
import Canon.Lemmas.FurtherTheory.RelativeTensor.FunctorBar
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.BalancedColimits
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.BalancedValues
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Relative tensor products with right modules of functors

Let `M₀ ⊗ N ≃ T` be a relative tensor product of presentable stable infinity-categories and let `J`
be a small category whose objects are all isomorphic.  If `M` is the right module of functors
`J ⟶ M₀`, then `M ⊗ N` is the infinity-category of functors `J ⟶ T`.

## Main results

* `FurtherTheory.isStableRelativeTensor_barValues`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

variable {A N K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {l : N ⟶ A}

section Universal

/-- The underlying functor of a member of a family. -/
theorem curry_family_evalAt {M M₀ : SSet.{u}} {r : M ⟶ A} {r₀ : M₀ ⟶ A} {S : M ⊗ K ⟶ M₀}
    {U : M ⟶ M₀} {k : K _⦋0⦌}
    {S₀ : (tensoredUnderlying p r : SSet.{u}) ⊗ K ⟶ tensoredUnderlying p r₀}
    (hS₀ : S₀ ≫ (tensoredUnderlying p r₀).ι = (tensoredUnderlying p r).ι ▷ K ≫ S)
    (hU : lift (𝟙 _) (SSet.const k) ≫ S = U) (h : U ≫ r₀ = r) :
    MonoidalClosed.curry ((β_ _ _).hom ≫ S₀) ≫ SSet.evalAt _ k =
      fibreMap (p := r ≫ p) (q := r₀ ≫ p) U (by rw [← Category.assoc, h])
        (NDelta.pt fun _ => ⦋0⦌) := by
  rw [SSet.curry_comp_evalAt, lift_braiding_hom_assoc, ← cancel_mono (tensoredUnderlying p r₀).ι,
    Category.assoc, hS₀, lift_whiskerRight_assoc]
  refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
  rw [← hU, comp_lift_assoc, Category.id_comp, Category.comp_id, comp_const]

variable {M M₀ Y : SSet.QCat.{u}} {r : M.obj ⟶ A} {r₀ : M₀.obj ⟶ A} {S : M.obj ⊗ K ⟶ M₀.obj}
  {F : M₀ ⟶ M} {U : M ⟶ M₀} {adj : InfinityCat.Adjunction F U} {k : K _⦋0⦌}

/-- At an object over `[0]` of the bar construction, the functor given by the values of `P₀` is free
along the image of the unit. -/
theorem isFreeAlong_barValues_zero (hS : S ≫ r₀ = fst _ K ≫ r)
    (hU : lift (𝟙 _) (SSet.const k) ≫ S = U.hom) (h : adj.IsOver r₀ r)
    {hM : Quasicategory (tensoredUnderlying p r : SSet.{u})}
    {hM₀ : Quasicategory (tensoredUnderlying p r₀ : SSet.{u})}
    {S₀ : (tensoredUnderlying p r : SSet.{u}) ⊗ K ⟶ tensoredUnderlying p r₀}
    (hS₀ : S₀ ≫ (tensoredUnderlying p r₀).ι = (tensoredUnderlying p r).ι ▷ K ≫ S)
    (hc : InfinityCat.IsEquivalence (MonoidalClosed.curry ((β_ _ _).hom ≫ S₀)))
    {hX₀ : Quasicategory (pullback r₀ l)} {hX : Quasicategory (pullback r l)}
    {adj' : InfinityCat.Adjunction (C := ⟨_, hX₀⟩) (D := ⟨_, hX⟩)
      (ObjectProperty.homMk (moduleBarMap l h.1)) (ObjectProperty.homMk (moduleBarMap l h.2.1))}
    (h₁ : adj'.unit ≫ pullback.fst r₀ l = pullback.fst r₀ l ▷ Δ[1] ≫ adj.unit)
    (h₂ : adj'.unit ≫ pullback.snd r₀ l = fst _ _ ≫ pullback.snd r₀ l)
    {hB : Quasicategory (fibre (barToBase p r₀ l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    {P₀ : pullback r₀ l ⟶ Y.obj}
    {H : (tensoredUnderlying p r₀ : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶ Y.obj}
    (hH : AreNaturallyEquivalent
      ((fibre (barToBase p r₀ l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P₀) (barEnds p r₀ l ≫ H))
    (hHa : ∀ n, ∃ G : Y ⟶ ⟨_, hM₀⟩, Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (lift (𝟙 _) (SSet.const n) ≫ H)) G))
    (x : (fibre (barToBase p r₀ l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) :
    IsFreeAlong Y k ((barValues hS P₀).app _ ((moduleBarMap l h.1).app _ x.1))
      (P₀.app _ (SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ adj'.unit))) := by
  let o : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let B₀ := fibre (barToBase p r₀ l) o
  let ix := (moduleBarMap l h.1).app _ x.1
  let e := SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ adj'.unit)
  obtain ⟨adj₀, ha⟩ := exists_adjunction_underlying p h (hM := hM) (hM₀ := hM₀)
  let f₀ : (tensoredUnderlying p r₀ : SSet.{u}) ⟶ tensoredUnderlying p r :=
    fibreMap F.hom (by rw [← Category.assoc, h.1]) o
  have hcu := curry_family_evalAt hS₀ hU h.2.1
  let y := (barEnds p r₀ l).app _ x
  have key := (IsFreeAlong.of_adjunction adj₀ (K := K) hc hcu y.1).map (hHa y.2).choose_spec.some
  have hx : (barToBase p r₀ l).app _ x.1 = o := (vertex_mem_fibre_iff _ _ _).1 x.2
  have hix : (barToBase p r l).app _ ix = o :=
    (congrArg (fun φ => φ.app _ x.1) (moduleBarMap_toBase (p := p) (l := l) h.1)).trans hx
  let ψ : K ⟶ B₀ := Subcomplex.lift (lift (SSet.const ix) (𝟙 K) ≫ barFamily l hS)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, barFamily_toBase, lift_fst_assoc, const_comp, hix]))
  have hψι : ψ ≫ B₀.ι = lift (SSet.const ix) (𝟙 K) ≫ barFamily l hS := Subcomplex.lift_ι _ _
  have hb : adj'.unit ≫ pullback.fst r₀ l ≫ r₀ ≫ p = fst _ _ ≫ pullback.fst r₀ l ≫ r₀ ≫ p := by
    rw [reassoc_of% h₁, reassoc_of% h.2.2.1, whiskerRight_fst_assoc]
  let ε : Δ[1] ⟶ B₀ := Subcomplex.lift (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ adj'.unit)
    (range_le_fibre _ _ _ (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb).trans ?_)
      rw [lift_fst_assoc, const_comp]
      exact congrArg SSet.const hx))
  have hει : ε ≫ B₀.ι = lift (SSet.const x.1) (𝟙 Δ[1]) ≫ adj'.unit := Subcomplex.lift_ι _ _
  have hψ : (barValues hS P₀).app _ ix =
      ((ihom K).map (B₀.ι ≫ P₀)).app _ (SSet.diagramVertex ψ) := by
    rw [barValues_app, SSet.ihom_map_app_diagramVertex, reassoc_of% hψι]
  have b₁ : barEnds p r₀ l ≫ fst _ _ ≫ (tensoredUnderlying p r₀).ι = B₀.ι ≫ pullback.fst r₀ l := rfl
  have b₂ : barEnds p r₀ l ≫ snd _ _ ≫ (tensoredUnderlying p l).ι = B₀.ι ≫ pullback.snd r₀ l := rfl
  have e₁ : ψ ≫ barEnds p r₀ l =
      lift (lift (SSet.const (f₀.app _ y.1)) (𝟙 K) ≫ S₀) (SSet.const y.2) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (tensoredUnderlying p r₀).ι).1 ?_)
      ((cancel_mono (tensoredUnderlying p l).ι).1 ?_)
    · simp only [Category.assoc, lift_fst_assoc, hS₀, b₁, reassoc_of% hψι]
      rw [barFamily, pullback.lift_fst, lift_whiskerRight_assoc, const_comp,
        lift_whiskerRight_assoc, const_comp]
      exact congrArg (fun m => lift (SSet.const m) (𝟙 K) ≫ S)
        (congrArg (fun φ => φ.app _ x.1) (moduleBarMap_fst (l := l) h.1))
    · simp only [Category.assoc, lift_snd_assoc, b₂, reassoc_of% hψι]
      rw [barFamily, pullback.lift_snd, lift_fst_assoc, const_comp, const_comp]
      exact congrArg SSet.const
        (congrArg (fun φ => φ.app _ x.1) (moduleBarMap_snd (l := l) h.1))
  have e₂ : ε ≫ barEnds p r₀ l =
      lift (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ adj₀.unit) (SSet.const y.2) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (tensoredUnderlying p r₀).ι).1 ?_)
      ((cancel_mono (tensoredUnderlying p l).ι).1 ?_)
    · simp only [Category.assoc, lift_fst_assoc, b₁, reassoc_of% hει]
      rw [h₁, ha, lift_whiskerRight_assoc, lift_whiskerRight_assoc, const_comp, const_comp]
      rfl
    · simp only [Category.assoc, lift_snd_assoc, b₂, reassoc_of% hει]
      rw [h₂, lift_fst_assoc, const_comp, const_comp]
      rfl
  rw [hψ]
  refine IsFreeAlong.map_congr (X := ⟨B₀, hB⟩) (F := ObjectProperty.homMk (B₀.ι ≫ P₀))
    (G := ObjectProperty.homMk (barEnds p r₀ l ≫ H)) (e := SSet.yonedaEquiv ε) hH ?_ ?_
  · refine Subtype.ext (Eq.trans (b := (moduleBarMap l h.2.1).app _ ix) ?_ ?_)
    · exact (TwoCells.componentEdge adj'.unit adj'.ι₀_unit adj'.ι₁_unit x.1).tgt_eq
    · have h₅ : moduleBarMap l h.2.1 = lift (𝟙 _) (SSet.const k) ≫ barFamily l hS := by
        rw [lift_const_barFamily]
        simp only [moduleBarMap, hU]
      rw [h₅, SSet.evalAt_app_diagramVertex]
      exact congrArg ((barFamily l hS).app _)
        (Prod.ext (SSet.const_app_vertex ix k).symm (SSet.const_app_vertex k ix))
  · have h₃ : ((ihom K).map (barEnds p r₀ l ≫ H)).app _ (SSet.diagramVertex ψ) =
        ((ihom K).map (lift (𝟙 _) (SSet.const y.2) ≫ H)).app _
          ((MonoidalClosed.curry ((β_ _ _).hom ≫ S₀)).app _ (f₀.app _ y.1)) := by
      rw [curry_braiding_app, SSet.ihom_map_app_diagramVertex, SSet.ihom_map_app_diagramVertex,
        reassoc_of% e₁, comp_lift_assoc, Category.comp_id, comp_const]
    have h₄ : (barEnds p r₀ l ≫ H).app _ (SSet.yonedaEquiv ε) =
        (lift (𝟙 _) (SSet.const y.2) ≫ H).app _
          (SSet.yonedaEquiv (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ adj₀.unit)) := by
      rw [← SSet.yonedaEquiv_comp, reassoc_of% e₂]
      refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
      rw [comp_lift_assoc, Category.comp_id, comp_const]
    exact (congrArg₂ (IsFreeAlong Y k) h₃ h₄).mpr key

end Universal

section Tensor

variable {A N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {l : N ⟶ A} {M M₀ : SSet.QCat.{w + 1}}
  {r : M.obj ⟶ A} {r₀ : M₀.obj ⟶ A} {J : Type (w + 1)} [SmallCategory J] [Small.{w} J]
  [LocallySmall.{w} J] {a : J} {S : M.obj ⊗ nerve J ⟶ M₀.obj} {F : M₀ ⟶ M} {U : M ⟶ M₀}
  {adj : InfinityCat.Adjunction F U} {T : SSet.{w + 1}} {P₀ : pullback r₀ l ⟶ T}

attribute [local instance] TwoCells.homCategoryQCat

/-- Balanced functors followed by functors that preserve small colimits are balanced. -/
theorem mem_balancedFunctors_comp {X : SSet.{w + 1}} {r : X ⟶ A} {E : SSet.{w + 1}} {Φ : E ⟶ E}
    {x : ((ihom (pullback r l)).obj E) _⦋0⦌}
    (hx : IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm x))
    (hΦ : SSet.PreservesSmallColimits.{w} Φ) :
    IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm
      (SSet.diagramVertex (SSet.homOfVertex x ≫ Φ))) := by
  refine (congrArg (IsBalancedCocontinuous.{w} p r l)
    (SSet.homOfVertex_diagramVertex_eq (SSet.homOfVertex x ≫ Φ))).mpr (hx.comp hΦ)

/-- **The tensor product with an infinity-category of functors.** -/
theorem isStableRelativeTensor_barValues (ha : ∀ b : J, Nonempty (a ≅ b))
    (hS : S ≫ r₀ = fst _ _ ≫ r)
    (hU : lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ a : (nerve J) _⦋0⦌)) ≫ S = U.hom)
    (h : adj.IsOver r₀ r) (hr : IsCoCartesianFibration (r ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hr₀ : IsCoCartesianFibration (r₀ ≫ p))
    (hrc₀ : ∀ e, IsCoCartesianEdge (r₀ ≫ p) e → IsCoCartesianEdge p (r₀.app _ e))
    (hl : IsLeftTensored p l)
    (hSl : ∀ j, IsLinearFunctor p r r₀ (lift (𝟙 _) (SSet.const j) ≫ S))
    (hSc : ∀ j, SSet.PreservesSmallColimits.{w} (hSl j).underlying)
    (hF : IsLinearFunctor p r₀ r F.hom)
    (hM : SSet.IsStableCategory (tensoredUnderlying p r : SSet.{w + 1}))
    (hMc : SSet.IsCocomplete.{w} (tensoredUnderlying p r : SSet.{w + 1}))
    (hM₀ : SSet.IsStableCategory (tensoredUnderlying p r₀ : SSet.{w + 1}))
    (hM₀p : ∃ _ : Quasicategory (tensoredUnderlying p r₀ : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (tensoredUnderlying p r₀ : SSet.{w + 1}))
    {S₀ : (tensoredUnderlying p r : SSet.{w + 1}) ⊗ nerve J ⟶ tensoredUnderlying p r₀}
    (hS₀ : S₀ ≫ (tensoredUnderlying p r₀).ι = (tensoredUnderlying p r).ι ▷ nerve J ≫ S)
    (hc : InfinityCat.IsEquivalence (MonoidalClosed.curry ((β_ _ _).hom ≫ S₀)))
    (hP₀ : IsStableRelativeTensor.{w} p r₀ l P₀) :
    IsStableRelativeTensor.{w} p r l (barValues hS P₀) := by
  obtain ⟨⟨hTq, hTp⟩, hTs, hTb, hTu⟩ := id hP₀
  obtain ⟨hM₀q, hM₀p⟩ := hM₀p
  have hMq := hM.quasicategory
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have hX := (StableRelativeTensor.isCoCartesianFibration_and_components hp hr
    hl.isCoCartesianFibration hrc hl.isCoCartesianEdge_map hl.isIsofibration).1
  have hX₀ := (StableRelativeTensor.isCoCartesianFibration_and_components hp hr₀
    hl.isCoCartesianFibration hrc₀ hl.isCoCartesianEdge_map hl.isIsofibration).1
  have := hX.1
  have := hX₀.1
  have := quasicategory_nDelta_one.{w + 1}
  have hXq : Quasicategory (pullback r l) := quasicategory_of_innerFibration (barToBase p r l)
  have hX₀q : Quasicategory (pullback r₀ l) := quasicategory_of_innerFibration (barToBase p r₀ l)
  have hB := quasicategory_fibre (barToBase p r₀ l) (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨adj', h₁, h₂⟩ := exists_adjunction_of_isPullback (C' := ⟨_, hX₀q⟩) (D' := ⟨_, hXq⟩) h
    (IsPullback.of_hasPullback r₀ l) (IsPullback.of_hasPullback r l)
    (F' := ObjectProperty.homMk (moduleBarMap l h.1))
    (G' := ObjectProperty.homMk (moduleBarMap l h.2.1)) (moduleBarMap_fst h.1)
    (moduleBarMap_snd h.1) (moduleBarMap_fst h.2.1) (moduleBarMap_snd h.2.1)
  let Y : SSet.QCat.{w + 1} := ⟨T, hTq⟩
  obtain ⟨L, ⟨adjY⟩⟩ := exists_leftAdjoint_evalAt (X := Y) (J := J) hTp.1 a
  -- balanced
  have hb : IsBalancedCocontinuous.{w} p r l (barValues hS P₀) :=
    isBalancedCocontinuous_of_evalAt hr hl fun j => by
      rw [barValues_evalAt]
      exact isBalancedCocontinuous_moduleBarMap_comp hr hrc hl (hSl j) (hSc j) hTb
  -- the square of adjunctions
  let P₀' : (⟨_, hX₀q⟩ : SSet.QCat.{w + 1}) ⟶ Y := ObjectProperty.homMk P₀
  let P' : (⟨_, hXq⟩ : SSet.QCat.{w + 1}) ⟶ funQCat (nerve J) Y :=
    ObjectProperty.homMk (barValues hS P₀)
  have hsq : ObjectProperty.homMk (moduleBarMap l h.2.1) ≫ P₀' =
      P' ≫ valueQCat Y (ComposableArrows.mk₀ a : (nerve J) _⦋0⦌) := ObjectProperty.hom_ext _ (by
    refine Eq.trans ?_ (barValues_evalAt hS P₀ _).symm
    change moduleBarMap l h.2.1 ≫ P₀ = _
    simp only [moduleBarMap, hU])
  have hβ := isIso_mate_of_isFreeAlong adj' adjY hsq fun v => by
    obtain ⟨v₀, e, he⟩ := exists_isCoCartesianEdge_zero hX₀ v
    obtain ⟨hTi, H, hH, hGH⟩ := id hTb
    refine ⟨v₀.1, e, isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hTi _ he),
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
        (hb.1 _ (isCoCartesianEdge_moduleBarMap hr₀ hrc₀ hl hF he)), ?_⟩
    refine isFreeAlong_barValues_zero (hM := hMq) (hM₀ := hM₀q) (hB := hB) hS hU h hS₀ hc h₁ h₂ hGH
      (fun n => ?_) v₀
    exact exists_adjunction_of_overObjects _ (exists_isStronglyFinal_overObjects hM₀p
      (hasSmallFillers_of_locallySmall hTp.2.1) _ ((preservesSmallColimits_iff _).1 (hH.1 n)))
  obtain ⟨hUl, hUc⟩ : ∃ hU : IsLinearFunctor p r r₀ U.hom,
    SSet.PreservesSmallColimits.{w} hU.underlying := hU ▸ ⟨hSl _, hSc _⟩
  obtain ⟨adj₀, -⟩ := exists_adjunction_underlying p h (hM := hMq) (hM₀ := hM₀q)
  have hFc : SSet.PreservesSmallColimits.{w} hF.underlying := preservesSmallColimits_of_adjunction
    (C := tensoredUnderlying p r₀) (D := tensoredUnderlying p r) adj₀
  have hU₀ : ∀ x, IsZeroVertex (tensoredUnderlying p r₀ : SSet.{w + 1}) ((fibreMap (p := r ≫ p)
      (q := r₀ ≫ p) U.hom (by rw [← Category.assoc, h.2.1]) (NDelta.pt fun _ => ⦋0⦌)).app _ x) →
        IsZeroVertex (tensoredUnderlying p r : SSet.{w + 1}) x := fun x hx => by
    obtain ⟨hq, hq', g, hg, hg'⟩ := hc
    rw [← curry_family_evalAt hS₀ hU h.2.1] at hx
    obtain ⟨e⟩ := vertexIso_app_of_areNaturallyEquivalent hg x
    exact isZeroVertex_of_iso e.symm (IsEquivalence.isZeroVertex_app ⟨hq', hq, _, hg'.symm, hg.symm⟩
      (isZeroVertex_functors_of_evalAt ha hx))
  refine (isStableRelativeTensor_iff hb).2 ⟨⟨inferInstance, isPresentable_functors hTp⟩,
    isStableCategory_ihom _ hTs, fun E hE hEp hEs => ?_⟩
  have hEc : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hEp.hasColimitsOfShape hK
  refine isEquivalence_of_adjoint_squares.{w} (E := ⟨E, hE⟩) hEs hEc adj' adjY ?_ ?_
    ((Bicategory.mateEquiv adj'.twoCellAdjunction adjY.twoCellAdjunction).symm (eqToHom hsq))
    (hβ := ?_) (isClosedUnderSmallColimits_balancedFunctors hr₀ hl hEc)
    (isClosedUnderSmallColimits_balancedFunctors hr hl hEc) ?_ ?_ ?_ ?_
    (balancedRestriction_ι hTb E) ((isStableRelativeTensor_iff hTb).1 hP₀ |>.2.2 E hE hEp hEs)
    (balancedRestriction_ι hb E) ?_ ?_
  · exact preservesSmallColimits_of_adjunction adjY
  · exact preservesSmallColimits_evalAt hTp.1 _
  · rw [Equiv.apply_symm_apply]
    exact (eqToIso hsq).isIso_hom
  · exact fun Φ hΦ x hx => mem_balancedFunctors_comp hx hΦ
  · exact fun Φ hΦ x hx => mem_balancedFunctors_comp hx hΦ
  · exact fun x hx => (congrArg (IsBalancedCocontinuous.{w} p r₀ l)
      (homOfVertex_pre_app_vertex (moduleBarMap l h.1) x)).mpr
      (isBalancedCocontinuous_moduleBarMap_comp hr₀ hrc₀ hl hF
        hFc hx)
  · exact fun x hx => (congrArg (IsBalancedCocontinuous.{w} p r l)
      (homOfVertex_pre_app_vertex (moduleBarMap l h.2.1) x)).mpr
      (isBalancedCocontinuous_moduleBarMap_comp hr hrc hl hUl hUc hx)
  · exact fun g hg hg₀ => isZeroVertex_app_of_rightAdjoint (C := funQCat (nerve J) Y) (C₀ := Y)
      (isStableCategory_ihom _ hTs) hTs (isPresentable_functors hTp).1 adjY
      (preservesSmallColimits_evalAt hTp.1 _) (fun x hx => isZeroVertex_functors_of_evalAt ha hx)
      hEs hg hg₀
  · exact fun x hx h₀ => isZeroVertex_of_isBalancedCocontinuous h hX hX₀ hr₀ hl hM hMc hM₀ hUc hU₀
      hEs hx h₀

end Tensor

end FurtherTheory
