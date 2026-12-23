import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Lemmas.InfinityCat.BilinearDomain.Transformation
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase
import Canon.Lemmas.FurtherNotions.ModuleTensor.Swap

/-!
# Maps and adjunctions of the last module in the bar construction

A linear functor of modules over a symmetric monoidal infinity-category is linear for the left
actions, so it induces a map of bar constructions with a fixed first module; this is the base change
of the map of bilinear domains.  An adjunction of modules gives one of bar constructions.

See more: Lurie, *Higher algebra*, Sections 4.4.1 and 7.3.2.

## Main definitions and results

* `FurtherNotions.leftActionMap`: a map of modules on the left actions.
* `FurtherNotions.isLinearFunctor_leftActionMap`, `FurtherNotions.preservesSmallColimits_leftActionMap`,
  `FurtherNotions.generatesUnderColimits_leftActionMap`
* `FurtherNotions.bilinearDomain.mapBar`: the map of bar constructions.
* `FurtherNotions.bilinearDomain.exists_mapBar_adjunction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

section LeftAction

variable {V N N' : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V} (F : N ⟶ N')

/-- A map of modules on the restrictions to the left actions. -/
noncomputable def leftActionMap (hs : F ≫ sN' = sN) :
    pullback sN NMarked.cut.{u} ⟶ pullback sN' NMarked.cut.{u} :=
  pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
    (by rw [Category.assoc, hs, pullback.condition])

variable {F} {hN : rN ≫ q = sN ≫ NMarked.collapse} {hN' : rN' ≫ q = sN' ≫ NMarked.collapse}

/-- A map of modules over the algebra is one over the monoidal infinity-category underlying it. -/
theorem leftActionMap_restriction (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN) :
    leftActionMap F hs ≫ commutativeModuleRestrictionToMonoidal q sN' rN' hN' =
      commutativeModuleRestrictionToMonoidal q sN rN hN := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, commutativeModuleRestrictionToMonoidal, pullback.lift_fst, leftActionMap,
      pullback.lift_fst_assoc, Category.assoc, hr, commutativeModuleRestrictionToMonoidal,
      pullback.lift_fst]
  · rw [Category.assoc, commutativeModuleRestrictionToMonoidal, pullback.lift_snd, leftActionMap,
      pullback.lift_snd, commutativeModuleRestrictionToMonoidal, pullback.lift_snd]

/-- The restriction to the left action is a base change of the module. -/
theorem isPullback_leftAction (hN : rN ≫ q = sN ≫ NMarked.collapse) :
    IsPullback (pullback.fst sN NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q sN rN hN ≫ associativeMonoidal q) sN
      NMarked.cut := by
  rw [show commutativeModuleRestrictionToMonoidal q sN rN hN ≫ associativeMonoidal q =
    pullback.snd _ _ from pullback.lift_snd _ _ _]
  exact IsPullback.of_hasPullback _ _

/-- **Linear functors of modules are linear for the left actions.** -/
theorem isLinearFunctor_leftActionMap (h : IsCoCartesianFibration sN) (hs : F ≫ sN' = sN)
    (hr : F ≫ rN' = rN)
    (hF : ∀ e : N _⦋1⦌, IsCoCartesianEdge sN e → IsCoCartesianEdge sN' (F.app _ e)) :
    IsLinearFunctor (associativeMonoidal q) (commutativeModuleRestrictionToMonoidal q sN rN hN)
      (commutativeModuleRestrictionToMonoidal q sN' rN' hN') (leftActionMap F hs) := by
  refine ⟨leftActionMap_restriction hs hr, fun e he =>
    IsCoCartesianEdge.of_isPullback (isPullback_leftAction hN') ?_⟩
  rw [← NatTrans.comp_app_apply, leftActionMap, pullback.lift_fst, NatTrans.comp_app_apply]
  exact hF _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback h
    (isPullback_leftAction hN) e).2 he)

variable (hs : F ≫ sN' = sN) (hF : IsLinearFunctor (associativeMonoidal q)
  (commutativeModuleRestrictionToMonoidal q sN rN hN)
  (commutativeModuleRestrictionToMonoidal q sN' rN' hN') (leftActionMap F hs))

/-- The underlying functor for the left actions is that of the modules. -/
theorem exists_underlying_leftActionMap :
    ∃ (e : (tensoredUnderlying (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sN rN hN) : SSet.{u}) ≅
        (fibre sN (NMarked.pt 0) : SSet.{u}))
      (e' : (tensoredUnderlying (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sN' rN' hN') : SSet.{u}) ≅
        (fibre sN' (NMarked.pt 0) : SSet.{u})),
      hF.underlying = (e.hom ≫ fibreMap F hs (NMarked.pt 0)) ≫ e'.inv := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (isPullback_leftAction hN)
    (s := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback (isPullback_leftAction hN')
    (s := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  refine ⟨e, e', ?_⟩
  rw [Iso.eq_comp_inv, ← cancel_mono (fibre sN' _).ι, Category.assoc, he',
    IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, leftActionMap,
    pullback.lift_fst, Category.assoc, Straightening.fibreMap_ι, reassoc_of% he]

variable [InnerFibration sN']

/-- The underlying functor for the left actions preserves small colimits if that of the modules
does. -/
theorem preservesSmallColimits_leftActionMap [InnerFibration sN]
    (hc : SSet.PreservesSmallColimits.{w} (fibreMap F hs (NMarked.pt 0))) :
    SSet.PreservesSmallColimits.{w} hF.underlying := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre sN (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sN' (NMarked.pt.{u} (ι := Unit) 0)
  obtain ⟨e, e', h⟩ := exists_underlying_leftActionMap hs hF
  have := Straightening.innerFibration_of_isPullback (isPullback_leftAction hN) ‹_›
  have := Straightening.innerFibration_of_isPullback (isPullback_leftAction hN') ‹_›
  have := quasicategory_fibre
    (commutativeModuleRestrictionToMonoidal q sN rN hN ≫ associativeMonoidal q)
    (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  have := quasicategory_fibre
    (commutativeModuleRestrictionToMonoidal q sN' rN' hN' ≫ associativeMonoidal q)
    (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  rw [h]
  exact PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso e.hom).preservesSmallColimits hc)
    (isEquivalence_of_isIso e'.inv).preservesSmallColimits

/-- If the values of the underlying functor of modules generate under small colimits, so do those of
the functor for the left actions. -/
theorem generatesUnderColimits_leftActionMap
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range ((fibreMap F hs (NMarked.pt 0)).app (op ⦋0⦌)))) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range (hF.underlying.app (op ⦋0⦌))) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre sN' (NMarked.pt.{u} (ι := Unit) 0)
  obtain ⟨e, e', h⟩ := exists_underlying_leftActionMap hs hF
  have := Straightening.innerFibration_of_isPullback (isPullback_leftAction hN') ‹_›
  have := quasicategory_fibre
    (commutativeModuleRestrictionToMonoidal q sN' rN' hN' ≫ associativeMonoidal q)
    (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  have he' := (preservesSmallColimits_iff _).1
    (isEquivalence_of_isIso e'.inv).preservesSmallColimits.{w}
  intro P hP hcol hinv x
  have hx : e'.inv.app _ (e'.hom.app _ x) = x := congrArg (fun φ => φ.app _ x) e'.hom_inv_id
  rw [← hx]
  refine hgen (fun y => P (e'.inv.app _ y)) ?_ (fun K g y hK hg hy => ?_)
    (fun f hf => hinv (f.map e'.inv) (hf.map _)) _
  · rintro _ ⟨z, rfl⟩
    refine hP _ ⟨e.inv.app _ z, ?_⟩
    rw [h]
    exact congrArg (fun φ => (φ ≫ fibreMap F hs (NMarked.pt 0) ≫ e'.inv).app _ z) e.inv_hom_id
  · exact hcol K (g ≫ e'.inv) _ hK (he' K hK g y hg) hy

end LeftAction

namespace bilinearDomain

open InfinityCat.bilinearDomain

section Map

variable {V N N' M : SSet.{u}} (q : V ⟶ NFin.{u}) {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V} (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)
  (hM : rM ≫ q = sM ≫ NMarked.collapse)

variable (sN rN) in
/-- An object of the bar construction of `M` and `N` as an object of the bilinear domain of `N` and
`M`. -/
noncomputable abbrev ofBarSwap (hN : rN ≫ q = sN ≫ NMarked.collapse) :
    bar q sM rM sN rN hM hN ⟶ modulePairs sN rN sM rM :=
  ofBar q sM rM sN rN hM hN ≫ swap sM rM sN rN

variable (sN rN) in
/-- The bar construction is a base change of the bilinear domain of the modules in the other
order. -/
theorem isPullback_ofBarSwap (hN : rN ≫ q = sN ≫ NMarked.collapse) :
    IsPullback (ofBarSwap q sN rN sM rM hM hN) (bar.toDelta q sM rM sN rN hM hN)
      (toBase sN rN sM rM)
      (NMarked.cutBetween ≫ InfinityCat.NMarked.relabel NMarked.otherPoint) :=
  (isPullback_ofBar q sM rM sN rN hM hN).paste_horiz (isPullback_swap sM rM sN rN)

variable {q sM rM hM} {hN : rN ≫ q = sN ≫ NMarked.collapse} {hN' : rN' ≫ q = sN' ≫ NMarked.collapse}

/-- A map of the last modules on the bar constructions. -/
noncomputable abbrev mapBar (F : N ⟶ N') (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN) :
    bar q sM rM sN rN hM hN ⟶ bar q sM rM sN' rN' hM hN' :=
  barMap (rightRestrictionToMonoidal q sM rM hM) (leftActionMap F hs)
    (leftActionMap_restriction hs hr)

/-- The map of bar constructions is a base change of the map of bilinear domains. -/
theorem mapBar_ofBarSwap (F : N ⟶ N') (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN) :
    mapBar F hs hr ≫ ofBarSwap q sN' rN' sM rM hM hN' =
      ofBarSwap q sN rN sM rM hM hN ≫ mapFst sM rM F hs hr := by
  refine hom_ext ?_ ?_ ?_
  · simp only [Category.assoc, swap_fstVar, mapFst_fstVar, swap_fstVar_assoc, ofBar, pair_sndVar,
      pair_sndVar_assoc, barMap_snd_assoc, leftActionMap, pullback.lift_fst]
  · simp only [Category.assoc, swap_sndVar, mapFst_sndVar, ofBar, pair_fstVar, barMap_fst_assoc]
  · simp only [Category.assoc, swap_toBase, mapFst_toBase, ofBar, pair_toBase_assoc,
      barMap_barToBase_assoc]

end Map

section Adjunction

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {N N' : SSet.QCat.{u}}
  {sN : N.obj ⟶ NMarked.{u} Unit} {rN : N.obj ⟶ V} {sN' : N'.obj ⟶ NMarked.{u} Unit}
  {rN' : N'.obj ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {F : N ⟶ N'} {G : N' ⟶ N}
  {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver (lift sN rN) (lift sN' rN'))
  (hM : rM ≫ q = sM ≫ NMarked.collapse) (hN : rN ≫ q = sN ≫ NMarked.collapse)
  (hN' : rN' ≫ q = sN' ≫ NMarked.collapse)
  [Quasicategory (modulePairs sN rN sM rM)] [Quasicategory (modulePairs sN' rN' sM rM)]
  [hC : Quasicategory (bar q sM rM sN rN hM hN)] [hD : Quasicategory (bar q sM rM sN' rN' hM hN')]

/-- **An adjunction of modules gives one of bar constructions**, the base change of that of the
bilinear domains. -/
theorem exists_mapBar_adjunction :
    ∃ adj' : InfinityCat.Adjunction (C := ⟨bar q sM rM sN rN hM hN, hC⟩)
        (D := ⟨bar q sM rM sN' rN' hM hN', hD⟩)
        (ObjectProperty.homMk (mapBar F.hom (components_of_over hadj.1).1
          (components_of_over hadj.1).2))
        (ObjectProperty.homMk (mapBar G.hom (components_of_over hadj.2.1).1
          (components_of_over hadj.2.1).2)),
      adj'.counit ≫ ofBarSwap q sN' rN' sM rM hM hN' =
        ofBarSwap q sN' rN' sM rM hM hN' ▷ Δ[1] ≫ (mapFstAdjunction sM rM hadj).counit := by
  have h : (mapFstAdjunction sM rM hadj).IsOver (toBase sN rN sM rM) (toBase sN' rN' sM rM) := by
    simpa only [lift_fst] using (isOver_mapFstAdjunction sM rM hadj).comp_base (fst _ _)
  obtain ⟨F', G', adj', hover, hF, hG, hc⟩ := h.exists_of_isPullback
    (C' := ⟨_, hC⟩) (D' := ⟨_, hD⟩) (isPullback_ofBarSwap q sN rN sM rM hM hN)
    (isPullback_ofBarSwap q sN' rN' sM rM hM hN')
  obtain ⟨hFs, hFr⟩ := components_of_over hadj.1
  obtain ⟨hGs, hGr⟩ := components_of_over hadj.2.1
  obtain rfl : F' = ObjectProperty.homMk (mapBar F.hom hFs hFr) :=
    ObjectProperty.hom_ext _ ((isPullback_ofBarSwap q sN' rN' sM rM hM hN').hom_ext
      (hF.trans (mapBar_ofBarSwap F.hom hFs hFr).symm)
      (hover.1.trans (barMap_barToBase _ (leftActionMap_restriction hFs hFr)).symm))
  obtain rfl : G' = ObjectProperty.homMk (mapBar G.hom hGs hGr) :=
    ObjectProperty.hom_ext _ ((isPullback_ofBarSwap q sN rN sM rM hM hN).hom_ext
      (hG.trans (mapBar_ofBarSwap G.hom hGs hGr).symm)
      (hover.2.1.trans (barMap_barToBase _ (leftActionMap_restriction hGs hGr)).symm))
  exact ⟨adj', hc⟩

end Adjunction

end bilinearDomain

end FurtherNotions
