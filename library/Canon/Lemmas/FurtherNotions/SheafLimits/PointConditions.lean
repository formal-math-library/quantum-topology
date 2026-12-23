import Canon.DerivedGeometry.QCohFunctor
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.FunctorModule.ColimitMap
import Canon.Lemmas.InfinityCat.FunctorModule.Start

/-!
# Linear functors to sheaves, seen at the points

A linear functor from a DG category to the sheaves on a prestack gives for each dg point a family
of arrows of tuples of modules over its algebra.  The functor is linear and preserves small colimits
exactly if all these families are and do, and base change keeps these conditions.

## Main definitions and results

* `FurtherNotions.SheafLimits.pointFamily F y`: the family of a functor at a dg point.
* `FurtherNotions.SheafLimits.IsLinearFamily s A h`: the conditions on a family of arrows.
* `FurtherNotions.SheafLimits.isCocontinuousModuleFunctor_iff`: they are seen at the points.
* `FurtherNotions.SheafLimits.IsLinearFamily.of_edge`: base change keeps them.
* `FurtherNotions.SheafLimits.areNaturallyEquivalent_transport`: the end of a coCartesian transformation
  over an edge is the transport of its start.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.SheafLimits

section Transport

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- The end of a coCartesian transformation over an edge is the transport of its start. -/
theorem areNaturallyEquivalent_transport [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hF : IsAssociatedFunctor p f F) {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation p f.edge h) {g : K ⟶ fibre p s} {g' : K ⟶ fibre p t}
    (h₀ : ι₀ ≫ h = g ≫ (fibre p s).ι) (h₁ : ι₁ ≫ h = g' ≫ (fibre p t).ι) :
    AreNaturallyEquivalent (g ≫ F) g' := by
  have := hp.1
  obtain ⟨T, ⟨hT, hTc⟩, T₀, T₁⟩ := hF
  obtain ⟨c, c₀, c₁, cp, hc⟩ := hp.exists_invertible_between_ends (g ▷ Δ[1] ≫ T) h
    (by rw [hh.1, Category.assoc, hT, whiskerRight_snd_assoc])
    (by rw [h₀, ι₀_comp_assoc, T₀])
    (fun k => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hTc _) hh.2
  have hcp : c ≫ p = SSet.const t := by
    rw [cp, Category.assoc, hT, whiskerRight_snd_assoc, ι₁_snd_assoc, const_comp, comp_const,
      Edge.yonedaEquiv_symm_app_one]
  let m : K ⊗ Δ[1] ⟶ fibre p t := Subcomplex.lift c (range_le_fibre p t _ hcp)
  have hm : m ≫ (fibre p t).ι = c := Subcomplex.lift_ι _ _
  refine ⟨m, ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hm, c₀, ι₁_comp_assoc, T₁, Category.assoc]
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hm, c₁, h₁]
  · obtain ⟨w, hw, hwi⟩ := exists_invertible_fibre_edge (q := p) (s := t) (hc k)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hcp _) _).trans (const_app_one t
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1])))))
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' w) (Subtype.ext (hw.trans ?_)) hwi
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) =
      (fibre p t).ι.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hm]

end Transport

variable {k : Type u} [CommRing k] {M : SSet.{u + 1}}

attribute [local instance] quasicategory_dgAlgebra

/-- A family of arrows of tuples of modules over a dg algebra `A`, indexed by the objects of a
module `s : M ⟶ N(marked sets)`, is *linear and cocontinuous* if its arrows are coCartesian, the
starts of coCartesian edges of `M` are coCartesian, and the starts at the objects of the underlying
infinity-category of `M` are a functor to the modules over `A` that preserves small colimits. -/
structure IsLinearFamily (s : M ⟶ NMarked.{u + 1} Unit) (A : (DGAlgebra k) _⦋0⦌)
    (h : M ⊗ Δ[1] ⟶ moduleFamily k) : Prop where
  isCoCartesianEdge_arrow (x : M _⦋0⦌) : IsCoCartesianEdge (moduleFamilyProj k)
    (h.app _ (M.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])))
  isCoCartesianEdge_start (e : M _⦋1⦌) (he : IsCoCartesianEdge s e) :
    IsCoCartesianEdge (moduleFamilyProj k) ((ι₀ ≫ h).app _ e)
  preservesSmallColimits : ∃ G : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⟶
      (fibre (moduleOneProj k) A : SSet.{u + 1}),
    G ≫ (fibre (moduleOneProj k) A).ι ≫ (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      (fibre s (NMarked.pt 0)).ι ≫ ι₀ ≫ h ∧ SSet.PreservesSmallColimits.{u} G

/-- **Base change keeps linear families that preserve small colimits.** -/
theorem IsLinearFamily.of_edge [Algebra ℚ k] {s : M ⟶ NMarked.{u + 1} Unit}
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u + 1})] {A A' : (DGAlgebra k) _⦋0⦌}
    (a : Edge A A') (H : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ moduleFamily k)
    (hH : H ≫ moduleFamilyProj k = lift (snd _ _ ≫ SSet.yonedaEquiv.symm a.edge)
      (fst _ _ ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry (s ≫ NMarked.forgetMarkedArrow)))
    (hc : ∀ z : (M ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (H.app _ ((M ⊗ Δ[1] : SSet.{u + 1}).σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1]))))
    (h : IsLinearFamily s A (ι₀ ≫ H)) : IsLinearFamily s A' (ι₁ ≫ H) := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hc' (z : (M ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) : IsCoCartesianEdge (moduleFamilyProj k)
      (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) :=
    (congrArg (fun w => IsCoCartesianEdge (moduleFamilyProj k)
      (H.app _ (w, SSet.yonedaEquiv (𝟙 Δ[1])))) (const_app_one (A := Δ[1]) z
        (SSet.yonedaEquiv (𝟙 Δ[1])))).mpr (hc z)
  have key (e : (M ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)
      (he : IsCoCartesianEdge (moduleFamilyProj k) ((ι₀ ≫ H).app _ e)) :
      IsCoCartesianEdge (moduleFamilyProj k) ((ι₁ ≫ H).app _ e) :=
    isCoCartesianEdge_app_end hM.1 H e he hc'
  refine ⟨fun x => key _ (h.isCoCartesianEdge_arrow x),
    fun e he => key _ (h.isCoCartesianEdge_start e he), ?_⟩
  obtain ⟨G, hG, hGc⟩ := h.preservesSmallColimits
  let i := (fibre s (NMarked.pt 0)).ι
  let J := (i ≫ ι₀) ▷ Δ[1] ≫ H
  have hH₁ : H ≫ moduleFamilyToAlgebra k = snd _ _ ≫ SSet.yonedaEquiv.symm a.edge := by
    have := hH =≫ fst _ _
    rwa [moduleFamilyProj, Category.assoc, lift_fst, lift_fst] at this
  have hH₂ : H ≫ moduleFamilyToNFin k = fst _ _ ≫ (β_ _ _).hom ≫
      MonoidalClosed.uncurry (s ≫ NMarked.forgetMarkedArrow) := by
    have := hH =≫ snd _ _
    rwa [moduleFamilyProj, Category.assoc, lift_snd, lift_snd] at this
  have hJ : J ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have := hG =≫ moduleFamilyToNFin k
    rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, Category.assoc,
      Category.assoc, Category.assoc, hH₂, ι₀_fst_assoc] at this
    rw [Category.assoc, hH₂, whiskerRight_fst_assoc, Category.assoc, ← this, comp_const]
  let J' : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    Subcomplex.lift J (range_le_fibre _ _ _ hJ)
  have hJ' : J' ≫ (fibre _ _).ι = J := Subcomplex.lift_ι _ _
  have hJa : J' ≫ moduleOneProj k = snd _ _ ≫ SSet.yonedaEquiv.symm a.edge := by
    rw [← Category.assoc, hJ', Category.assoc, hH₁, whiskerRight_snd_assoc]
  have hJc : IsCoCartesianTransformation (moduleOneProj k) a.edge J' :=
    ⟨hJa, fun x => IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hJ', lift_whiskerRight_assoc, const_comp]
      exact hc' _)⟩
  have hJ₀ : ι₀ ≫ J' = G ≫ (fibre (moduleOneProj k) A).ι := by
    rw [← cancel_mono (fibre (moduleFamilyToNFin k) _).ι, Category.assoc, Category.assoc, hJ', hG,
      ι₀_comp_assoc, Category.assoc]
  let G' : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⟶ (fibre (moduleOneProj k) A' : SSet.{u + 1}) :=
    Subcomplex.lift (ι₁ ≫ J') (range_le_fibre _ _ _ (by
      rw [Category.assoc, hJa, ι₁_snd_assoc, const_comp, Edge.yonedaEquiv_symm_app_one]))
  have hG' : G' ≫ (fibre _ _).ι = ι₁ ≫ J' := Subcomplex.lift_ι _ _
  refine ⟨G', ?_, ?_⟩
  · rw [reassoc_of% hG', hJ', ι₁_comp_assoc, Category.assoc]
  have hv (v : (DGAlgebra k) _⦋0⦌) : Quasicategory (fibre (moduleOneProj k) v : SSet.{u + 1}) := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    have : Quasicategory (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) :=
      quasicategory_moduleCategory R
    exact quasicategory_of_iso (moduleFibreIso _).symm
  have := hv A
  have := hv A'
  refine (preservesSmallColimits_iff _).2 fun K hK c x hx => ?_
  obtain ⟨F, hF, hFK⟩ :=
    _root_.FurtherTheory.SheafColimits.exists_transport_preservesColimits hK a
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent (areNaturallyEquivalent_transport
    (hM.of_isPullback isPullback_moduleOneProj) hF hJc hJ₀ hG'.symm) hx.1).1
      (hFK _ _ ((preservesSmallColimits_iff _).1 hGc K hK c x hx))

variable [Algebra ℚ k] {Y : Prestack k}

/-- The module of a tuple of sheaves at a dg point, in the family of all modules. -/
abbrev valueAt (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y

/-- The family of arrows of tuples of modules at a dg point `y` that a functor to the sheaves on a
prestack gives. -/
def pointFamily (F : M ⟶ sheafModule Y) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    M ⊗ Δ[1] ⟶ moduleFamily k :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (F ≫ functorModule.arrow (qcohProj Y)
    (pullback (toPoint Y)) (valueAt Y y))

/-- The tuple of sheaves at the start of the arrow that an object of the module of sheaves is. -/
abbrev startSheaf (Y : Prestack k) : sheafModule Y ⟶ (QCohTensor Y : SSet.{u + 1}) :=
  (Limits.pullback.fst _ _ ≫ selfModule.arrow (qcohProj Y)) ≫ arrowEnd _ 0

theorem ι₀_pointFamily (F : M ⟶ sheafModule Y) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ι₀ ≫ pointFamily F y = F ≫ startSheaf Y ≫ valueAt Y y := by
  have h (G : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (moduleFamily k)) :
      ι₀ ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry G = G ≫ arrowEnd _ 0 := by
    rw [MonoidalClosed.uncurry_eq]
    rfl
  refine (h _).trans ?_
  change (F ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow (qcohProj Y) ≫
    (ihom _).map (valueAt Y y)) ≫ arrowEnd _ 0 = _
  simp only [Category.assoc, map_arrowEnd]

/-- A simplex of the family of a functor at a point. -/
theorem pointFamily_eq (F : M ⟶ sheafModule Y) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    pointFamily F y = (β_ _ _).hom ≫ MonoidalClosed.uncurry (F ≫ Limits.pullback.fst _ _ ≫
      selfModule.arrow (qcohProj Y)) ≫ valueAt Y y := by
  rw [← MonoidalClosed.uncurry_natural_right]
  rfl

/-- An edge of tuples of sheaves is coCartesian exactly if its values at all points are. -/
theorem isCoCartesianEdge_qcohProj_iff (e : (QCohTensor Y : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (qcohProj Y) e ↔ ∀ y, IsCoCartesianEdge (moduleFamilyProj k)
      ((valueAt Y y).app _ e) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine ((isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj_iff e).trans
    (forall_congr' fun y => iff_of_eq (congrArg (IsCoCartesianEdge _) ?_))
  exact congrArg (fun w => (familiesMap (moduleFamilyProj k) _).app _ (w, e))
    (const_app_one y e).symm

/-- An edge of the module of sheaves on which a coCartesian edge acts is coCartesian exactly if the
values of its starts at all points are. -/
theorem isCoCartesianEdge_sheafModule_iff (e : (sheafModule Y : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (qcohProj (point k))
      ((functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y))).app _ e)) :
    IsCoCartesianEdge (functorModule.toBase (qcohProj Y) (pullback (toPoint Y))) e ↔
      ∀ y, IsCoCartesianEdge (moduleFamilyProj k) ((startSheaf Y ≫ valueAt Y y).app _ e) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hY := isSymmetricMonoidal_qcohProj hq Y
  have hm := isCommutativeModule_selfModule hY
  have hp := isSymMonFunctor_pullback hq (toPoint Y)
  have h₁ := (TransformationArrows.isCoCartesianEdge_toBase_iff (α := MarkedFin.forgetMarked)
    hY.isCoCartesianFibration
    ((pullback.fst (selfModule.toAlgebra (qcohProj Y)) (pullback (toPoint Y))).app _ e)).trans
      (isCoCartesianEdge_qcohProj_iff _)
  exact ⟨fun h => h₁.1 (hm.isCoCartesianEdge_components (isSymmetricMonoidal_qcohProj hq _) hp h).1,
    fun h => hm.isCoCartesianEdge_restrictAlong hp.1 (h₁.2 h) he⟩

/-- A functor to the sheaves, as objects of their module, preserves small colimits exactly if its
values at all points do. -/
theorem preservesSmallColimits_sheafModule_iff {X : SSet.{u + 1}} [Quasicategory X]
    (G : X ⟶ (fibre (functorModule.toBase (qcohProj Y) (pullback (toPoint Y))) (NMarked.pt 0) :
      SSet.{u + 1})) :
    SSet.PreservesSmallColimits.{u} G ↔ ∀ y, SSet.PreservesSmallColimits.{u}
      ((G ≫ functorModuleFamily (qcohProj Y) (pullback (toPoint Y)) 0) ≫
        underlyingEvaluation Y y) := by
  have hΦ := LinearSheaves.isEquivalence_functorModuleFamily Y
  have := hΦ.1
  have hY : Quasicategory (QCoh Y : SSet.{u + 1}) :=
    (LinearSheaves.isStableCategory_qcoh Y).quasicategory
  have hev (y) : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
    rw [← hR]
    exact quasicategory_moduleCategory R
  have hd {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :=
    (_root_.FurtherTheory.SheafColimits.hasColimitsOfShape_qcoh_and_detects hK Y).2
  refine ⟨fun h y => PresentableObj.preservesSmallColimits_comp
    (PresentableObj.preservesSmallColimits_comp h hΦ.preservesSmallColimits)
    ((preservesSmallColimits_iff _).2 fun K hK d x hx => (hd hK d x hx.1).1 hx y), fun h => ?_⟩
  refine preservesSmallColimits_of_comp_isEquivalence hΦ
    ((preservesSmallColimits_iff _).2 fun K hK d x hx => (hd hK _ _ ?_).2 fun y =>
      (preservesSmallColimits_iff _).1 (h y) K hK d x hx)
  rw [← Category.assoc, hx.1, SSet.const_comp]

/-- The functor of a family at a point to the modules there, on the underlying infinity-category. -/
theorem preservesSmallColimits_pointFamily_iff {s : M ⟶ NMarked.{u + 1} Unit}
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u + 1})] (F : M ⟶ sheafModule Y)
    (hF : F ≫ functorModule.toBase (qcohProj Y) (pullback (toPoint Y)) = s)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} ((fibreMap F hF (NMarked.pt 0) ≫
        functorModuleFamily (qcohProj Y) (pullback (toPoint Y)) 0) ≫ underlyingEvaluation Y y) ↔
      ∃ G : (fibre s (NMarked.pt 0) : SSet.{u + 1}) ⟶
          (fibre (moduleOneProj k) ((dgPoints.algebra Y).app _ y) : SSet.{u + 1}),
        G ≫ (fibre (moduleOneProj k) _).ι ≫
            (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
          (fibre s (NMarked.pt 0)).ι ≫ ι₀ ≫ pointFamily F y ∧
            SSet.PreservesSmallColimits.{u} G := by
  let v := (dgPoints.algebra Y).app _ y
  have hv : Quasicategory (underlying (modProj v) : SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ := exists_algebraVertex_eq v
    rw [← hR]
    exact quasicategory_moduleCategory R
  have hv' := quasicategory_of_iso (moduleFibreIso v).symm
  have hi := isEquivalence_of_isIso_map (moduleFibreIso v).hom
  have hι : ((fibreMap F hF (NMarked.pt 0) ≫
        functorModuleFamily (qcohProj Y) (pullback (toPoint Y)) 0) ≫ underlyingEvaluation Y y) ≫
      (underlying (modProj v)).ι ≫ (Mod v).ι =
        (fibre s (NMarked.pt 0)).ι ≫ ι₀ ≫ pointFamily F y := by
    have e₁ : underlyingEvaluation Y y ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
        (QCoh Y).ι ≫ valueAt Y y :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Mod v).ι) (Subcomplex.lift_ι _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg ((QCoh Y).ι ≫ ·) (Subcomplex.lift_ι _ _))))
    have e₂ := functorModuleFamily_ι (qcohProj Y) (pullback (toPoint Y)) 0
    have e₃ : fibreMap F hF (NMarked.pt 0) ≫ (fibre _ _).ι = (fibre s _).ι ≫ F :=
      Subcomplex.lift_ι _ _
    rw [ι₀_pointFamily, Category.assoc, e₁, Category.assoc]
    exact (congrArg (fibreMap F hF (NMarked.pt 0) ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ valueAt Y y) e₂).trans (Category.assoc _ _ _)))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ startSheaf Y ≫ valueAt Y y) e₃).trans
          (Category.assoc _ _ _)))
  refine ⟨fun h => ⟨_ ≫ (moduleFibreIso v).inv, ?_, PresentableObj.preservesSmallColimits_comp h
    (isEquivalence_of_isIso_map (moduleFibreIso v).inv).preservesSmallColimits⟩, ?_⟩
  · have e₀ : (moduleFibreIso v).inv ≫ (fibre (moduleOneProj k) v).ι ≫
        (fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
          (underlying (modProj v)).ι ≫ (Mod v).ι :=
      (congrArg ((moduleFibreIso v).inv ≫ ·) (fibreFibreIso_hom_ι _ _ _ _).symm).trans
        (Iso.inv_hom_id_assoc _ _)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₀).trans hι)
  · rintro ⟨G, hG, h⟩
    have e : (fibreMap F hF (NMarked.pt 0) ≫
        functorModuleFamily (qcohProj Y) (pullback (toPoint Y)) 0) ≫ underlyingEvaluation Y y =
          G ≫ (moduleFibreIso v).hom := by
      refine (cancel_mono (underlying (modProj v)).ι).1 ((cancel_mono (Mod v).ι).1 ?_)
      rw [Category.assoc, hι, ← hG, Category.assoc, Category.assoc]
      exact congrArg (G ≫ ·) (fibreFibreIso_hom_ι _ _ _ _).symm
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp h hi.preservesSmallColimits

/-- The arrows of the family of a functor at a point are coCartesian. -/
theorem isCoCartesianEdge_pointFamily (F : M ⟶ sheafModule Y)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (x : M _⦋0⦌) : IsCoCartesianEdge (moduleFamilyProj k)
      ((pointFamily F y).app _ (M.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1]))) := by
  let g : M ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (QCohTensor Y : SSet.{u + 1}) :=
    F ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow (qcohProj Y)
  have h : IsCoCartesianEdge (qcohProj Y) (ihomEdge (g.app _ x)) := by
    have h := ((F ≫ Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _ :
      M ⟶ (coCartesianArrows (qcohProj Y) : SSet.{u + 1})).app _ x).2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id] at h
    exact h
  refine (congrArg (IsCoCartesianEdge _) ?_).mp ((isCoCartesianEdge_qcohProj_iff _).1 h y)
  rw [pointFamily_eq, ihomEdge_app]
  have e : (lift (𝟙 Δ[1]) (SSet.const x)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) =
      (β_ M Δ[1]).hom.app (op ⦋1⦌) (M.σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) :=
    Prod.ext rfl (const_app_one (A := Δ[1]) x (SSet.yonedaEquiv (𝟙 Δ[1])))
  exact congrArg ((MonoidalClosed.uncurry g ≫ valueAt Y y).app _) e

/-- **Linear functors that preserve small colimits are seen at the points.** -/
theorem isCocontinuousModuleFunctor_iff
    {s : (Vect k : SSet.{u + 1}) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hs : s ≫ evaluation (point k) (groundPoint k) = 𝟙 _) (C : CocompleteDGCategory k)
    (F : C.total ⟶ sheafModule Y) (hF : F ≫ (sheafCategory Y).toBase = C.toBase)
    (hFs : F ≫ functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y)) = C.toVect ≫ s) :
    IsCocontinuousModuleFunctor.{u} C.toBase C.toVect (sheafCategory Y).toBase
        (sheafCategory Y).toVect F ↔
      ∀ y, IsLinearFamily C.toBase ((dgPoints.algebra Y).app _ y) (pointFamily F y) := by
  have := C.isStableCategory.quasicategory
  have hv : F ≫ (sheafCategory Y).toVect = C.toVect := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evaluation (point k) (groundPoint k))
      hFs).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (C.toVect ≫ ·) hs).trans (Category.comp_id _)
  have ha (e : C.total _⦋1⦌) (he : IsCoCartesianEdge C.toBase e) :
      IsCoCartesianEdge (qcohProj (point k))
        ((functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y))).app _ (F.app _ e)) := by
    rw [← evaluation_proj (point k) (groundPoint k),
      isCoCartesianEdge_comp_iff_of_rlp LinearSheaves.rlp_evaluation_point]
    have h := C.isCommutativeModule.isCoCartesianEdge_map e he
    rw [← hv] at h
    exact h
  have hc := preservesSmallColimits_sheafModule_iff (fibreMap F hF (NMarked.pt 0))
  constructor
  · rintro ⟨-, _, h₁, h₂⟩ y
    exact ⟨isCoCartesianEdge_pointFamily F y, fun e he => by
      rw [ι₀_pointFamily]
      exact (isCoCartesianEdge_sheafModule_iff _ (ha e he)).1 (h₁ e he) y,
      (preservesSmallColimits_pointFamily_iff F hF y).1 (hc.1 h₂ y)⟩
  · intro h
    refine ⟨hv, hF, fun e he => (isCoCartesianEdge_sheafModule_iff _ (ha e he)).2 fun y => ?_,
      hc.2 fun y => (preservesSmallColimits_pointFamily_iff F hF y).2 (h y).preservesSmallColimits⟩
    have := (h y).isCoCartesianEdge_start e he
    rw [ι₀_pointFamily] at this
    exact this

end FurtherNotions.SheafLimits

end
