import Canon.Lemmas.InfinityCat.ModuleUnit.Action
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.FurtherNotions.ModuleUnit.Underlying

/-!
# The action on a presentable module is bilinear

Over the empty set an action is the transport that lets the one point act, at the family of the
two variables, so it is an action functor of the restriction along the cut functor.  For a module
in presentable infinity-categories it therefore preserves small colimits in each variable.

## Main results

* `InfinityCat.IsSelfAction.isBilinearFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace IsSelfAction

/-- The end of a family of coCartesian edges over a component, restricted to the pairs over the
empty set, is the transport of the start. -/
theorem areNaturallyEquivalent_component (h : IsCommutativeModule q s r)
    {G : MarkedFin.{u} (Fin 2) ⥤ MarkedFin.{u} Unit} (α : MarkedFin.promote ⟶ G)
    {φ : Edge (NMarked.pt.{u} (ι := Unit) 1) (NMarked.pt 0)}
    (hφ : φ.edge = ComposableArrows.mk₁ (α.app (MarkedFin.of.{u} (ι := Fin 2) 0)))
    {H : selfDomain q s r ⊗ Δ[1] ⟶ M}
    (hH : H ≫ s = selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy α)
    (hHc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    {L : (fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0) : SSet.{u}) ⟶
      fibre s (NMarked.pt 1)}
    (hL : L ≫ (fibre s _).ι = (fibre (selfDomain.toBase q s r) _).ι ≫ ι₀ ≫ H)
    {F : (fibre s (NMarked.pt.{u} (ι := Unit) 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s φ F)
    {E : (fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0) : SSet.{u}) ⟶
      fibre s (NMarked.pt 0)}
    (hE : E ≫ (fibre s _).ι = (fibre (selfDomain.toBase q s r) _).ι ≫ ι₁ ≫ H) :
    AreNaturallyEquivalent (L ≫ F) E := by
  obtain ⟨g, hg, hg₀, hg₁⟩ := hF
  let ι := (fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0)).ι
  refine IsCoCartesianFibration.areNaturallyEquivalent_transport h.isCoCartesianFibration φ
    (h := L ▷ Δ[1] ≫ g) (h' := ι ▷ Δ[1] ≫ H) ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg.1).trans
      (whiskerRight_snd_assoc _ _ _))
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hg.2 _
  · refine ((Category.assoc _ _ _).trans (congrArg (ι ▷ Δ[1] ≫ ·) hH)).trans ?_
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [fibre_ι_comp]
    exact (const_whiskerRight_nerveHomotopy _ _ _).trans
      (congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) hφ.symm)
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hHc _
  · refine ((ι₀_comp_assoc _ _).trans (congrArg (L ≫ ·) hg₀)).trans (hL.trans ?_)
    exact (ι₀_comp_assoc _ _).symm
  · exact ((ι₁_comp_assoc _ _).trans (congrArg (L ≫ ·) hg₁)).trans (Category.assoc _ _ _).symm
  · exact (ι₁_comp_assoc _ _).trans hE.symm

/-- **The action on a module in presentable infinity-categories is bilinear.** -/
theorem isBilinearFunctor (hM : IsPresentableCommutativeModule.{w} q s r)
    {h : IsCommutativeModule q s r} {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act) :
    modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r s r
      act := by
  refine modulePairs.isBilinearFunctor_iff.2
    ⟨ha.comp_algebra, ha.comp_base, ha.isCoCartesianEdge_map, ?_⟩
  obtain ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, hact⟩ := id ha
  obtain ⟨_, hl, ⟨hQ, -⟩, hT⟩ := hM
  have hq := h.isSymmetricMonoidal
  let r' := commutativeModuleRestrictionToMonoidal q s r h.comp_eq
  have sq : IsPullback (pullback.fst s NMarked.cut.{u}) (r' ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show r' ≫ associativeMonoidal q = pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have sqq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have hv₀ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NMarked.pt 1 :=
    ComposableArrows.ext₀ rfl
  have hv : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NFin.pt 1 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq hv₀
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hv₁
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sqq hv
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hl.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 1)
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NFin.pt.{u} 1)
  have hA : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) := by
    have : InnerFibration (associativeMonoidal q) :=
      Straightening.innerFibration_of_isPullback sqq hq.isCoCartesianFibration.1
    exact quasicategory_fibre _ _
  -- an action functor
  obtain ⟨F, hF, -, -, I, hI, -⟩ := hl.segal 1
  obtain ⟨D, hD⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
  have hδ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by
    ext i; fin_cases i; rfl
  have hDT : AreNaturallyEquivalent D
      (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ I ≫ D) := by
    simpa only [Category.id_comp, Category.assoc] using hI.comp_right D
  have hF₀ : IsAssociatedFunctor (r' ≫ associativeMonoidal q)
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) F := by
    rw [hδ]
    exact hF
  have : Quasicategory (fibre (pullback.snd q (NDelta.cut.{u} 1))
      (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) := hA
  have hTc := hT (I ≫ D) ⟨F, D, hF₀, hD, hDT⟩
  have hF' := exists_isAssociatedFunctor_app_of_isPullback sq h.isCoCartesianFibration _
    (NMarked.forgetEdge Unit 1) map_cut_endEdge e₁ he₁ e₀ he₀ hv₁ hv₀ hF₀
  have hD' := exists_isAssociatedFunctor_app_of_isPullback sq h.isCoCartesianFibration _
    NMarked.actEdge map_cut_startEdge e₁ he₁ e₀ he₀ hv₁ hv₀ hD
  -- the family of the two variables
  let B := selfDomain q s r
  let ι := (fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0)).ι
  let Λ : B ⊗ Δ[1] ⟶ M := σ ▷ Δ[1] ≫ promotedLifts.homotopy s
  have hΛs : Λ ≫ s = selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetPromoted := by
    simp only [Λ, Category.assoc, promotedLifts.homotopy_comp]
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [section_toBase hσ]
    rfl
  have hΛ₀ : ι₀ ≫ Λ = ι₀ ≫ ζ := by rw [hζ₀, ι₀_comp_assoc]
  let L : (fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0) : SSet.{u}) ⟶
      fibre s (NMarked.pt 1) :=
    Subcomplex.lift (ι ≫ ι₀ ≫ Λ) (range_le_fibre s (NMarked.pt 1) _ (by
      rw [Category.assoc, Category.assoc, hΛs]
      refine (congrArg (ι ≫ ·) ((ι₀_comp_assoc _ _).trans
        (congrArg (_ ≫ ·) (ι₀_nerveHomotopy MarkedFin.forgetPromoted)))).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (fibre_ι_comp _ _)).trans ((const_comp _ _).trans ?_)
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have hL : L ≫ (fibre s _).ι = ι ≫ ι₀ ≫ Λ := Subcomplex.lift_ι _ _
  have hsnd : AreNaturallyEquivalent (L ≫ e₁.inv ≫ F ≫ e₀.hom)
      (selfDomain.fibreSnd q s r 0) := by
    refine areNaturallyEquivalent_component h MarkedFin.forgetPromoted ?_ hΛs (fun k => ?_) hL
      hF' ?_
    · refine congrArg ComposableArrows.mk₁ (funext fun (i : Fin 1) => ?_)
      obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
      rfl
    · simp only [Λ, lift_whiskerRight_assoc, const_comp]
      exact TransformationArrows.isCoCartesianEdge_homotopy s _ _
    · refine (fibreMapOver_ι _ _ _ _).trans (congrArg (ι ≫ ·) ?_)
      rw [ι₁_comp_assoc, section_sndVar hσ]
  have hact' : AreNaturallyEquivalent (L ≫ e₁.inv ≫ D ≫ e₀.hom)
      (fibreMapOver (NMarked.relabel NMarked.keepBoth) act ha.comp_base
        (NMarked.pt.{u} (ι := Fin 2) 0)) := by
    refine areNaturallyEquivalent_component h MarkedFin.mergePromoted ?_ hζs hζc
      (hL.trans (congrArg (ι ≫ ·) hΛ₀)) hD' ?_
    · refine congrArg ComposableArrows.mk₁ (funext fun (i : Fin 1) => ?_)
      obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
      rfl
    · refine (fibreMapOver_ι _ _ _ _).trans (congrArg (ι ≫ ·) ?_)
      exact hact.symm
  -- the first variable
  obtain ⟨S, hSe, hS⟩ := selfModule.exists_isEquivalence_underlying hq
  have hSc : IsEquivalence (S ≫ c.inv) :=
    hSe.comp (@isEquivalence_of_isIso _ _ c.inv inferInstance hSe.2.1)
  have hfst : L ≫ e₁.inv ≫ fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) =
      selfDomain.fibreFst q s r 0 ≫ S ≫ c.inv := by
    refine (cancel_mono c.hom).1 ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine (cancel_mono (underlying q).ι).1 ?_
    simp only [Category.assoc]
    refine (congrArg (fun z => L ≫ e₁.inv ≫ fibreMap r' rfl _ ≫ z) hc).trans ?_
    refine Eq.trans ?_ ((congrArg (selfDomain.fibreFst q s r 0 ≫ ·) hS).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (selfDomain.fibreFst_ι (s := s) (r := r) 0)).trans (Category.assoc _ _ _)))).symm
    have e : e₁.inv ≫ fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ≫ (fibre _ _).ι ≫
        pullback.fst q (NDelta.cut.{u} 1) = (fibre s (NMarked.pt 1)).ι ≫ r := by
      rw [Iso.inv_comp_eq]
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1))
        (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg ((fibre _ _).ι ≫ ·) (pullback.lift_fst _ _ _))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ r) he₁.symm).trans (Category.assoc _ _ _))
    refine ((congrArg (L ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r) hL).trans (Category.assoc _ _ _)))).trans ?_
    refine congrArg (ι ≫ ·) ?_
    have e' : selfDomain.fstVar q s r ▷ Δ[1] ≫ selfModule.homotopy q = Λ ≫ r := by
      rw [Category.assoc, ← promotedLifts.toSelf_homotopy h, ← comp_whiskerRight_assoc σ,
        ← promotedLifts.toDomain_fstVar h, reassoc_of% hσ]
    rw [Category.assoc, ← e', ι₀_comp_assoc]
    exact congrArg (selfDomain.fstVar q s r ≫ ·)
      (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked)
  -- the functor of two variables
  refine ⟨((S ≫ c.inv) ▷ _) ≫ ((Iso.refl _).hom ⊗ₘ e₀.inv) ≫ (I ≫ D) ≫ e₀.hom,
    (hTc.conj (Iso.refl _) e₀.symm e₀).whiskerRight_comp ?_, hact'.symm.trans ?_⟩
  · have := hSc.1
    exact hSc.preservesSmallColimits
  have : Quasicategory (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) := hQ
  have h₁ := hDT.comp_left (L ≫ e₁.inv) |>.comp_right e₀.hom
  have h₂ : AreNaturallyEquivalent
      (lift (L ≫ e₁.inv ≫ fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (L ≫ e₁.inv ≫ F))
      (lift (selfDomain.fibreFst q s r 0 ≫ S ≫ c.inv) (selfDomain.fibreSnd q s r 0 ≫ e₀.inv)) := by
    refine Operators.areNaturallyEquivalent_lift (hfst ▸ areNaturallyEquivalent_refl _) ?_
    have := hsnd.comp_right e₀.inv
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
  have h₃ := h₂.comp_right ((I ≫ D) ≫ e₀.hom)
  simp only [Category.assoc, comp_lift_assoc] at h₁ h₃
  refine h₁.trans (h₃.trans ?_)
  refine (congrArg (AreNaturallyEquivalent _) ?_).mpr (areNaturallyEquivalent_refl _)
  simp only [bilinearDomain.ends, Iso.refl_hom]
  rfl

end IsSelfAction

end InfinityCat
