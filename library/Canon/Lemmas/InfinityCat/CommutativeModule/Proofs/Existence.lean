import Canon.Bridge.Proofs.InfinityCat.TensorPairing.Bilinear
import Canon.Lemmas.InfinityCat.CommutativeModule.OfRestriction
import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.DescendedModule
import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.IntervalObjects
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.Supplements.LeftActions.Equivalence
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Extension

/-!
# Every left action comes from a module

Let `q` be a symmetric monoidal infinity-category.  Every infinity-category that is left tensored
over the monoidal infinity-category underlying `q` is the restriction along the cut functor of a
module over `q` (compare Lurie, *Higher algebra*, Corollary 4.5.1.5).  The module is descended from
the families of objects of `q` with an object over the products to which they are absorbed.

## Main results

* `InfinityCat.exists_isCommutativeModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.FirstVertex MonoidalClosed FurtherNotions

namespace InfinityCat.ModuleExistence

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {r : M ⟶ associativeMonoidalTotal q}

/-- In a pullback square the fibres are equivalent. -/
theorem isEquivalence_fibreMapOver_fst {A B S T : SSet.{u}} {a : A ⟶ S} {b : B ⟶ T}
    [InnerFibration b] {g : S ⟶ T} {t : A ⟶ B} (sq : IsPullback t a b g) (s : S _⦋0⦌) :
    IsEquivalence (fibreMapOver g t sq.w s) := by
  have : InnerFibration a := ⟨MorphismProperty.of_isPullback sq InnerFibration.mem⟩
  have : Quasicategory (fibre a s : SSet.{u}) := quasicategory_fibre a s
  refine (congrArg IsEquivalence ((cancel_mono (fibre b _).ι).1 ?_)).mp
    (isEquivalence_of_isIso (fibreIsoOfIsPullback sq s).hom)
  rw [fibreMapOver_ι, fibreIsoOfIsPullback_hom_ι]

/-- A map of coCartesian fibrations that keeps coCartesian edges is an equivalence as soon as it is
one on the fibres over the first vertices. -/
theorem isEquivalence_of_firstVertex {B X N P : SSet.{u}} [Quasicategory B] {s : X ⟶ B} {t : N ⟶ B}
    {a : P ⟶ X} {p : P ⟶ nerve B.Elements} (hs : IsCoCartesianFibration s)
    (ht : IsCoCartesianFibration t) (sq : IsPullback a p s (firstVertex B)) {F : X ⟶ N}
    (hF : F ≫ t = s)
    (hFc : ∀ e : X _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge t (F.app _ e))
    (h : ∀ c, IsEquivalence (fibreMapOver (firstVertex B) (a ≫ F)
      (by rw [Category.assoc, hF, sq.w]) c)) : IsEquivalence F := by
  subst hF
  refine isEquivalence_of_fibrewise ht hs hFc fun x => ?_
  obtain ⟨c, rfl⟩ := exists_firstVertex_eq x
  have := hs.1
  exact (isEquivalence_fibreMapOver_fst sq c).of_comp_left (h c)

/-- The objects of a left-tensored infinity-category over the first interval of a chain have images
over the last vertices. -/
theorem exists_lastVertices (hr : IsLeftTensored (associativeMonoidal q) r) {P : SSet.{u}}
    {a : P ⟶ M} {p : P ⟶ nerve (NDelta.{u} 1).Elements}
    (sq : IsPullback a p (r ≫ associativeMonoidal q) (firstVertex (NDelta.{u} 1))) :
    ∃ (κ : P ⟶ coCartesianArrowsOver (r ≫ associativeMonoidal q) lastVerticesArrows)
      (hκ : κ ≫ coCartesianArrowsOver.proj _ _ = p), κ ≫ coCartesianArrowsOver.start _ _ = a ∧
      (∀ e : P _⦋1⦌, IsCoCartesianEdge p e →
        IsCoCartesianEdge (coCartesianArrowsOver.proj _ _) (κ.app _ e)) ∧
      ∀ c, IsEquivalence (fibreMap κ hκ c) := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hM := hr.isCoCartesianFibration
  obtain ⟨κ, -, hκ, hκa⟩ := coCartesianArrowsOver.exists_extension
    (g := lastVerticesArrows) hM (⊥ : P.Subcomplex).ι
    (Subcomplex.isInitialBot.to _) p a (Subcomplex.isInitialBot.hom_ext _ _)
    (by rw [sq.w, lastVerticesArrows_start]) (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨κ, hκ, hκa, fun e he => (coCartesianArrowsOver.isCoCartesianEdge_proj_iff hM _).2 ?_,
    fun c => ?_⟩
  · rw [← NatTrans.comp_app_apply, hκa]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM sq e).2 he
  · have := hM.1
    refine (coCartesianArrowsOver.isEquivalence_startFibre (f := lastVerticesArrows) hM
      c).of_comp_right ((congrArg IsEquivalence ((cancel_mono (fibre _ _).ι).1 ?_)).mp
        (AssociatedMap.isEquivalence_fibreMapOver_congr lastVerticesArrows_start.symm
          (h' := by rw [lastVerticesArrows_start, sq.w]) (isEquivalence_fibreMapOver_fst sq c)))
    rw [Category.assoc, fibreMapOver_ι, fibreMapOver_ι, Straightening.fibreMap_ι_assoc, hκa]

/-- **The restriction of the descended module.**  Along the cut functor the descended family is the
given left-tensored infinity-category. -/
theorem exists_restriction (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    ∃ (N : SSet.{u}) (s : N ⟶ NMarked.{u} Unit) (t : N ⟶ V) (h : t ≫ q = s ≫ NMarked.collapse)
      (F : M ⟶ commutativeModuleRestriction s),
      InfinityCat.IsIsofibration (pullback.lift t s h) ∧ IsCoCartesianFibration s ∧
      (∀ e : N _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (t.app _ e)) ∧
      F ≫ pullback.snd _ _ = r ≫ associativeMonoidal q ∧ IsEquivalence F ∧
      AreNaturallyEquivalentOver (associativeMonoidal q)
        (F ≫ commutativeModuleRestrictionToMonoidal q s t h) r := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨N, S, Φ, hΦ, hS, hN, hNc, hΦc, hΦe, hΦS⟩ := exists_descended hq hr
  have hM := hr.isCoCartesianFibration
  have sqT := IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit))
  have hρ := hq.1.of_isPullback sqT
  have h : (S ≫ pullback.fst _ _) ≫ q = (S ≫ pullback.snd _ _) ≫ NMarked.collapse := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hlift : pullback.lift (S ≫ pullback.fst _ _) (S ≫ pullback.snd _ _) h = S :=
    pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have sqN := IsPullback.of_hasPullback (S ≫ pullback.snd q NMarked.collapse) NMarked.cut.{u}
  have hN' := hN.of_isPullback sqN
  have sq := IsPullback.of_hasPullback (r ≫ associativeMonoidal q) (firstVertex (NDelta.{u} 1))
  obtain ⟨κ, hκ, hκa, hκc, hκe⟩ := exists_lastVertices hr sq
  have hΘ₀ : (κ ≫ toAbsorbedObjects hq hr ≫ Φ) ≫ S ≫ pullback.snd _ _ =
      (pullback.fst _ _ ≫ r ≫ associativeMonoidal q) ≫ NMarked.cut := by
    rw [Category.assoc, Category.assoc, hΦ, ← Category.assoc (toAbsorbedObjects hq hr),
      toAbsorbedObjects_proj, Category.assoc, firstVertex_naturality, ← Category.assoc κ, hκ,
      ← Category.assoc, ← sq.w]
  let Θ : pullback (r ≫ associativeMonoidal q) (firstVertex (NDelta.{u} 1)) ⟶
      commutativeModuleRestriction (S ≫ pullback.snd q NMarked.collapse) :=
    pullback.lift _ _ hΘ₀
  obtain ⟨F, hF, hFc, hFΘ⟩ := exists_map_of_firstVertex hM hN' sq (Θ := Θ)
    (pullback.lift_snd _ _ _) (fun e he => by
      refine IsCoCartesianEdge.of_isPullback sqN ?_
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact hΦc _ (isCoCartesianEdge_toAbsorbedObjects hq hr (hκc e he)))
  refine ⟨N, S ≫ pullback.snd _ _, S ≫ pullback.fst _ _, h, F, by rwa [hlift], hN, fun e he => ?_,
    hF, ?_, ?_⟩
  · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.1 sqT _).2 (hNc e he)
  · refine isEquivalence_of_firstVertex hM hN' sq hF hFc fun c => ?_
    have hΘ : Θ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ firstVertex (NDelta.{u} 1) :=
      (pullback.lift_snd _ _ _).trans sq.w
    refine IsEquivalence.of_areNaturallyEquivalent ?_
      (AreNaturallyEquivalentOver.fibreMapOver (hF := hΘ)
        (CatTransfer.areNaturallyEquivalentOver_symm hN' hFΘ) c)
    have := hN.1
    have key : ∀ (Ξ : _ ⟶ N) (hΞ : Ξ = κ ≫ toAbsorbedObjects hq hr ≫ Φ)
        (h : Ξ ≫ S ≫ pullback.snd _ _ = pullback.snd _ _ ≫ firstVertex _ ≫ NMarked.cut),
        IsEquivalence (fibreMapOver (firstVertex (NDelta.{u} 1) ≫ NMarked.cut) Ξ h c) := by
      rintro _ rfl h
      exact AssociatedMap.isEquivalence_fibreMapOver_congr (firstVertex_naturality NMarked.cut)
        (h := by rw [h, firstVertex_naturality])
        ((hκe c).comp ((isEquivalence_toAbsorbedObjects hq hr c).comp (hΦe _)))
    exact (isEquivalence_fibreMapOver_fst sqN _).of_comp_right
      (key (Θ ≫ pullback.fst _ _) (pullback.lift_fst _ _ _)
        (by rw [Category.assoc, pullback.condition, reassoc_of% hΘ]))
  · have hA := hr.isDeltaMonoidal.isCoCartesianFibration
    have := hA.1
    have := quasicategory_of_innerFibration (associativeMonoidal q)
    have := hρ.1
    let τ := commutativeModuleRestrictionToMonoidal q (S ≫ pullback.snd _ _)
      (S ≫ pullback.fst _ _) h
    have hτ : τ ≫ associativeMonoidal q = pullback.snd _ _ := pullback.lift_snd _ _ _
    have hτS : τ ≫ restrictionBase q = pullback.fst _ _ ≫ S := by
      rw [← (isPullback_restriction q _ _ h).w, hlift]
    refine areNaturallyEquivalentOver_of_firstVertex_pullback sq (by rw [Category.assoc, hτ, hF])
      rfl (CatTransfer.areNaturallyEquivalentOver_trans hA
        (CatTransfer.areNaturallyEquivalentOver_comp_right τ hτ hFΘ)
        (.of_isPullback (isPullback_restrictionBase q) ?_ ?_))
    · rw [Category.assoc, hτ, pullback.lift_snd, Category.assoc]
    · have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
        (κ ≫ toAbsorbedObjects hq hr) hΦS
      refine (congrArg₂ (AreNaturallyEquivalentOver _) ?_ (pullback.hom_ext ?_ ?_)).mp h₁
      · rw [Category.assoc Θ, hτS, ← Category.assoc Θ, pullback.lift_fst]
        simp only [Category.assoc]
      · rw [Category.assoc, Category.assoc, familyOverMarked, pullback.lift_fst,
          toAbsorbedObjects_family, ← Category.assoc κ, hκa, Category.assoc, Category.assoc,
          pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, familyOverMarked, pullback.lift_snd, ← hΦ]
        refine Eq.trans ?_ (hΘ₀.trans ?_)
        · simp only [Category.assoc]
        · simp only [Category.assoc, associativeMonoidal, pullback.lift_snd]

end InfinityCat.ModuleExistence

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {r : M ⟶ associativeMonoidalTotal q}

/-- **Every left action comes from a module.**  An infinity-category left tensored over the monoidal
infinity-category underlying a symmetric monoidal one `q` is the restriction along the cut functor
of a module over `q`. -/
theorem exists_isCommutativeModule (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    ∃ (N : SSet.{u}) (s : N ⟶ NMarked.{u} Unit) (t : N ⟶ V) (h : IsCommutativeModule q s t)
      (φ : M ⟶ commutativeModuleRestriction s), IsEquivalence φ ∧
        φ ≫ commutativeModuleRestrictionToMonoidal q s t h.comp_eq = r := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨N, s, t, h, F, hi, hs, hc, hF, hFe, hFr⟩ := ModuleExistence.exists_restriction hq hr
  have hA := hr.isDeltaMonoidal.isCoCartesianFibration
  have := hA.1
  have := quasicategory_of_innerFibration (associativeMonoidal q)
  have hτ := hi.of_isPullback (isPullback_restriction q s t h)
  obtain ⟨v, hv₀, hv₁, hv, hvi⟩ := hFr.exists_invertibleTransformation
  obtain ⟨H, hH₀, hH, hHi⟩ := hτ.exists_lift_transformation F v hv₀.symm hvi
  have hφ : IsEquivalence (ι₁ ≫ H) := hFe.of_areNaturallyEquivalent ⟨H, hH₀, rfl, hHi⟩
  have hφr : (ι₁ ≫ H) ≫ commutativeModuleRestrictionToMonoidal q s t h = r := by
    rw [Category.assoc, hH, hv₁]
  have hL : IsLeftTensored (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s t h) := by
    refine Supplements.LeftActions.isLeftTensored_of_isEquivalenceOver hr
      (CatTransfer.isEquivalenceOver_refl _) (hφ.isEquivalenceOver hr.isCoCartesianFibration ?_
        (by rw [← Category.assoc, hφr])) ?_ hτ
    · rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
      exact hs.of_isPullback (IsPullback.of_hasPullback s NMarked.cut)
    · rw [hφr, Category.comp_id]
      exact .refl _ _
  exact ⟨N, s, t, isCommutativeModule_of_isLeftTensored hq h hi hs hc hL, ι₁ ≫ H, hφ, hφr⟩

end InfinityCat
