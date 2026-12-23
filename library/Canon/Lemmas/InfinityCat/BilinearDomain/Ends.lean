import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction

/-!
# The objects of the bilinear domain over the empty set

Over the empty set the bilinear domain of two modules over a symmetric monoidal infinity-category
`q` is the fibre product of their underlying infinity-categories over the fibre of `q` over the
base point alone.  This is contractible and the modules lie over it by isofibrations, so the two
variables exhibit it as equivalent to the product.

See more: Lurie, *Higher algebra*, Section 4.4.1.

## Main results

* `InfinityCat.bilinearDomain.isEquivalence_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}}

variable {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}

namespace bilinearDomain

/-- Over the empty set the bilinear domain is the fibre product of the two underlying
infinity-categories over the fibre of `q` over the base point. -/
theorem isPullback_ends (hN : rN ≫ q = sN ≫ NMarked.collapse)
    (hM : rM ≫ q = sM ≫ NMarked.collapse) :
    IsPullback (ends sN rN sM rM ≫ fst _ _) (ends sN rN sM rM ≫ snd _ _)
      (fibreMapOver NMarked.collapse rN hN (NMarked.pt 0))
      (fibreMapOver NMarked.collapse rM hM (NMarked.pt 0)) := by
  let P := fibre (toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) 0)
  have e₁ : (ends sN rN sM rM ≫ fst _ _) ≫ (fibre sN (NMarked.pt 0)).ι =
      P.ι ≫ fstVar sN rN sM rM :=
    (congrArg (· ≫ (fibre sN (NMarked.pt 0)).ι) (lift_fst _ _)).trans (Subcomplex.lift_ι _ _)
  have e₂ : (ends sN rN sM rM ≫ snd _ _) ≫ (fibre sM (NMarked.pt 0)).ι =
      P.ι ≫ sndVar sN rN sM rM :=
    (congrArg (· ≫ (fibre sM (NMarked.pt 0)).ι) (lift_snd _ _)).trans (Subcomplex.lift_ι _ _)
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
  · refine (cancel_mono (fibre q _).ι).1 ?_
    simp only [fibreMapOver, Category.assoc, Subcomplex.lift_ι]
    have h₁ := congrArg (· ≫ rN) e₁
    have h₂ := congrArg (· ≫ rM) e₂
    simp only [Category.assoc] at h₁ h₂
    exact h₁.trans ((congrArg (P.ι ≫ ·) (sndVar_comp_algebra sN rN sM rM)).symm.trans h₂.symm)
  · refine (cancel_mono P.ι).1 ?_
    have h₁' : (a ≫ P.ι) ≫ fstVar sN rN sM rM = (b ≫ P.ι) ≫ fstVar sN rN sM rM := by
      simp only [Category.assoc, ← e₁]
      simpa only [Category.assoc] using congrArg (· ≫ (fibre sN (NMarked.pt 0)).ι) h₁
    have h₂' : (a ≫ P.ι) ≫ sndVar sN rN sM rM = (b ≫ P.ι) ≫ sndVar sN rN sM rM := by
      simp only [Category.assoc, ← e₂]
      simpa only [Category.assoc] using congrArg (· ≫ (fibre sM (NMarked.pt 0)).ι) h₂
    have hs : (a ≫ P.ι) ≫ toBase sN rN sM rM = (b ≫ P.ι) ≫ toBase sN rN sM rM := by
      simp only [Category.assoc, P, fibre_ι_comp, comp_const]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
    · simpa only [fstVar, Category.assoc] using h₁'
    · exact (Category.assoc _ _ _).trans (hs.trans (Category.assoc _ _ _).symm)
    · simpa only [sndVar, Category.assoc] using h₂'
    · simpa only [toBase_eq, Category.assoc] using hs
  · let pt := NMarked.pt.{u} (ι := Fin 2) 0
    let a' : Z ⟶ pullback sN (NMarked.relabel NMarked.keepFst) :=
      pullback.lift (a ≫ (fibre sN (NMarked.pt 0)).ι) (SSet.const pt) (by
        rw [Category.assoc, fibre_ι_comp, comp_const, const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
    let b' : Z ⟶ pullback sM (NMarked.relabel NMarked.keepSnd) :=
      pullback.lift (b ≫ (fibre sM (NMarked.pt 0)).ι) (SSet.const pt) (by
        rw [Category.assoc, fibre_ι_comp, comp_const, const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
    have hab : a' ≫ overIndex sN rN (NMarked.relabel NMarked.keepFst) =
        b' ≫ overIndex sM rM (NMarked.relabel NMarked.keepSnd) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, overIndex_fst, a', b', pullback.lift_fst_assoc]
        have := congrArg (· ≫ (fibre q _).ι) h
        simpa only [fibreMapOver, Category.assoc, Subcomplex.lift_ι] using this
      · simp only [Category.assoc, overIndex_snd, a', b', pullback.lift_snd]
    let c : Z ⟶ modulePairs sN rN sM rM := pullback.lift a' b' hab
    have hc : c ≫ toBase sN rN sM rM = SSet.const pt := by
      simp only [toBase, c, pullback.lift_fst_assoc, a', pullback.lift_snd]
    refine ⟨Subcomplex.lift c (range_le_fibre _ _ _ hc), ?_, ?_⟩
    · refine (cancel_mono (fibre sN (NMarked.pt 0)).ι).1 ?_
      rw [Category.assoc, e₁, Subcomplex.lift_ι_assoc]
      simp only [fstVar, c, pullback.lift_fst_assoc, a', pullback.lift_fst]
    · refine (cancel_mono (fibre sM (NMarked.pt 0)).ι).1 ?_
      rw [Category.assoc, e₂, Subcomplex.lift_ι_assoc]
      simp only [sndVar, c, pullback.lift_snd_assoc, b', pullback.lift_fst]

/-- A module lies over the fibre of `q` over the base point by an isofibration. -/
theorem isIsofibration_fibreMapOver_collapse (hM : IsCommutativeModule q sM rM) :
    IsIsofibration (fibreMapOver NMarked.collapse rM hM.comp_eq (NMarked.pt 0)) := by
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  let v := NMarked.collapse.{u}.app _ (NMarked.pt (ι := Unit) 0)
  have : Quasicategory (fibre q v : SSet.{u}) := quasicategory_fibre _ _
  let j : (fibre q v : SSet.{u}) ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) :=
    pullback.lift (fibre q v).ι (SSet.const (NMarked.pt 0)) (by rw [fibre_ι_comp, const_comp])
  refine hM.isIsofibration.of_isPullback (t := (fibre sM (NMarked.pt 0)).ι) (g := j) ?_
  refine IsPullback.mk' ?_ (fun Z a b h₁ _ => (cancel_mono _).1 h₁) fun Z a b h => ?_
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, fibreMapOver,
        Subcomplex.lift_ι]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, fibre_ι_comp,
        comp_const]
  · have h₁ := congrArg (· ≫ pullback.fst _ _) h
    have h₂ := congrArg (· ≫ pullback.snd _ _) h
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, j, comp_const] at h₁ h₂
    refine ⟨Subcomplex.lift a (range_le_fibre _ _ _ h₂), Subcomplex.lift_ι _ _,
      (cancel_mono (fibre q v).ι).1 ?_⟩
    rw [fibreMapOver, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, h₁]

/-- The fibre of a symmetric monoidal infinity-category over the base point alone is contractible:
by the Segal condition it is a product of no factors. -/
theorem isEquivalence_fibre_zero (hq : IsSymmetricMonoidal q) :
    IsEquivalence (toUnit (fibre q (NFin.pt 0) : SSet.{u})) := by
  obtain ⟨F, -, hF⟩ := hq.segal 0
  have := hF.2.1
  have : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => (fibre q (NFin.pt 1) : SSet.{u}))) :=
    ⟨Pi.lift fun i => i.elim0, Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
  exact (congrArg IsEquivalence (toUnit_unique _ _)).mp (hF.comp (isEquivalence_of_isIso (toUnit _)))

/-- **The two variables over the empty set form an equivalence with the product.** -/
theorem isEquivalence_ends (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) : IsEquivalence (ends sN rN sM rM) := by
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sN (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre sM (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have h₀ : IsEquivalence (toUnit (fibre q (NMarked.collapse.app _
      (NMarked.pt.{u} (ι := Unit) 0)) : SSet.{u})) :=
    isEquivalence_fibre_zero hN.isSymmetricMonoidal
  have := h₀.2.1
  have := quasicategory_tensorObj (𝟙_ SSet.{u}) (fibre sM (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
  have hsnd := (h₀.whiskerRight (fibre sM (NMarked.pt 0) : SSet.{u})).comp
    (isEquivalence_of_isIso (λ_ _).hom)
  have h := (IsEquivalence.of_comp_right (F := lift (fibreMapOver NMarked.collapse rM hM.comp_eq
    (NMarked.pt 0)) (𝟙 _)) hsnd (by simpa using isEquivalence_of_isIso (𝟙 _))).of_isPullback_lift
      (isIsofibration_fibreMapOver_collapse hM)
      (isPullback_ends (sN := sN) (rN := rN) hN.comp_eq hM.comp_eq).flip
  rw [Category.comp_id] at h
  exact lift_comp_fst_snd (ends sN rN sM rM) ▸ h

end bilinearDomain

end InfinityCat
