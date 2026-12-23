import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.BilinearDomain.Ends
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds

/-!
# The Segal condition for the bilinear domain

Over `{1, …, n}` the bilinear domain of two modules over a symmetric monoidal infinity-category `q`
is the fibre product of the modules over the fibre of `q`.  So it is equivalent to the product of
the families of `n` objects of the algebra with the two underlying infinity-categories.

See more: Lurie, *Higher algebra*, Section 4.4.1.

## Main results

* `InfinityCat.bilinearDomain.isPullback_fibre`
* `InfinityCat.bilinearDomain.isEquivalence_fibre`
* `InfinityCat.bilinearDomain.isIsofibration_toAlgebra`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.bilinearDomain

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}}
  (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V) (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V) (n : ℕ)

/-- The first variable over `{1, …, n}`. -/
noncomputable def fstFibre :
    (fibre (toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u}) ⟶
      fibre sN (NMarked.pt n) :=
  fibreMapOver (NMarked.relabel NMarked.keepFst) _ (fstVar_comp sN rN sM rM) (NMarked.pt n)

/-- The second variable over `{1, …, n}`. -/
noncomputable def sndFibre :
    (fibre (toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u}) ⟶
      fibre sM (NMarked.pt n) :=
  fibreMapOver (NMarked.relabel NMarked.keepSnd) _ (sndVar_comp sN rN sM rM) (NMarked.pt n)

/-- The first variable over `{1, …, n}` is a restriction of the first variable. -/
@[reassoc]
theorem fstFibre_ι : fstFibre sN rN sM rM n ≫ (fibre sN (NMarked.pt n)).ι =
    (fibre (toBase sN rN sM rM) (NMarked.pt n)).ι ≫ fstVar sN rN sM rM :=
  fibreMapOver_ι _ _ _ _

/-- The second variable over `{1, …, n}` is a restriction of the second variable. -/
@[reassoc]
theorem sndFibre_ι : sndFibre sN rN sM rM n ≫ (fibre sM (NMarked.pt n)).ι =
    (fibre (toBase sN rN sM rM) (NMarked.pt n)).ι ≫ sndVar sN rN sM rM :=
  fibreMapOver_ι _ _ _ _

variable {sN rN sM rM}

/-- Over every set the bilinear domain is the fibre product of the two modules over the fibre
of `q`. -/
theorem isPullback_fibre (hN : rN ≫ q = sN ≫ NMarked.collapse)
    (hM : rM ≫ q = sM ≫ NMarked.collapse) :
    IsPullback (fstFibre sN rN sM rM n) (sndFibre sN rN sM rM n)
      (fibreMapOver NMarked.collapse rN hN (NMarked.pt n))
      (fibreMapOver NMarked.collapse rM hM (NMarked.pt n)) := by
  let P := fibre (toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) n)
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
  · refine (cancel_mono (fibre q _).ι).1 ?_
    rw [Category.assoc, fibreMapOver_ι, Category.assoc, fibreMapOver_ι, fstFibre_ι_assoc,
      sndFibre_ι_assoc, sndVar_comp_algebra]
    rfl
  · refine (cancel_mono P.ι).1 (hom_ext ?_ ?_ ?_)
    · rw [Category.assoc, ← fstFibre_ι, reassoc_of% h₁, fstFibre_ι, Category.assoc]
    · rw [Category.assoc, ← sndFibre_ι, reassoc_of% h₂, sndFibre_ι, Category.assoc]
    · rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  · let pt := NMarked.pt.{u} (ι := Fin 2) n
    have hs : (a ≫ (fibre sN (NMarked.pt n)).ι) ≫ sN =
        SSet.const pt ≫ NMarked.relabel NMarked.keepFst := by
      rw [Category.assoc, fibre_ι_comp, comp_const, const_comp]
      rfl
    have hs' : (b ≫ (fibre sM (NMarked.pt n)).ι) ≫ sM =
        SSet.const pt ≫ NMarked.relabel NMarked.keepSnd := by
      rw [Category.assoc, fibre_ι_comp, comp_const, const_comp]
      rfl
    have hr : (a ≫ (fibre sN (NMarked.pt n)).ι) ≫ rN = (b ≫ (fibre sM (NMarked.pt n)).ι) ≫ rM := by
      have := h =≫ (fibre q _).ι
      rw [Category.assoc, fibreMapOver_ι, Category.assoc, fibreMapOver_ι] at this
      rw [Category.assoc, this, Category.assoc]
    refine ⟨Subcomplex.lift (pair _ _ (SSet.const pt) hs hs' hr)
      (range_le_fibre _ _ _ pair_toBase), ?_, ?_⟩
    · refine (cancel_mono (fibre sN (NMarked.pt n)).ι).1 ?_
      rw [Category.assoc, fstFibre_ι, Subcomplex.lift_ι_assoc, pair_fstVar]
    · refine (cancel_mono (fibre sM (NMarked.pt n)).ι).1 ?_
      rw [Category.assoc, sndFibre_ι, Subcomplex.lift_ι_assoc, pair_sndVar]

/-- A module lies over the families of its algebra by an isofibration. -/
theorem isIsofibration_fibre (hM : IsCommutativeModule q sM rM) :
    IsIsofibration (fibreMapOver NMarked.collapse rM hM.comp_eq (NMarked.pt n)) := by
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  let v := NMarked.collapse.{u}.app _ (NMarked.pt (ι := Unit) n)
  have : Quasicategory (fibre q v : SSet.{u}) := quasicategory_fibre _ _
  let j : (fibre q v : SSet.{u}) ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) :=
    pullback.lift (fibre q v).ι (SSet.const (NMarked.pt n)) (by rw [fibre_ι_comp, const_comp])
  refine hM.isIsofibration.of_isPullback (t := (fibre sM (NMarked.pt n)).ι) (g := j) ?_
  refine IsPullback.mk' ?_ (fun Z a b h₁ _ => (cancel_mono _).1 h₁) fun Z a b h => ?_
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, fibreMapOver_ι]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, fibre_ι_comp,
        comp_const]
  · have h₁ := h =≫ pullback.fst _ _
    have h₂ := h =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, j, comp_const] at h₁ h₂
    refine ⟨Subcomplex.lift a (range_le_fibre _ _ _ h₂), Subcomplex.lift_ι _ _,
      (cancel_mono (fibre q v).ι).1 ?_⟩
    rw [Category.assoc, fibreMapOver_ι, Subcomplex.lift_ι_assoc, h₁]

/-- The algebra of a pair lies over its set. -/
theorem toAlgebra_comp (hN : rN ≫ q = sN ≫ NMarked.collapse) :
    toAlgebra sN rN sM rM ≫ q = toBase sN rN sM rM ≫ NMarked.collapse := by
  have h : NMarked.relabel NMarked.keepFst ≫ NMarked.collapse = NMarked.collapse.{u} :=
    congrArg nerveMap (MarkedFin.relabel_collapse NMarked.keepFst)
  rw [toAlgebra, Category.assoc, hN, ← Category.assoc, fstVar_comp, Category.assoc, h]

/-- **The Segal condition.**  Over `{1, …, n}` the domain is the product of the families of `n`
objects of the algebra with the two underlying infinity-categories. -/
theorem isEquivalence_fibre {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    (hN : rN ≫ q = sN ≫ NMarked.collapse) (hM : IsCommutativeModule q sM rM)
    {F : (fibre sN (NMarked.pt n) : SSet.{u}) ⟶ A} {G : (fibre sM (NMarked.pt n) : SSet.{u}) ⟶ B}
    (hF : IsEquivalence (lift (fibreMapOver NMarked.collapse rN hN (NMarked.pt n)) F))
    (hG : IsEquivalence (lift (fibreMapOver NMarked.collapse rM hM.comp_eq (NMarked.pt n)) G)) :
    IsEquivalence (lift
      (fibreMapOver NMarked.collapse (toAlgebra sN rN sM rM) (toAlgebra_comp hN) (NMarked.pt n))
      (lift (fstFibre sN rN sM rM n ≫ F) (sndFibre sN rN sM rM n ≫ G))) := by
  have := hF.1
  have := hF.2.1
  have h := (hG.of_isPullback_lift (isIsofibration_fibre n hM)
    (isPullback_fibre n hN hM.comp_eq).flip).comp (hF.whiskerRight B)
  have := h.2.1
  have e : lift (fibreMapOver NMarked.collapse (toAlgebra sN rN sM rM) (toAlgebra_comp hN)
      (NMarked.pt n)) (lift (fstFibre sN rN sM rM n ≫ F) (sndFibre sN rN sM rM n ≫ G)) =
      (lift (fstFibre sN rN sM rM n) (sndFibre sN rN sM rM n ≫ G) ≫
        lift (fibreMapOver NMarked.collapse rN hN (NMarked.pt n)) F ▷ B) ≫ (α_ _ _ _).hom := by
    rw [lift_whiskerRight, comp_lift, lift_lift_associator_hom]
    refine congrArg (lift · _) ((cancel_mono (fibre q (NFin.pt n)).ι).1 ?_)
    refine (fibreMapOver_ι _ _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (fstFibre sN rN sM rM n ≫ ·) (fibreMapOver_ι _ _ hN _))).symm)
    exact (fstFibre_ι_assoc sN rN sM rM n rN).symm
  exact e ▸ h.comp (isEquivalence_of_isIso (α_ _ _ _).hom)

/-- The domain lies over the families of the algebra, over sets with two marked points, by an
isofibration. -/
theorem isIsofibration_toAlgebra (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) :
    IsIsofibration (pullback.lift (toAlgebra sN rN sM rM) (toBase sN rN sM rM)
      (toAlgebra_comp hN.comp_eq) : _ ⟶ pullback q (NMarked.collapse (ι := Fin 2))) := by
  have := hN.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have hc : NMarked.relabel NMarked.keepFst ≫ NMarked.collapse = NMarked.collapse.{u} :=
    congrArg nerveMap (MarkedFin.relabel_collapse NMarked.keepFst)
  have hi := Straightening.innerFibration_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse.{u} (ι := Fin 2)))
    hN.isSymmetricMonoidal.isCoCartesianFibration.1
  have := SSet.quasicategory_of_innerFibration (pullback.snd q (NMarked.collapse.{u} (ι := Fin 2)))
  let g : pullback q (NMarked.collapse.{u} (ι := Fin 2)) ⟶
      pullback q (NMarked.collapse (ι := Unit)) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ NMarked.relabel NMarked.keepFst) (by
      rw [Category.assoc, hc, pullback.condition])
  let j : pullback sN (NMarked.relabel NMarked.keepFst) ⟶
      pullback q (NMarked.collapse.{u} (ι := Fin 2)) :=
    pullback.lift (pullback.fst _ _ ≫ rN) (pullback.snd _ _) (by
      rw [Category.assoc, hN.comp_eq, pullback.condition_assoc, hc])
  have hj : IsIsofibration j := by
    refine hN.isIsofibration.of_isPullback (t := pullback.fst _ _) (g := g) ?_
    refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => ?_) fun Z a b h => ?_
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, g, j]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, g, j,
          pullback.condition]
    · refine pullback.hom_ext h₁ ?_
      have := h₂ =≫ pullback.snd _ _
      simpa only [Category.assoc, pullback.lift_snd, j] using this
    · have h₁ := h =≫ pullback.fst _ _
      have h₂ := h =≫ pullback.snd _ _
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, g] at h₁ h₂
      refine ⟨pullback.lift a (b ≫ pullback.snd _ _) (by rw [h₂, Category.assoc]),
        pullback.lift_fst _ _ _, pullback.hom_ext ?_ ?_⟩
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, j, h₁]
      · simp only [Category.assoc, pullback.lift_snd, j]
  have := hj.1
  have h := (hM.isIsofibration.of_isPullback (isPullback_variables hN.comp_eq hM)).trans hj
  refine (congrArg IsIsofibration (pullback.hom_ext ?_ ?_)).mp h
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, j, toAlgebra]
    exact (Category.assoc _ _ _).symm
  · simp only [Category.assoc, pullback.lift_snd, j]
    rfl

end InfinityCat.bilinearDomain
