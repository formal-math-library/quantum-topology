import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationHom

/-!
# Maps into a left fibration out of equivalent simplicial sets

The maps over `K` from `v : C ⟶ K` into a left fibration `p : X ⟶ K` are the fibre over `v` of the
left fibration of maps from `C` to `X` over those from `C` to `K`.  Restriction along an
equivalence of infinity-categories is an equivalence on both, so it is one on the fibres.

## Main results

* `InfinityCat.mapOver.isPullback_ihom`
* `InfinityCat.mapOver.isWeakEquivalence_precomp_of_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Limits
open CartesianMonoidalCategory (fst snd lift whiskerLeft_fst_assoc whiskerRight_fst_assoc)

noncomputable section

namespace InfinityCat.mapOver

variable {X K C : SSet.{u}}

/-- A map over the base, as a map of the total spaces. -/
def toIhom (v : C ⟶ K) (p : X ⟶ K) : mapOver v p ⟶ (ihom C).obj X :=
  MonoidalClosed.curry (ev v p)

/-- A map of total spaces over the base, and the maps over it, form a pullback square. -/
theorem isPullback_ihom (v : C ⟶ K) (p : X ⟶ K) :
    IsPullback (toIhom v p) (SSet.stdSimplex.isTerminalObj₀.from _) ((ihom C).map p)
      (MonoidalClosed.curry (fst C Δ[0] ≫ v)) := by
  have w : toIhom v p ≫ (ihom C).map p = SSet.stdSimplex.isTerminalObj₀.from _ ≫
      MonoidalClosed.curry (fst C Δ[0] ≫ v) := by
    rw [toIhom, ← curry_natural_right, ← curry_natural_left, ev_comp, whiskerLeft_fst_assoc]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ mapOver.curry v p (MonoidalClosed.uncurry s.fst) ?_) (fun s ↦ ?_)
    (fun s ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h₁ _ ↦ hom_ext _ _ ?_⟩⟩
  · rw [← uncurry_natural_right, s.condition, uncurry_natural_left, uncurry_curry,
      whiskerLeft_fst_assoc]
  · rw [toIhom, ← curry_natural_left, whiskerLeft_curry_ev, curry_uncurry]
  · rw [whiskerLeft_curry_ev, ← h₁, toIhom, uncurry_natural_left, uncurry_curry]

/-- **Restriction along an equivalence.** Maps over a quasicategory into a left fibration restrict
along an equivalence of infinity-categories by a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_isEquivalence {C' : SSet.{u}} [Quasicategory K]
    {p : X ⟶ K} (hp : SSet.leftFibrations p) {r : C' ⟶ C} (hr : IsEquivalence r) {v : C ⟶ K}
    {v' : C' ⟶ K} (hv : r ≫ v = v') : HigherCat.IsWeakEquivalence (precomp r hv p) := by
  subst hv
  have : InnerFibration p := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hl (D : SSet.{u}) := SSet.leftFibrations_ihom_map hp D
  let F := (pre r).app K
  let P := (ihom C').map p
  have hF : IsEquivalence F := CatTransfer.isEquivalence_pre hr K
  obtain ⟨-, -, G, -, hG⟩ := id hF
  have sq := IsPullback.of_hasPullback P F
  have ht := ((isCoCartesianFibration_of_leftFibrations (hl C'))
    |>.exists_isEquivalence_lift_of_isPullback sq hF hG.symm).1
  let h : (ihom C).obj X ⟶ pullback P F :=
    pullback.lift ((pre r).app X) ((ihom C).map p) ((pre r).naturality p).symm
  have hh : IsEquivalence h := IsEquivalence.of_comp_right ht
    (by rw [pullback.lift_fst]; exact CatTransfer.isEquivalence_pre hr X)
  have hpl : SSet.leftFibrations (pullback.snd P F) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq (hl C')
  have hO : IsEquivalenceOver ((ihom C).map p) (pullback.snd P F) h :=
    hh.isEquivalenceOver (isCoCartesianFibration_of_leftFibrations (hl C))
      (isCoCartesianFibration_of_leftFibrations hpl) (pullback.lift_snd _ _ _)
  let d : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj K := MonoidalClosed.curry (fst C Δ[0] ≫ v)
  have hd : d ≫ F = MonoidalClosed.curry (fst C' Δ[0] ≫ r ≫ v) := by
    refine uncurry_injective ?_
    rw [uncurry_pre_app, uncurry_curry, uncurry_curry, whiskerRight_fst_assoc]
  have sq' : IsPullback (pullback.fst (pullback.snd P F) d ≫ pullback.fst P F)
      (pullback.snd (pullback.snd P F) d) P (MonoidalClosed.curry (fst C' Δ[0] ≫ r ≫ v)) := by
    rw [← hd]
    exact (IsPullback.of_hasPullback _ d).paste_horiz sq
  let i := (isPullback_ihom v p).isoPullback
  let i' := sq'.isoIsPullback _ _ (isPullback_ihom (r ≫ v) p)
  have key : precomp r (rfl : r ≫ v = r ≫ v) p =
      i.hom ≫ SSet.leftFibrations.onFibre h hO.1 d ≫ i'.hom := by
    refine (isPullback_ihom (r ≫ v) p).hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [i, i', d, Category.assoc, IsPullback.isoIsPullback_hom_fst,
      SSet.leftFibrations.onFibre_fst_assoc, IsPullback.isoPullback_hom_fst_assoc, h,
      pullback.lift_fst]
    refine uncurry_injective ?_
    rw [toIhom, toIhom, uncurry_natural_left, uncurry_curry, whiskerLeft_precomp_ev,
      uncurry_pre_app, uncurry_curry]
  rw [key]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((hO.isWeakEquivalence_onFibre d).comp (HigherCat.isWeakEquivalence_of_isIso _))

end InfinityCat.mapOver

end
