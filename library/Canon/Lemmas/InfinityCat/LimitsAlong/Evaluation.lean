import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.LimitsAlong.Segal

/-!
# Evaluation of limits along a Cartesian fibration

Let `P` be a coCartesian fibration over `K`, let `t : T ⟶ S` be a Cartesian fibration with a map
`e : T ⟶ K`, and let `j` be a section of `e`.  The limits of `P` over the fibres of `t`, pulled back
to `K` along `j ≫ t`, have values at the points given by `j`.  This evaluation is an equivalence
with `P` if it is one at each vertex of `K`.

## Main definitions and results

* `InfinityCat.limitsAlong.evaluation`
* `InfinityCat.limitsAlong.isEquivalenceOver_evaluation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.limitsAlong

open SatakeTheory

variable {S T K X E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {P : X ⟶ K} {e : T ⟶ K} {j : K ⟶ T}

/-- Limits and points over the same vertices of the base. -/
theorem pullback_comp_eq : (pullback.fst (proj t p) (j ≫ t) ≫ (limitsAlong t p).ι) ≫
    SectionFamily.proj t p = (pullback.snd _ _ ≫ j) ≫ t := by
  rw [Category.assoc, pullback.condition, Category.assoc]

variable (t P e j) in
/-- The values of the limits at the points given by a section. -/
def evaluation : pullback (proj t (pullback.snd P e)) (j ≫ t) ⟶ X :=
  SectionFamily.valueMap _ _ pullback_comp_eq ≫ pullback.fst P e

/-- The values lie over `K`. -/
theorem evaluation_comp (hj : j ≫ e = 𝟙 K) : evaluation t P e j ≫ P = pullback.snd _ _ := by
  rw [evaluation, Category.assoc, pullback.condition, ← Category.assoc, SectionFamily.valueMap_comp,
    Category.assoc, hj, Category.comp_id]

variable [Quasicategory S] [Quasicategory T] (ht : IsCartesianFibration t)
  (hP : IsCoCartesianFibration P)

include ht hP

/-- Evaluation keeps coCartesian edges. -/
theorem isCoCartesianEdge_evaluation {c : (pullback (proj t (pullback.snd P e)) (j ≫ t)) _⦋1⦌}
    (hc : IsCoCartesianEdge (pullback.snd _ _) c) :
    IsCoCartesianEdge P ((evaluation t P e j).app _ c) := by
  have hp := hP.of_isPullback (IsPullback.of_hasPullback P e)
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hP
    (IsPullback.of_hasPullback P e) _).2 (isCoCartesianEdge_eval ht hp
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback (isCoCartesianFibration_proj ht hp)
        (IsPullback.of_hasPullback _ _) c).2 hc) _
      (SectionFamily.app_eq_of_comp_eq pullback_comp_eq c))

/-- **Evaluation is an equivalence** over `K` if it is one at each vertex. -/
theorem isEquivalenceOver_evaluation [Quasicategory K] (hj : j ≫ e = 𝟙 K)
    (h : ∀ k : K _⦋0⦌, IsEquivalence (valueAt (t := t) (s := (j ≫ t).app _ k) (pullback.snd P e)
      ⟨j.app _ k, (vertex_mem_fibre_iff _ _ _).2 rfl⟩)) :
    IsEquivalenceOver (pullback.snd _ _) P (evaluation t P e j) := by
  have hp := hP.of_isPullback (IsPullback.of_hasPullback P e)
  refine isEquivalenceOver_of_fibreMap hP ((isCoCartesianFibration_proj ht hp).of_isPullback
    (IsPullback.of_hasPullback _ _)) (evaluation_comp hj)
    (fun c hc => isCoCartesianEdge_evaluation ht hP hc) fun k => ?_
  let a : (fibre t ((j ≫ t).app _ k) : SSet.{u}) _⦋0⦌ :=
    ⟨j.app _ k, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain ⟨φ, hφ⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (proj t (pullback.snd P e)) (j ≫ t)) (s := k) rfl
  obtain ⟨ψ, hψ⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback P e)
    (s := (fibre t _).ι.app _ a) (v := k) (ConcreteCategory.congr_hom (NatTrans.congr_app hj _) k)
  have hfib : fibreMap (evaluation t P e j) (evaluation_comp hj) k =
      φ.hom ≫ valueAt (pullback.snd P e) a ≫ ψ.hom := by
    refine (cancel_mono (fibre P k).ι).1 ((Subcomplex.lift_ι _ _).trans ?_)
    rw [Category.assoc, Category.assoc, hψ, evaluation, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, Category.assoc φ.hom, valueAt_ι]
    have hy : (fibre (pullback.snd (proj t (pullback.snd P e)) (j ≫ t)) k).ι ≫
        pullback.snd _ _ ≫ j = SSet.const ((fibre t _).ι.app _ a) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ j) (fibre_ι_comp _ k)).trans (const_comp _ _))
    refine congrArg (· ≫ pullback.fst P e) ((comp_valueMap _ _ rfl hy ?_).trans
      (comp_valueMap φ.hom _ (by rw [reassoc_of% hφ]) (comp_const _ _) _).symm)
    rw [← hy, Category.assoc, pullback_comp_eq]
    simp only [Category.assoc]
  have := hP.1
  have := hp.1
  have := (isCoCartesianFibration_proj ht hp).1
  have := quasicategory_fibre P k
  have := quasicategory_fibre (pullback.snd P e) ((fibre t _).ι.app _ a)
  have := quasicategory_fibre (proj t (pullback.snd P e)) ((j ≫ t).app _ k)
  have := quasicategory_of_iso φ.symm
  rw [hfib]
  exact (isEquivalence_of_isIso φ.hom).comp ((h k).comp (isEquivalence_of_isIso ψ.hom))

end InfinityCat.limitsAlong
