import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Parts of base changes

Over a map `j : D ⟶ C` a simplicial set over `C` has a part, and the inclusion of the part may be a
weak equivalence.  For a simplicial set that is itself a base change along `C ⟶ B` this does not
depend on the pullback that is used for it, nor on `C` up to isomorphism.

## Main results

* `FurtherNotions.isWeakEquivalence_fst_iff_of_isPullback`
* `FurtherNotions.isWeakEquivalence_fst_of_iso`
-/

universe u

open CategoryTheory Limits

namespace FurtherNotions

/-- The part of a base change over a further base change may be computed in any pullback. -/
theorem isWeakEquivalence_fst_iff_of_isPullback {A B C D X Y : SSet.{u}} {p : X ⟶ B} {f : C ⟶ B}
    {j : D ⟶ C} {g : Y ⟶ X} {q : Y ⟶ C} (sq : IsPullback g q p f) {k : A ⟶ Y} {z : A ⟶ D}
    (sq' : IsPullback k z q j) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p f) j) ↔
      HigherCat.IsWeakEquivalence k := by
  have h : IsPullback (k ≫ sq.isoPullback.hom) z (pullback.snd p f) j :=
    sq'.of_iso (Iso.refl _) sq.isoPullback (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)
  have hk : h.isoPullback.hom ≫ pullback.fst (pullback.snd p f) j = k ≫ sq.isoPullback.hom :=
    h.isoPullback_hom_fst
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.hom) ?_
    rw [← hk]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp hw
  · refine HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso h.isoPullback.hom) ?_
    rw [hk]
    exact hw.comp (HigherCat.isWeakEquivalence_of_isIso _)

/-- The part of a base change over a further base change may be computed on isomorphic bases. -/
theorem isWeakEquivalence_fst_of_iso {B C C' D D' X : SSet.{u}} {p : X ⟶ B} {f : C ⟶ B}
    {f' : C' ⟶ B} {j : D ⟶ C} {j' : D' ⟶ C'} (e : C' ≅ C) (d : D' ≅ D) (hf : e.hom ≫ f = f')
    (hj : j' ≫ e.hom = d.hom ≫ j)
    (h : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p f') j')) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p f) j) := by
  subst hf
  have sq : IsPullback (pullback.fst p f) (pullback.snd p f ≫ e.inv) p (e.hom ≫ f) :=
    (IsPullback.of_hasPullback p f).of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have hj' : j ≫ e.inv = d.inv ≫ j' := by
    rw [Iso.comp_inv_eq, Category.assoc, hj, d.inv_hom_id_assoc]
  exact (isWeakEquivalence_fst_iff_of_isPullback sq (z := pullback.snd _ j ≫ d.inv)
    ((IsPullback.of_hasPullback (pullback.snd p f) j).of_iso (Iso.refl _) (Iso.refl _)
      d.symm e.symm (by simp) (by simp) (by simp) hj')).1 h

end FurtherNotions
