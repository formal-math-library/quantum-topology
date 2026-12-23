import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# Equivalences over a base and locally coCartesian edges

An equivalence over the base of inner fibrations becomes, over each edge of the base, an
equivalence over the nerve of `{0 < 1}`, so it carries locally coCartesian edges to locally
coCartesian edges.

## Main results

* `LanglandsSpectral.preservesLocallyCoCartesianEdges_of_isEquivalenceOver`.
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat LanglandsStatement

namespace LanglandsSpectral

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {F : X ⟶ Y}

/-- **An equivalence over the base of inner fibrations preserves locally coCartesian edges.** -/
theorem preservesLocallyCoCartesianEdges_of_isEquivalenceOver [InnerFibration p]
    [InnerFibration q] (h : IsEquivalenceOver p q F) :
    PreservesLocallyCoCartesianEdges p q F := by
  obtain ⟨rfl, -⟩ := id h
  intro e he
  let f : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (q.app _ (F.app _ e))
  let e' : pullback (F ≫ q) f ⟶ pullback q f :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  let N := stdSimplex.isoNerve.{u} 1
  have : Quasicategory (Δ[1] : SSet.{u}) := quasicategory_of_iso N.symm
  have he' : IsEquivalence e' :=
    h.isEquivalence_baseChange (IsPullback.of_hasPullback (F ≫ q) f)
      (IsPullback.of_hasPullback q f) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hN : e' ≫ pullback.snd q f ≫ N.hom = pullback.snd (F ≫ q) f ≫ N.hom := by
    rw [pullback.lift_snd_assoc]
  have he₁ : IsCoCartesianEdge (pullback.snd q f ≫ N.hom)
      (e'.app _ (edgeOverImage (F ≫ q) e)) := by
    refine he'.isCoCartesianEdge_app (p' := pullback.snd (F ≫ q) f ≫ N.hom)
      (fun x => eqToIso (congrArg nerveEquiv
        (ConcreteCategory.congr_hom (NatTrans.congr_app hN.symm _) x)))
      (fun {x y} d => ?_) (Monadicity.isCoCartesianEdge_comp_iso N.hom he)
    simp only [eqToIso.hom]
    exact Subsingleton.elim _ _
  have he₂ := Monadicity.isCoCartesianEdge_comp_iso N.inv he₁
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at he₂
  have hedge : e'.app _ (edgeOverImage (F ≫ q) e) = edgeOverImage q (F.app _ e) := by
    refine (SSet.yonedaEquiv_comp _ e').symm.trans
      (congrArg SSet.yonedaEquiv (pullback.hom_ext ?_ ?_))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) (pullback.lift_fst _ _ _)).trans
          ((SSet.yonedaEquiv_symm_comp _ _).trans (pullback.lift_fst _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  rw [hedge] at he₂
  exact he₂

end LanglandsSpectral
