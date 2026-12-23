import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Restriction of coCartesian sections along a map along which sections descend

Restriction of coCartesian sections with parameters is compared fibre by fibre: it is an
equivalence when sections descend at every parameter.

## Main results

* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_descends`.
* `InfinityCat.descends_of_isEquivalence_coCartesianSectionsRestrict`: the converse, for sections
  without parameters.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S T C K : SSet.{u}} {q : X ⟶ S}

/-- Restriction along `a` is an equivalence on the fibre over a parameter exactly when sections
descend along `a` there. -/
theorem isEquivalence_fibreMap_restrict_iff_descends (hq : InnerFibration q) (g : K ⊗ T ⟶ S)
    (a : C ⟶ K) (t : T _⦋0⦌) :
    IsEquivalence (fibreMap (coCartesianSectionsRestrict q g a)
      (coCartesianSectionsRestrict_proj q g a) t) ↔
      MarkedPair.Descends q (MarkedPair.baseAt g t) a := by
  let F := coCartesianSectionsRestrict q g a
  have hF : F ≫ coCartesianSectionsProj q (a ▷ T ≫ g) = coCartesianSectionsProj q g :=
    coCartesianSectionsRestrict_proj q g a
  refine MarkedPair.Descends.iff_isEquivalence (r := a) hq rfl ?_ ?_
  · rw [MarkedPair.baseAt, MarkedPair.baseAt, ← Category.assoc, lift_whiskerRight,
      Category.id_comp, ← Category.assoc a, comp_lift, Category.comp_id, comp_const]
  · have e : F ≫ (coCartesianSections q (a ▷ T ≫ g)).ι =
        (coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T :=
      Subcomplex.lift_ι _ _
    have e' : fibreMap F hF t ≫ (fibre (coCartesianSectionsProj q (a ▷ T ≫ g)) t).ι =
        (fibre (coCartesianSectionsProj q g) t).ι ≫ F :=
      Subcomplex.lift_ι _ _
    rw [MarkedPair.sectionFamily, MarkedPair.sectionFamily,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% e', reassoc_of% e, whiskerRight_fst,
      ← Category.assoc _ (fst _ T), ← Category.assoc, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_pre, whisker_exchange_assoc, MonoidalClosed.uncurry_eq]

/-- If restriction of the sections without parameters along `a` is an equivalence, sections
descend along `a`. -/
theorem descends_of_isEquivalence_coCartesianSectionsRestrict (hq : InnerFibration q) (v : K ⟶ S)
    (a : C ⟶ K)
    (h : IsEquivalence (coCartesianSectionsRestrict q (fst K (Δ[0] : SSet.{u}) ≫ v) a)) :
    MarkedPair.Descends q v a := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ v
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) pt
  have := isIso_fibre_ι_point (coCartesianSectionsProj q (a ▷ Δ[0] ≫ g)) pt
  let F := coCartesianSectionsRestrict q g a
  have hF : F ≫ coCartesianSectionsProj q (a ▷ Δ[0] ≫ g) = coCartesianSectionsProj q g :=
    coCartesianSectionsRestrict_proj q g a
  have e : fibreMap F hF pt = (fibre (coCartesianSectionsProj q g) pt).ι ≫ F ≫
      inv (fibre (coCartesianSectionsProj q (a ▷ Δ[0] ≫ g)) pt).ι := by
    simp only [fibreMap, ← cancel_mono (fibre (coCartesianSectionsProj q (a ▷ Δ[0] ≫ g)) pt).ι,
      Subcomplex.lift_ι, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h' : IsEquivalence (fibreMap F hF pt) := by
    rw [e]
    exact h.iso_comp_iso (asIso (fibre (coCartesianSectionsProj q g) pt).ι)
      (asIso (fibre (coCartesianSectionsProj q (a ▷ Δ[0] ≫ g)) pt).ι).symm
  exact MarkedPair.baseAt_fst v ▸
    (isEquivalence_fibreMap_restrict_iff_descends hq g a pt).1 h'

/-- If sections descend along `a` at every parameter, restriction along `a` is an equivalence. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_descends [Quasicategory S] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (g : K ⊗ T ⟶ S) (a : C ⟶ K)
    (h : ∀ t : T _⦋0⦌, MarkedPair.Descends q (MarkedPair.baseAt g t) a) :
    IsEquivalence (coCartesianSectionsRestrict q g a) := by
  let F := coCartesianSectionsRestrict q g a
  have hF : F ≫ coCartesianSectionsProj q (a ▷ T ≫ g) = coCartesianSectionsProj q g :=
    coCartesianSectionsRestrict_proj q g a
  have hp : IsCoCartesianFibration (coCartesianSectionsProj q g) :=
    hq.isCoCartesianFibration_familiesProj
  have hc : ∀ e, IsCoCartesianEdge (coCartesianSectionsProj q g) e →
      IsCoCartesianEdge (coCartesianSectionsProj q (a ▷ T ≫ g)) (F.app _ e) := fun e he =>
    (hq.isCoCartesianEdge_familiesProj_iff _).2 fun c => by
      have h := (hq.isCoCartesianEdge_familiesProj_iff e).1 he (a.app _ c)
      rw [← σ_naturality_apply] at h
      exact h
  have hfib : ∀ t, IsEquivalence (fibreMap F hF t) := fun t =>
    (isEquivalence_fibreMap_restrict_iff_descends hq.1 g a t).2 (h t)
  have key : ∀ {Z W : SSet.{u}} (G : Z ⟶ W) (p : Z ⟶ T) (r : W ⟶ T) (hG : G ≫ r = p),
      IsCoCartesianFibration r → IsCoCartesianFibration p →
      (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge r (G.app _ e)) →
      (∀ t, IsEquivalence (fibreMap G hG t)) → IsEquivalence G := by
    rintro Z W G p r rfl hr hp hc hfib
    exact isEquivalence_of_fibrewise hr hp hc hfib
  exact key F _ _ hF hq.isCoCartesianFibration_familiesProj hp hc hfib

end InfinityCat
