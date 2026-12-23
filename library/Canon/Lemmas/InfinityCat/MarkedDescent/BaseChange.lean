import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Descent of coCartesian sections and pullback of families

Let `p` be the pullback of a coCartesian fibration `q` along `t`.  CoCartesian sections of `p`
over a map `v` are those of `q` over `v ≫ t`, compatibly with restriction, so they descend along
the same maps.

## Main results

* `InfinityCat.MarkedPair.exists_isIso_sectionsOver_of_isPullback`
* `InfinityCat.MarkedPair.Descends.of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {M X B S C K : SSet.{u}} {θ : M ⟶ X} {p : M ⟶ B} {q : X ⟶ S} {t : B ⟶ S}
  (sq : IsPullback θ p q t) (hq : IsCoCartesianFibration q)

include sq hq in
/-- Sections of a pullback over `v` are the sections over `v ≫ t`, family by family. -/
theorem exists_isIso_sectionsOver_of_isPullback (v : K ⟶ B) :
    ∃ F : sectionsOver p v ⟶ sectionsOver q (v ≫ t), IsIso F ∧
      K ◁ F ≫ sectionFamily q (fst K Δ[0] ≫ v ≫ t) (stdSimplex.obj₀Equiv.symm 0) =
        sectionFamily p (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) ≫ θ := by
  let fp := sectionFamily p (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)
  let fq := sectionFamily q (fst K Δ[0] ≫ v ≫ t) (stdSimplex.obj₀Equiv.symm 0)
  have hp : fp ≫ p = fst _ _ ≫ v := by rw [sectionFamily_comp, baseAt_fst]
  have hfq : fq ≫ q = (fst _ _ ≫ v) ≫ t := by rw [sectionFamily_comp, baseAt_fst, Category.assoc]
  obtain ⟨F, hF⟩ := exists_hom_sectionsAt (q := q) (g := fst K Δ[0] ≫ v ≫ t)
    (t := stdSimplex.obj₀Equiv.symm 0) (fp ≫ θ)
    (by rw [baseAt_fst, Category.assoc, sq.w, reassoc_of% hp])
    (fun e y => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (isCoCartesianEdge_sectionFamily e y))
  have hlift : sq.lift fq (fst _ _ ≫ v) hfq ≫ θ = fq := sq.lift_fst _ _ _
  have key : ∀ a, IsCoCartesianEdge q (fq.app (op ⦋1⦌) a) →
      IsCoCartesianEdge p ((sq.lift fq (fst _ _ ≫ v) hfq).app _ a) := fun a ha =>
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1
      ((congrArg (fun φ : _ ⟶ X => IsCoCartesianEdge q (φ.app (op ⦋1⦌) a)) hlift).mpr ha)
  obtain ⟨G, hG⟩ := exists_hom_sectionsAt (q := p) (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (sq.lift fq (fst _ _ ≫ v) hfq)
    (by rw [baseAt_fst, sq.lift_snd])
    (fun e y => key _ (isCoCartesianEdge_sectionFamily e y))
  have hFG : K ◁ (F ≫ G) ≫ fp = fp := sq.hom_ext
    (by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
      exact ((congrArg (K ◁ F ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ θ) hG).trans hlift))).trans hF))
    (by
      rw [Category.assoc, hp, whiskerLeft_fst_assoc])
  have hGF : K ◁ (G ≫ F) ≫ fq = fq := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact (congrArg (K ◁ G ≫ ·) hF).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ) hG).trans hlift))
  exact ⟨F, ⟨G, sectionsAt_hom_ext (hFG.trans (by rw [MonoidalCategory.whiskerLeft_id]; rfl)),
    sectionsAt_hom_ext (hGF.trans (by rw [MonoidalCategory.whiskerLeft_id]; rfl))⟩, hF⟩

include sq hq in
/-- **Descent for a pullback of families**: sections of the pullback descend where those of the
family do. -/
theorem Descends.of_isPullback {v : K ⟶ B} {r : C ⟶ K} (h : Descends q (v ≫ t) r) :
    Descends p v r := by
  obtain ⟨F, hF, hFf⟩ := exists_isIso_sectionsOver_of_isPullback sq hq v
  obtain ⟨G, hG, hGf⟩ := exists_isIso_sectionsOver_of_isPullback sq hq (r ≫ v)
  have := hq.1
  have hp : InnerFibration p := (hq.of_isPullback sq).1
  have := quasicategory_sectionsOver hp v
  have := quasicategory_sectionsOver hp (r ≫ v)
  have := quasicategory_sectionsOver (q := q) inferInstance (v ≫ t)
  have := quasicategory_sectionsOver (q := q) inferInstance ((r ≫ v) ≫ t)
  rw [descends_iff_isEquivalence (Category.assoc r v t).symm] at h
  have e : restriction p r (rfl : r ≫ v = r ≫ v) ≫ G =
      F ≫ restriction q r (Category.assoc r v t).symm := by
    refine sectionsAt_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hGf,
      reassoc_of% (restriction_family (q := p) r (rfl : r ≫ v = r ≫ v)),
      MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family,
      whisker_exchange_assoc, hFf]
  have h' := IsEquivalence.comp (isEquivalence_of_isIso F) h
  rw [← e] at h'
  exact IsEquivalence.of_comp_right (isEquivalence_of_isIso G) h'

end InfinityCat.MarkedPair
