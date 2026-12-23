import Canon.Lemmas.FurtherNotions.StableMap.LineGluing

/-!
# Base change of schemes that are glued over the projective line

## Main results

* `FurtherNotions.StableMap.LineGluing.isPullback_chartMap_toSpec`: a map of glued schemes is a base
  change of affine schemes if it is one in the charts.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace FurtherNotions.StableMap.LineGluing

variable {k : Type u} [CommRing k] {D D' : LineGluing k} (a : ∀ i, D.A i →ₐ[k] D'.A i)
  (l : D.L →ₐ[k] D'.L) (h : ∀ i, (D'.res i).comp (a i) = l.comp (D.res i))

/-- A chart is the inverse image of the corresponding chart. -/
theorem isPullback_chartMap (ha : ∀ i, a i (D.coord i) = D'.coord i) (i : Fin 2) :
    IsPullback (D'.chart i) (Spec.map (CommRingCat.ofHom (a i).toRingHom)) (chartMap a l h)
      (D.chart i) := by
  refine (IsOpenImmersion.isPullback _ _ _ _ (chart_chartMap a l h i) ?_).flip
  rw [← preimage_opensRange, ← preimage_opensRange, ← chartMap_toLine a l h ha]
  rfl

/-- **A map of glued schemes is a base change of affine schemes if it is one in the charts.** -/
theorem isPullback_chartMap_toSpec (ha : ∀ i, a i (D.coord i) = D'.coord i)
    {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] {s : S →ₐ[k] S'}
    {g : ∀ i, S →ₐ[k] D.A i} (hg : (D.res 0).comp (g 0) = (D.res 1).comp (g 1))
    {g' : ∀ i, S' →ₐ[k] D'.A i} (hg' : (D'.res 0).comp (g' 0) = (D'.res 1).comp (g' 1))
    (hs : ∀ i, IsPushout (CommRingCat.ofHom (g i).toRingHom) (CommRingCat.ofHom s.toRingHom)
      (CommRingCat.ofHom (a i).toRingHom) (CommRingCat.ofHom (g' i).toRingHom)) :
    IsPullback (chartMap a l h) (D'.toSpec g' hg') (D.toSpec g hg)
      (Spec.map (CommRingCat.ofHom s.toRingHom)) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (.mkOfCovers (Fin 2) (fun i => Spec (.of (D.A i)))
    D.chart D.exists_chart_eq) fun i => ?_
  have hi := isPullback_chartMap a l h ha i
  have hc := isPullback_SpecMap_of_isPushout _ _ _ _ (hs i)
  refine hc.of_iso hi.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hi.isoPullback_hom_snd.symm
  · refine (Category.comp_id _).trans ((D'.chart_toSpec g' hg' i).symm.trans ?_)
    exact (hi.isoPullback_hom_fst_assoc _).symm
  · exact (Category.comp_id _).trans ((D.chart_toSpec g hg i).symm.trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end FurtherNotions.StableMap.LineGluing
