import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness

/-!
# The associated map of a fibration that is a base change

Let `q : X ⟶ S` be a coCartesian fibration and let `G : K × Δ¹ ⟶ S`.  The map that the base change
of `q` along `G` amounts to sends a coCartesian edge of `X` over the image of `{k} × Δ¹` to its end.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_iso_of_isPullback`: coCartesian edges of a base change.
* `InfinityCat.isAssociatedMap_of_isPullback`: the associated map of a base change.
* `InfinityCat.IsAssociatedMap.exists_comp_eq`: two maps associated to one fibration agree strictly
  after equivalences, if the second one is an isofibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {X S T W E K Y : SSet.{u}} {q : X ⟶ S}

namespace coCartesianArrowsOver

/-- Two families of coCartesian arrows agree if their arrows and their parameters do. -/
theorem hom_ext {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
    {σ τ : T ⟶ coCartesianArrowsOver p g} (h : σ ≫ arrow p g = τ ≫ arrow p g)
    (h' : σ ≫ proj p g = τ ≫ proj p g) : σ = τ :=
  pullback.hom_ext ((cancel_mono (coCartesianArrows p).ι).1 (by
    simpa only [Category.assoc] using h)) h'

/-- **The coCartesian edges of a base change** over a family of edges are the coCartesian edges over
the images of these edges. -/
theorem exists_iso_of_isPullback (hq : IsCoCartesianFibration q) {P : E ⟶ T} {a : E ⟶ X}
    {G : T ⟶ S} (sq : IsPullback a P q G) (g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj T)
    {g' : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} (hg : g ≫ (ihom (Δ[1] : SSet.{u})).map G = g') :
    ∃ e : coCartesianArrowsOver P g ≅ coCartesianArrowsOver q g',
      e.hom ≫ proj q g' = proj P g ∧ e.hom ≫ finish q g' = finish P g ≫ a := by
  subst hg
  obtain ⟨m, hm, hm'⟩ := exists_lift (p := q) (g := g ≫ (ihom (Δ[1] : SSet.{u})).map G) (proj P g)
    (uncurry (arrow P g) ≫ a) (by
      rw [Category.assoc, sq.w, ← Category.assoc, ← uncurry_natural_right, arrow_map,
        ← uncurry_natural_right, Category.assoc]) fun k => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← ihomEdge_app]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (isCoCartesianEdge_arrow k)
  have hw : uncurry (arrow q (g ≫ (ihom (Δ[1] : SSet.{u})).map G)) ≫ q =
      uncurry (proj q (g ≫ (ihom (Δ[1] : SSet.{u})).map G) ≫ g) ≫ G := by
    rw [← uncurry_natural_right, arrow_map, ← uncurry_natural_right, Category.assoc]
  obtain ⟨n, hn, hn'⟩ := exists_lift (p := P) (g := g) (proj q (g ≫ (ihom (Δ[1] : SSet.{u})).map G))
    (sq.lift _ _ hw) (sq.lift_snd _ _ _) fun k => by
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst, ← ihomEdge_app]
    exact isCoCartesianEdge_arrow k
  have hma : m ≫ arrow q _ = arrow P g ≫ (ihom (Δ[1] : SSet.{u})).map a := by
    rw [hm', curry_natural_right, curry_uncurry]
  refine ⟨⟨m, n, hom_ext ?_ ?_, hom_ext ?_ ?_⟩, hm, ?_⟩
  · rw [Category.assoc, hn', Category.id_comp]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, ← uncurry_natural_left, hma, uncurry_natural_right]
    · rw [Category.assoc, sq.lift_snd, ← uncurry_natural_left, ← Category.assoc, hm, ← arrow_map,
        uncurry_natural_right]
  · rw [Category.assoc, hn, hm, Category.id_comp]
  · rw [Category.assoc, hma, ← Category.assoc, hn', ← curry_natural_right, sq.lift_fst,
      curry_uncurry, Category.id_comp]
  · rw [Category.assoc, hm, hn, Category.id_comp]
  · rw [← Category.assoc, hma, Category.assoc, map_arrowEnd, ← Category.assoc]

end coCartesianArrowsOver

open coCartesianArrowsOver

/-- **The associated map of a base change** `P` of `q : X ⟶ S` along a map `G` on `K × Δ¹` sends a
coCartesian edge of `X` over the image of `{k} × Δ¹` to its end. -/
theorem isAssociatedMap_of_isPullback [Quasicategory K] (hq : IsCoCartesianFibration q)
    {P : E ⟶ K ⊗ Δ[1]} {a : E ⟶ X} {G : K ⊗ Δ[1] ⟶ S} (sq : IsPullback a P q G)
    {g : K ⟶ (ihom (Δ[1] : SSet.{u})).obj S} (hg : cylinderArrows K ≫ (ihom _).map G = g)
    {b : Y ⟶ X} {p : Y ⟶ K} (sqb : IsPullback b p q (g ≫ arrowEnd S 1)) {Z : SSet.{u}}
    (i : Z ≅ coCartesianArrowsOver q g) {r : Z ⟶ Y} (hrb : r ≫ b = i.hom ≫ finish q g)
    (hrp : r ≫ p = i.hom ≫ proj q g) : IsAssociatedMap P p r := by
  have hP := hq.of_isPullback sq
  have hT := isCoCartesianFibration_proj (g := cylinderArrows K) hP
  have hL := isCoCartesianFibration_lastPart hP
  have hp := hq.of_isPullback sqb
  have := hT.1
  have := hL.1
  have := hp.1
  have := quasicategory_of_innerFibration (transportArrows.proj P)
  have := quasicategory_of_innerFibration (lastPart.proj P)
  obtain ⟨e, he, he'⟩ := exists_iso_of_isPullback hq sq (cylinderArrows K) hg
  have sqL := (isPullback_lastPart P).paste_horiz sq
  rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, hg] at sqL
  let c := sqL.isoIsPullback _ _ sqb
  have hcp : c.hom ≫ p = lastPart.proj P := sqL.isoIsPullback_hom_snd _ _ sqb
  have hr : IsCoCartesianFibration (r ≫ p) := (isCoCartesianFibration_proj hq).of_isPullback
    (IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hrp]⟩ :
      IsPullback i.hom (r ≫ p) (proj q g) (𝟙 K))
  refine ⟨(e ≪≫ i.symm).hom, c.hom, (isEquivalence_of_isIso _).isEquivalenceOver hT hr
    (by simp [hrp, he]), (isEquivalence_of_isIso c.hom).isEquivalenceOver hL hp hcp, ?_⟩
  have h : (e ≪≫ i.symm).hom ≫ r = transportArrows.target P ≫ c.hom := sqb.hom_ext (by
    rw [Category.assoc, hrb, Category.assoc (transportArrows.target P),
      sqL.isoIsPullback_hom_fst _ _ sqb, ← Category.assoc (transportArrows.target P),
      transportArrows.target_ι, ← he']
    simp) (by
    rw [Category.assoc, hrp, Category.assoc (transportArrows.target P), hcp,
      transportArrows.target_proj]
    simp [he])
  rw [h]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- **Two maps associated to one coCartesian fibration** agree after equivalences, strictly if the
second one is an isofibration. -/
theorem IsAssociatedMap.exists_comp_eq [Quasicategory K] {P : E ⟶ K ⊗ Δ[1]} {X' Y' : SSet.{u}}
    {p : Y ⟶ K} {r : X ⟶ Y} {p' : Y' ⟶ K} {r' : X' ⟶ Y'} (h : IsAssociatedMap P p r)
    (h' : IsAssociatedMap P p' r') (hP : IsCoCartesianFibration P) (hr' : IsIsofibration r') :
    ∃ (m : X ⟶ X') (t : Y ⟶ Y'), IsEquivalence m ∧ IsEquivalence t ∧ t ≫ p' = p ∧
      m ≫ r' = r ≫ t := by
  obtain ⟨a, b, ha, hb, hab⟩ := (h.iff_exists_isEquivalenceOver hP).1 h'
  have hp := (h.isCoCartesianFibration hP).1
  have hr := (h.isCoCartesianFibration_comp hP).1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration (r ≫ p)
  have := hr'.1
  have := hr'.2.1
  obtain ⟨v, v₀, v₁, -, hv⟩ := hab.exists_invertibleTransformation
  obtain ⟨H, H₀, Hv, hH⟩ := hr'.exists_lift_transformation a v v₀.symm hv
  refine ⟨ι₁ ≫ H, b, ha.isEquivalence.of_areNaturallyEquivalent ⟨H, H₀, rfl, hH⟩,
    hb.isEquivalence, hb.1, ?_⟩
  rw [Category.assoc, Hv, v₁]

end InfinityCat
