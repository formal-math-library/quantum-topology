/-
Families off the site between the towers of the site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteTurns
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteArrows

/-!
# Natural families between the towers of a site

The tower of a site with a word between cables of colours is a tower off the site with the word
above the junction.  So a natural family gives maps between the towers of two cables at the site
that commute up to units with the lifts of the classes of the words.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_siteFamily`: the maps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m m' : Fin r → ℕ} {i : Fin r} {a a' P₀ n₁ n₂ : ℕ} (h : M.IsBandSite m i a P₀)
  (h' : M.IsBandSite m' i a' P₀) {k : Type} [Field k]
  (H : IsOffSite u T.layers (cableBase m) (M.point i).1 P₀ n₁ n₂ (segmentBase T.layers m)
    fun _ => [])
  (H' : IsOffSite u T.layers (cableBase m') (M.point i).1 P₀ n₁ n₂ (segmentBase T.layers m')
    fun _ => [])

/-- The shift of the cable cut at the level of the mark, as one. -/
abbrev siteShifts (_ : M.IsBandSite m i a P₀) (q q' : ℕ → ℤ) : ℕ → ℤ := fun l =>
  if l ≤ (M.point i).1 then q l else q' l

include h H in
/-- Words on the two bundles fit on the strands of the level. -/
theorem isSiteWord {β : List PlanarPiece} (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) :
    M.IsSiteWord m i P₀ β := by
  obtain ⟨-, ea⟩ := M.multiplicities_siteLevel (m := m) (i := i) h.pos h.lt
  have := H.planar_middle false hβ
  simp only [offSiteMid, offSiteShift, cond_false, ea] at this
  simpa [IsSiteWord, siteStrands, siteOffset, siteLevel, List.map_take] using this

/-- **Natural families are maps between the towers of the site** that commute with the lifts of
the classes of the words. -/
theorem exists_siteFamily {q q' r₀ r₀' : ℕ → ℤ}
    {φ : H.Family k H' false false (h.siteShifts q q') (h'.siteShifts r₀ r₀')
      (q' (M.point i).1) (r₀' (M.point i).1)} (hφ : IsOffSite.IsNatural φ) :
    ∃ Φ : ∀ (g : ℤ) (β : List PlanarPiece) (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
        h.siteArrow k q q' g (h.isSiteWord H hβ) ⟶ h'.siteArrow k r₀ r₀' g (h'.isSiteWord H' hβ),
      (∀ g β hβ, Φ g β hβ =
        eqToHom (towerArrow_congr (M.siteTower_eq_offSiteTower h.pos h.lt q q' g β) _ _) ≫
          φ g β hβ ≫ eqToHom
            (towerArrow_congr (M.siteTower_eq_offSiteTower h'.pos h'.lt r₀ r₀' g β).symm _ _)) ∧
      ∀ {β β₁ : List PlanarPiece} {δ g g₁ : ℤ}
        (hp : IsApartPair k (n₁ + n₂) (n₁ + n₂) β β₁ δ), g - g₁ = δ →
      ∀ {U : siteStage k g (h.isSiteWord H hp.planar) ⟶ siteStage k g₁ (h.isSiteWord H hp.planar₁)}
        {U' : siteStage k g (h'.isSiteWord H' hp.planar) ⟶
          siteStage k g₁ (h'.isSiteWord H' hp.planar₁)}
        {F : h.siteArrow k q q' g (h.isSiteWord H hp.planar) ⟶
          h.siteArrow k q q' g₁ (h.isSiteWord H hp.planar₁)}
        {F' : h'.siteArrow k r₀ r₀' g (h'.isSiteWord H' hp.planar) ⟶
          h'.siteArrow k r₀ r₀' g₁ (h'.isSiteWord H' hp.planar₁)},
        U ≠ 0 → U' ≠ 0 → IsLift (2 * (M.point i).1 + 1) U F →
        IsLift (2 * (M.point i).1 + 1) U' F' →
        EqUpToUnit k (Φ g β hp.planar ≫ F') (F ≫ Φ g₁ β₁ hp.planar₁) := by
  refine ⟨_, fun g β hβ => rfl, fun {β β₁ δ g g₁} hp hg {U U' F F'} hU hU' hF hF' => ?_⟩
  obtain ⟨-, ea⟩ := M.multiplicities_siteLevel (m := m) (i := i) h.pos h.lt
  obtain ⟨-, ea'⟩ := M.multiplicities_siteLevel (m := m') (i := i) h'.pos h'.lt
  set eS := fun g β => M.siteTower_eq_offSiteTower (m := m) (P₀ := P₀) h.pos h.lt q q' g β
  set eS' := fun g β => M.siteTower_eq_offSiteTower (m := m') (P₀ := P₀) h'.pos h'.lt r₀ r₀' g β
  have hs₁ := H.towerAfter_offSiteTower false T.isPath hp.planar (h.siteShifts q q') g
    (q' (M.point i).1)
  have hs₂ := H.towerAfter_offSiteTower false T.isPath hp.planar₁ (h.siteShifts q q') g₁
    (q' (M.point i).1)
  have hs₁' := H'.towerAfter_offSiteTower false T.isPath hp.planar (h'.siteShifts r₀ r₀') g
    (r₀' (M.point i).1)
  have hs₂' := H'.towerAfter_offSiteTower false T.isPath hp.planar₁ (h'.siteShifts r₀ r₀') g₁
    (r₀' (M.point i).1)
  obtain ⟨V, hV, hV0⟩ := ((hF.eqToHom_comp (eS g β).symm hs₁).comp_eqToHom (eS g₁ β₁)
    hs₂).exists_congr_window
      (D := [((0 : ℤ), g, β.map (PlanarPiece.move (offSiteShift u T.layers (cableBase m)
        (segmentBase T.layers m) (M.point i).1 P₀ false)))])
      (D' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (offSiteShift u T.layers (cableBase m)
        (segmentBase T.layers m) (M.point i).1 P₀ false)))])
      (hD := (H.planar_middle false hp.planar).after)
      (hD' := (H.planar_middle false hp.planar₁).after)
      (by simp [offSiteMid, ea]) (by simp [offSiteMid, ea])
      (by simp [offSiteShift, offSiteMid, ea, siteOffset, siteLevel, List.map_take])
      (by simp [offSiteShift, offSiteMid, ea, siteOffset, siteLevel, List.map_take])
  obtain ⟨V', hV', hV0'⟩ := ((hF'.eqToHom_comp (eS' g β).symm hs₁').comp_eqToHom (eS' g₁ β₁)
    hs₂').exists_congr_window
      (D := [((0 : ℤ), g, β.map (PlanarPiece.move (offSiteShift u T.layers (cableBase m')
        (segmentBase T.layers m') (M.point i).1 P₀ false)))])
      (D' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (offSiteShift u T.layers (cableBase m')
        (segmentBase T.layers m') (M.point i).1 P₀ false)))])
      (hD := (H'.planar_middle false hp.planar).after)
      (hD' := (H'.planar_middle false hp.planar₁).after)
      (by simp [offSiteMid, ea']) (by simp [offSiteMid, ea'])
      (by simp [offSiteShift, offSiteMid, ea', siteOffset, siteLevel, List.map_take])
      (by simp [offSiteShift, offSiteMid, ea', siteOffset, siteLevel, List.map_take])
  have key := ((hφ hp hg (hV0 hU) (hV0' hU') hV hV').comp_left
    (eqToHom (towerArrow_congr (eS g β) (h.towerAfter_siteTower q q' g
      (h.isSiteWord H hp.planar)) hs₁))).comp_right
    (eqToHom (towerArrow_congr (eS' g₁ β₁).symm hs₂' (h'.towerAfter_siteTower r₀ r₀' g₁
      (h'.isSiteWord H' hp.planar₁))))
  simpa using key

end FoamCat.TangleMarking.IsBandSite

end
