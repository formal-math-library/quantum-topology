/-
The towers of words on two bundles as arrows, and the classes of their middle stage.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.StackedStage
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPlanar
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteTowers

/-!
# Words on two bundles as arrows

A planar word on the two bundles of a site, moved past the strands on their left, is a word on all
strands of the cable at the level.  Its tower is then an arrow, and the classes between two such
stages lift to the towers.  In particular a saddle followed by the saddle back lifts to the sum of
the two dots.

## Main definitions

* `FoamCat.TangleMarking.siteStrands`: the strands of the cable at the level.
* `FoamCat.TangleMarking.IsSiteWord`: the words that fit there.
* `FoamCat.TangleMarking.IsBandSite.siteArrow`, `FoamCat.TangleMarking.siteStage`: the tower and
  its middle stage as arrows.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_siteLift`: classes of the middle stage lift.
* `FoamCat.TangleMarking.IsBandSite.siteLift_comp_back`: a saddle and the saddle back.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
  (i : Fin r) (P₀ : ℕ)

/-- The strands of the cable at the level of the mark. -/
abbrev siteStrands : ℕ := (M.siteLevel m i).sum

/-- The word, moved to the two bundles, fits on the strands of the level. -/
abbrev IsSiteWord (β : List PlanarPiece) : Prop :=
  IsPlanarWord (M.siteStrands m i) (M.siteStrands m i)
    (β.map (PlanarPiece.move (M.siteOffset m i P₀)))

variable {M m i P₀}

/-- The middle stage of a word as an arrow. -/
abbrev siteStage (k : Type) [Field k] (g : ℤ) {β : List PlanarPiece}
    (hβ : M.IsSiteWord m i P₀ β) :
    (⟨M.siteStrands m i⟩ : TangleBicat k) ⟶ ⟨M.siteStrands m i⟩ :=
  towerArrow k _ [((0 : ℤ), g, β.map (PlanarPiece.move (M.siteOffset m i P₀)))] hβ.after

variable {a : ℕ} (h : M.IsBandSite m i a P₀)

include h

/-- The halves of the cable fit around a word. -/
theorem IsBandSite.isMiddle_site (g : ℤ) {β : List PlanarPiece} (hβ : M.IsSiteWord m i P₀ β) :
    IsMiddle T.layers u.length v.length (segmentBase T.layers m)
      (lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
        (M.siteLevel m i) (M.point i).1)
      (upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
        (M.siteLevel m i) (M.point i).1)
      (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))) (M.point i).1 :=
  (M.isCutConfig_straight h.pos h.lt).isMiddle rfl T.isPath hβ.after

/-- The tower of a word fits. -/
theorem IsBandSite.towerAfter_siteTower (q q' : ℕ → ℤ) (g : ℤ) {β : List PlanarPiece}
    (hβ : M.IsSiteWord m i P₀ β) :
    towerAfter u.length (M.siteTower m i P₀ q q' g β) = v.length :=
  (h.isMiddle_site g hβ).towerAfter_eq

/-- The tower of a word as an arrow. -/
abbrev IsBandSite.siteArrow (k : Type) [Field k] (q q' : ℕ → ℤ) (g : ℤ) {β : List PlanarPiece}
    (hβ : M.IsSiteWord m i P₀ β) : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length _ (h.towerAfter_siteTower q q' g hβ)

/-- The strands below the cut are those of the level. -/
theorem IsBandSite.towerAfter_below_cut (q : ℕ → ℤ) :
    towerAfter u.length ((List.range (M.point i).1).flatMap
      (stateLevel T.layers (cableBase m) (segmentBase T.layers m)
        (lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
          (M.siteLevel m i) (M.point i).1) q)) = M.siteStrands m i := by
  have hM := h.isMiddle_site (β := []) 0 ⟨trivial, rfl, rfl⟩
  rw [hM.towerAfter_below le_rfl]
  congr 1
  have := ((M.isCutConfig_straight (m := m) h.pos h.lt).lower _ le_rfl).spec.2.1
  have e := (M.multiplicities_siteLevel (m := m) h.pos h.lt).1
  simp only [lowerPieces, if_true] at this ⊢
  exact this.trans e

variable {k : Type} [Field k] {q q' : ℕ → ℤ} {g g₁ g₂ : ℤ} {β β₁ β₂ : List PlanarPiece}
  {hβ : M.IsSiteWord m i P₀ β} {hβ₁ : M.IsSiteWord m i P₀ β₁} {hβ₂ : M.IsSiteWord m i P₀ β₂}

/-- **A class of the middle stage lifts to the towers.** -/
theorem IsBandSite.exists_siteLift
    (V : siteStage k g hβ ⟶ siteStage k g₁ hβ₁) :
    ∃ F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁,
      IsLift (2 * (M.point i).1 + 1) V F := by
  have hM := h.isMiddle_site g hβ
  have key : ∀ {p p' : ℕ} {γ γ₁ : TowerStage} (hγ : towerAfter p [γ] = p')
      (hγ₁ : towerAfter p [γ₁] = p')
      (V : towerArrow k p [γ] hγ ⟶ towerArrow k p [γ₁] hγ₁),
      γ = (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))) →
      γ₁ = (0, g₁, β₁.map (PlanarPiece.move (M.siteOffset m i P₀))) →
      p = (sideTops (lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
          (M.siteLevel m i) (M.point i).1 (M.point i).1)).sum →
      p' = (sideBottoms (upperPieces u T.layers (cableBase m) (segmentBase T.layers m)
          (fun _ => []) (M.siteLevel m i) (M.point i).1 (M.point i).1)).sum →
      ∃ F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁,
        IsLift (2 * (M.point i).1 + 1) V F := by
    rintro p p' _ _ hγ hγ₁ V rfl rfl rfl rfl
    exact exists_middleLift hM hγ hγ₁ V _ _
  have hc := M.isCutConfig_straight (m := m) h.pos h.lt
  exact key _ _ V rfl rfl (congrArg List.sum hc.tops_eq).symm
    (congrArg List.sum hc.bottoms_eq).symm

/-- **A saddle and the saddle back are the dots at the two ends of an arc** of the middle that is
not one of the outer stages. -/
theorem IsBandSite.siteLift_comp_back (hg : g - g₁ = -1) (hg₂ : g₂ = g + 2)
    {D D₁ : TemperleyLiebB.Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hs : HasSmoothing k _ (β.map (PlanarPiece.move (M.siteOffset m i P₀))) D 0)
    (hs₁ : HasSmoothing k _ (β₁.map (PlanarPiece.move (M.siteOffset m i P₀))) D₁ 0)
    {z : Fin (M.siteStrands m i) ⊕ Fin (M.siteStrands m i)} (hz : D₁.1 z ≠ D.1 z)
    {U : siteStage k g hβ ⟶ siteStage k g₁ hβ₁} {U' : siteStage k g₁ hβ₁ ⟶ siteStage k g₂ hβ}
    (hU : U ≠ 0) (hU' : U' ≠ 0)
    {F : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' g₁ hβ₁}
    {F' : h.siteArrow k q q' g₁ hβ₁ ⟶ h.siteArrow k q q' g₂ hβ}
    (hF : IsLift (2 * (M.point i).1 + 1) U F) (hF' : IsLift (2 * (M.point i).1 + 1) U' F') :
    ∃ (c : kˣ) (A B : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' (g + 2) hβ),
      IsLift (2 * (M.point i).1 + 1) (stageDot (k := k) 0 g (β.map (PlanarPiece.move (M.siteOffset m i P₀)))
        hβ.after (boundaryEquiv _ _ z)) A ∧
      IsLift (2 * (M.point i).1 + 1) (stageDot (k := k) 0 g (β.map (PlanarPiece.move (M.siteOffset m i P₀)))
        hβ.after (boundaryEquiv _ _ (D₁.1 z))) B ∧
      F ≫ F' ≫ eqToHom (by rw [hg₂]) = (c : k) • (A + B) := by
  subst hg₂
  obtain ⟨ht, s, rfl⟩ := exists_smul_topClass_of_ne_zero (hx := hβ) (hx' := hβ₁) hs hs₁ hU
    (by omega)
  obtain ⟨ht', s', rfl⟩ := exists_smul_topClass_of_ne_zero (hx := hβ₁) (hx' := hβ) hs₁ hs hU'
    (by omega)
  obtain ⟨A, hA⟩ := h.exists_siteLift (q := q) (q' := q') (hβ := hβ) (hβ₁ := hβ) (g := g)
    (g₁ := g + 2) (stageDot (k := k) 0 g (β.map (PlanarPiece.move (M.siteOffset m i P₀))) hβ.after
      (boundaryEquiv _ _ z))
  obtain ⟨B, hB⟩ := h.exists_siteLift (q := q) (q' := q') (hβ := hβ) (hβ₁ := hβ) (g := g)
    (g₁ := g + 2) (stageDot (k := k) 0 g (β.map (PlanarPiece.move (M.siteOffset m i P₀))) hβ.after
      (boundaryEquiv _ _ (D₁.1 z)))
  refine ⟨s * s', A, B, hA, hB, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  refine (hF.comp hF').eq ?_
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, topClass_comp_back 0 ht hs hs₁ ht' hg hz]
  exact (hA.add hB).smul ((s * s' : kˣ) : k)

end FoamCat.TangleMarking

end
