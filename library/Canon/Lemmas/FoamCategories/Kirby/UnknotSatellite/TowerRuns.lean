/-
Dots on a stage of straight strands in a tower of circles.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.StrandRuns
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots

/-!
# Dots in a tower of circles

In a tower that consists of one smoothing, straight strands and another smoothing, dots on strands
of different circles do not vanish.

## Main results

* `FoamCat.StrandsRun.exists_comp_lift_ne_zero`
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {b : ℕ}

/-- **Dots on strands of different circles** in a tower do not vanish. -/
theorem StrandsRun.exists_comp_lift_ne_zero {pre post S S' : List TowerStage}
    (hpre : towerAfter 0 pre = b) (hpost : towerAfter b post = 0) {Y : ShiftedDotted k (0 + b)}
    {O : Smoothing (b + 0)} (α : towerArrow k 0 pre hpre ≅ komArrow (summandKom 0 Y))
    (γ : towerArrow k b post hpost ≅ komArrow (TangleKom.single (k := k) O 0 0))
    {L : List (Fin b)} {q q' : ℤ} {G : strandsArrow k b 0 q ⟶ strandsArrow k b 0 q'}
    (h : StrandsRun L G) (hL : (L.map (seamLoop (ShiftedDotted.of k O q) Y)).Nodup) {s : ℤ}
    (hs : s = q + Y.shift + (stackObj (ShiftedDotted.of k O q) Y).smoothing.loopCount)
    (eS : S = pre ++ ([(0, q, [])] ++ post)) {hS : towerAfter 0 S = 0} {hS' : towerAfter 0 S' = 0}
    {g : towerArrow k 0 S hS ⟶ towerArrow k 0 S' hS'}
    (hg : IsLift (B := [(0, q, [])]) (B' := [(0, q', [])]) (hB := rfl) (hB' := rfl) pre.length
      G g) :
    ∃ u : komArrow (summandKom (0 + 0) (ShiftedDotted.emptyShifted k s)) ⟶ towerArrow k 0 S hS,
      u ≫ g ≠ 0 := by
  obtain ⟨u, hu⟩ := h.exists_comp_ne_zero α γ hL hs
  obtain ⟨pre', post', hpre', hpost', eT, rfl, hl, rfl⟩ := hg
  obtain ⟨rfl, rfl⟩ := cut_unique (eS.symm.trans eT) hl.symm
  subst eS
  let A := towerArrow k 0 pre hpre
  let C := towerArrow k b post hpost
  let j := fun q : ℤ => joinIso (k := k) pre ([(0, q, [])] ++ post) hpre
    (towerAfter_window (hpre ▸ rfl) hpost) (towerAfter_cut hpre rfl hpost)
  let i : ∀ q : ℤ, towerArrow k b ([(0, q, [])] ++ post) (towerAfter_window rfl hpost) ≅
      strandsArrow k b 0 q ≫ C := fun q =>
    joinIso (k := k) (n := b) [(0, q, [])] post rfl hpost (towerAfter_window rfl hpost)
  refine ⟨u ≫ A ◁ (i q).inv ≫ (j q).inv, fun h0 => hu ?_⟩
  have h1 : (u ≫ A ◁ (i q).inv ≫ (j q).inv) ≫ (j q).hom ≫
      A ◁ ((i q).hom ≫ G ▷ C ≫ (i q').inv) ≫ (j q').inv = 0 := by
    refine Eq.trans ?_ h0
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp] at h1
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    ← Category.assoc] at h1
  exact Limits.zero_of_comp_mono (A ◁ (i q').inv ≫ (j q').inv) h1

end FoamCat

end
