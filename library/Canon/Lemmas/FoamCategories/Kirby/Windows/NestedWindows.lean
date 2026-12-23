import Canon.Lemmas.FoamCategories.Kirby.Windows.Squares

/-!
# Carrying through two outer stages

A local change of three stages can be carried into the outer factors of a split first stage and of
a split last stage.  The two ways of nesting the carriers agree: carrying through the first stage
and then through the last one is carrying through the last one and then through the first one.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat
variable {k : Type} [CommRing k] {n q₁ q₂ m₁ m₂ c : ℕ}
variable {X : List TowerStage} {x x' s s' y z z' u u' v : TowerStage}
  {hX : towerAfter n X = q₁}
  {hv : towerAfter q₂ [v] = c} {hy : towerAfter m₁ [y] = m₂}
  {hs : towerAfter q₁ [s] = m₁} {hs' : towerAfter q₁ [s'] = m₁}
  {hu : towerAfter m₂ [u] = q₂} {hu' : towerAfter m₂ [u'] = q₂}
  {hx : towerAfter n [x] = m₁} {hx' : towerAfter n [x'] = m₁}
  {hz : towerAfter m₂ [z] = c} {hz' : towerAfter m₂ [z'] = c}

/-- A junction above two stages, read below the upper one first. -/
theorem junctionBelow_pair {o a b d e : ℕ} {p q r r₁ r₂ : TowerStage} (hp : towerAfter o [p] = a)
    (hq : towerAfter a [q] = b) {hr : towerAfter b [r] = d} {h₁ : towerAfter b [r₁] = e}
    {h₂ : towerAfter e [r₂] = d}
    (η : towerArrow k b [r] hr ≅ towerArrow k b [r₁] h₁ ≫ towerArrow k e [r₂] h₂) :
    (junctionBelow (P := [p, q]) (towerAfter_window hp hq) h₁ h₂ hr η).hom =
      (joinIso [p] [q, r] hp (towerAfter_window hq hr)
          (towerAfter_window (towerAfter_window hp hq) hr)).hom ≫
        towerArrow k o [p] hp ◁ (junctionBelow (P := [q]) hq h₁ h₂ hr η).hom ≫ (α_ _ _ _).inv ≫
        (joinIso [p] [q, r₁] hp (towerAfter_window hq h₁)
          (towerAfter_window (towerAfter_window hp hq) h₁)).inv ▷ towerArrow k e [r₂] h₂ := by
  have key : ∀ {o a b d : ℕ} (p q r : TowerStage) (hp : towerAfter o [p] = a)
      (hq : towerAfter a [q] = b) (hr : towerAfter b [r] = d),
      (joinIso (k := k) [p, q] [r] (towerAfter_window hp hq) hr
          (towerAfter_window (towerAfter_window hp hq) hr)).hom =
        (joinIso [p] [q, r] hp (towerAfter_window hq hr)
            (towerAfter_window (towerAfter_window hp hq) hr)).hom ≫
          towerArrow k o [p] hp ◁ (joinIso [q] [r] hq hr (towerAfter_window hq hr)).hom ≫
          (α_ _ _ _).inv ≫
          (joinIso [p] [q] hp hq (towerAfter_window hp hq)).inv ▷ towerArrow k b [r] hr := by
    intro o a b d p q r hp hq hr
    have e := joinIso_assoc (k := k) (q := d) [p] [q] [r] hp hq hr (towerAfter_window hp hq)
      (towerAfter_window hq hr) (towerAfter_window (towerAfter_window hp hq) hr)
      (towerAfter_window (towerAfter_window hp hq) hr) rfl
    erw [Category.id_comp] at e
    rw [← cancel_mono ((joinIso (k := k) [p] [q] hp hq (towerAfter_window hp hq)).hom ▷
      towerArrow k b [r] hr ≫ (α_ _ _ _).hom)]
    refine e.symm.trans ?_
    simp
  have key₁ := key p q r₁ hp hq h₁
  simp only [junctionBelow, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeft_comp, Category.assoc]
  erw [key p q r hp hq hr]
  rw [← cancel_mono (((joinIso (k := k) [p, q] [r₁] (towerAfter_window hp hq) h₁
    (towerAfter_window (towerAfter_window hp hq) h₁)).hom) ▷ towerArrow k e [r₂] h₂)]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  erw [key₁]
  simp [← whisker_exchange_assoc]

/-- Carrying through both outer stages in either order. -/
theorem lowerConj_upperConj_comm
    (ζ : towerArrow k n [x] hx ≅ towerArrow k n X hX ≫ towerArrow k q₁ [s] hs)
    (ζ' : towerArrow k n [x'] hx' ≅ towerArrow k n X hX ≫ towerArrow k q₁ [s'] hs')
    (η : towerArrow k m₂ [z] hz ≅ towerArrow k m₂ [u] hu ≫ towerArrow k q₂ [v] hv)
    (η' : towerArrow k m₂ [z'] hz' ≅ towerArrow k m₂ [u'] hu' ≫ towerArrow k q₂ [v] hv)
    (g : towerArrow k q₁ [s, y, u] (towerAfter_window hs (towerAfter_window hy hu)) ⟶
      towerArrow k q₁ [s', y, u'] (towerAfter_window hs' (towerAfter_window hy hu'))) :
    lowerConj (P := [x, y]) (P' := [x', y]) (X := [u]) (X' := [u']) (Z := [z]) (Z' := [z'])
        (towerAfter_window hx hy) (towerAfter_window hx' hy) η η'
        (upperConj (U := [y, u]) (U' := [y, u']) (Y := [s]) (Y' := [s']) (Z := [x]) (Z' := [x'])
          (towerAfter_window hy hu) (towerAfter_window hy hu') ζ ζ' g) =
      upperConj (U := [y, z]) (U' := [y, z']) (Y := [s]) (Y' := [s']) (Z := [x]) (Z' := [x'])
          (towerAfter_window hy hz) (towerAfter_window hy hz') ζ ζ'
        (lowerConj (P := [s, y]) (P' := [s', y]) (X := [u]) (X' := [u']) (Z := [z]) (Z' := [z'])
          (towerAfter_window hs hy) (towerAfter_window hs' hy) η η' g) := by
  have e₁ := junctionBelow_pair (k := k) hx hy η
  have e₂ := junctionBelow_pair (k := k) hs hy η
  have i₁ : ∀ {o a : ℕ} {p : TowerStage} (hp : towerAfter o [p] = a) (hq : towerAfter a [y] = m₂),
      (junctionBelow (P := [p, y]) (towerAfter_window hp hq) hu' hv hz' η').inv =
        (joinIso [p] [y, u'] hp (towerAfter_window hq hu')
          (towerAfter_window (towerAfter_window hp hq) hu')).hom ▷ towerArrow k q₂ [v] hv ≫
        (α_ _ _ _).hom ≫
        towerArrow k o [p] hp ◁ (junctionBelow (P := [y]) hq hu' hv hz' η').inv ≫
        (joinIso [p] [y, z'] hp (towerAfter_window hq hz')
          (towerAfter_window (towerAfter_window hp hq) hz')).inv := fun hp hq => by
    rw [← cancel_epi (junctionBelow (k := k) (P := [_, y]) (towerAfter_window hp hq) hu' hv hz'
      η').hom, Iso.hom_inv_id, junctionBelow_pair hp hq η']
    simp
  simp only [lowerConj, upperConj]
  erw [e₁, e₂, i₁ hx' hy, i₁ hs' hy]
  simp only [junctionAbove, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  obtain ⟨J, hJ⟩ : ∃ J : towerArrow k m₁ [y, z] (towerAfter_window hy hz) ⟶
      towerArrow k m₁ [y, u] (towerAfter_window hy hu) ≫ towerArrow k q₂ [v] hv,
      J = (junctionBelow (P := [y]) hy hu hv hz η).hom := ⟨_, rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : towerArrow k m₁ [y, u'] (towerAfter_window hy hu') ≫
      towerArrow k q₂ [v] hv ⟶ towerArrow k m₁ [y, z'] (towerAfter_window hy hz'),
      J' = (junctionBelow (P := [y]) hy hu' hv hz' η').inv := ⟨_, rfl⟩
  simp only [List.cons_append, List.nil_append]
  erw [← hJ, ← hJ']
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc ζ'.inv J']
  simp

end FoamCat
