/-
Degrees added to the lowest stage of a tower.
-/
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks
import Canon.Lemmas.FoamCategories.Kirby.Windows.Lift
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Degrees added to the lowest stage of a tower

A tower whose lowest stage has more degrees is the old tower with shifted straight strands put
below.  The maps between two towers are thus those between the towers with the same degrees added to
both, and the lift of a map of some stages stays one.

## Main definitions

* `FoamCat.IsHeadShift`: two towers that differ in the degrees of their lowest stage.
* `FoamCat.headHom`: **the maps** of the towers with more degrees.

## Main results

* `FoamCat.IsLift.headHom`, `FoamCat.IsLift.headHom_zero`: the lifts.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

section Coherence

variable {B : Type*} [Bicategory B] {a b c d : B} {σ : a ⟶ a} {x y : a ⟶ b} {s : b ⟶ c}
  {u : c ⟶ d} {w : b ⟶ d} {P Q : a ⟶ d} {R S : a ⟶ c}

/-- Splitting off a factor below passes the splitting of a composite in two. -/
theorem splitBelow_join (κ : y ≅ σ ≫ x) (j : w ≅ s ≫ u) (eP : P ≅ y ≫ w) (eQ : Q ≅ x ≫ w)
    (eR : R ≅ y ≫ s) (eS : S ≅ x ≫ s) :
    (eP.hom ≫ κ.hom ▷ w ≫ (α_ σ x w).hom ≫ σ ◁ eQ.inv) ≫
        σ ◁ (eQ.hom ≫ x ◁ j.hom ≫ (α_ x s u).inv ≫ eS.inv ▷ u) =
      (eP.hom ≫ y ◁ j.hom ≫ (α_ y s u).inv ≫ eR.inv ▷ u) ≫
        (eR.hom ≫ κ.hom ▷ s ≫ (α_ σ x s).hom ≫ σ ◁ eS.inv) ▷ u ≫ (α_ σ S u).hom := by
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight_assoc]
  refine congrArg (eP.hom ≫ ·) ?_
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  simp

/-- A map of the upper factor, split off and carried over. -/
theorem splitBelow_whiskerLeft {u u' : b ⟶ d} {P P' Q Q' : a ⟶ d} (G : u ⟶ u') (H : Q ≅ σ ≫ P)
    (H' : Q' ≅ σ ≫ P') (J : P ≅ x ≫ u) (J' : P' ≅ x ≫ u') (K : Q ≅ y ≫ u) (K' : Q' ≅ y ≫ u')
    (κ : y ≅ σ ≫ x) (e : H.hom ≫ σ ◁ J.hom = K.hom ≫ κ.hom ▷ u ≫ (α_ σ x u).hom)
    (e' : H'.hom ≫ σ ◁ J'.hom = K'.hom ≫ κ.hom ▷ u' ≫ (α_ σ x u').hom) :
    H.hom ≫ σ ◁ (J.hom ≫ x ◁ G ≫ J'.inv) ≫ H'.inv = K.hom ≫ y ◁ G ≫ K'.inv := by
  rw [← cancel_mono (H'.hom ≫ σ ◁ J'.hom)]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom,
    Category.comp_id]
  rw [reassoc_of% e, e', Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  simp

/-- A map of the lower factor, split off and carried over. -/
theorem splitBelow_whiskerRight {x x' y y' : a ⟶ b} {u : b ⟶ d} {P P' Q Q' : a ⟶ d} (G : x ⟶ x')
    (H : Q ≅ σ ≫ P) (H' : Q' ≅ σ ≫ P') (J : P ≅ x ≫ u) (J' : P' ≅ x' ≫ u) (K : Q ≅ y ≫ u)
    (K' : Q' ≅ y' ≫ u) (κ : y ≅ σ ≫ x) (κ' : y' ≅ σ ≫ x')
    (e : H.hom ≫ σ ◁ J.hom = K.hom ≫ κ.hom ▷ u ≫ (α_ σ x u).hom)
    (e' : H'.hom ≫ σ ◁ J'.hom = K'.hom ≫ κ'.hom ▷ u ≫ (α_ σ x' u).hom) :
    H.hom ≫ σ ◁ (J.hom ≫ G ▷ u ≫ J'.inv) ≫ H'.inv =
      K.hom ≫ (κ.hom ≫ σ ◁ G ≫ κ'.inv) ▷ u ≫ K'.inv := by
  rw [← cancel_mono (H'.hom ≫ σ ◁ J'.hom)]
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom,
    Category.comp_id]
  rw [reassoc_of% e, e', Iso.inv_hom_id_assoc]
  simp

end Coherence

variable {k : Type} [CommRing k] {n m c b : ℕ}

/-- More degrees on the lowest stage keep the number of strands above. -/
theorem towerAfter_addShift (n : ℕ) (h q : ℤ) (x : TowerStage) : ∀ R : List TowerStage,
    towerAfter n (x.addShift h q :: R) = towerAfter n (x :: R)
  | [] => rfl
  | _ :: _ => rfl

variable (k) in
/-- Degrees added to a stage are shifted straight strands below it. -/
theorem nonempty_addShift_iso (h q : ℤ) (x : TowerStage) (hx : towerAfter n [x] = b) :
    Nonempty (towerArrow k n [x.addShift h q] hx ≅
      strandsArrow k n h q ≫ towerArrow k n [x] hx) := by
  obtain ⟨h', q', w⟩ := x
  have hw : wordAfter n w = b := hx
  obtain ⟨e⟩ := nonempty_shift_shift (castTop hw (wordComplex k n w)) h q h' q'
  rw [add_comm h, add_comm q] at e
  let e' : komArrow (((castTop hw (wordComplex k n w)).shift h' q').shift h q) ≅
      komArrow ((castTop hw (wordComplex k n w)).shift (h' + h) (q' + q)) :=
    tangleKomIso (toHtpy.mapIso e)
  exact ⟨stageShiftIso (h' + h) (q' + q) w hw ≪≫ e'.symm ≪≫ (belowArrowIso _ h q).symm ≪≫
    whiskerLeftIso _ (stageShiftIso h' q' w hw).symm⟩

/-- **Degrees added to the lowest stage** of a tower are shifted straight strands below it. -/
def headIso (h q : ℤ) (x : TowerStage) (R : List TowerStage) (hS : towerAfter n (x :: R) = b) :
    towerArrow k n (x.addShift h q :: R) ((towerAfter_addShift n h q x R).trans hS) ≅
      strandsArrow k n h q ≫ towerArrow k n (x :: R) hS :=
  consIso (x.addShift h q) R rfl ((towerAfter_stage_cons n x R).symm.trans hS) _ ≪≫
    whiskerRightIso (nonempty_addShift_iso k h q x rfl).some _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (consIso x R rfl ((towerAfter_stage_cons n x R).symm.trans hS) hS).symm

/-- It passes the splitting of a tower in two parts. -/
theorem headIso_joinIso (h q : ℤ) (x : TowerStage) (S U : List TowerStage)
    (hS : towerAfter n (x :: S) = m) (hU : towerAfter m U = b)
    (hSU : towerAfter n (x :: (S ++ U)) = b) :
    (headIso (k := k) h q x (S ++ U) hSU).hom ≫
        strandsArrow k n h q ◁ (joinIso (x :: S) U hS hU hSU).hom =
      (joinIso (x.addShift h q :: S) U ((towerAfter_addShift n h q x S).trans hS) hU
          ((towerAfter_addShift n h q x _).trans hSU)).hom ≫
        (headIso h q x S hS).hom ▷ towerArrow k m U hU ≫ (α_ _ _ _).hom :=
  splitBelow_join _ _ _ _ _ _

/-- The tower `S₁` is `S` with `h` and `q` added to the degrees of its lowest stage. -/
def IsHeadShift (h q : ℤ) (S S₁ : List TowerStage) : Prop :=
  S ≠ [] ∧ S₁ = S.modifyHead (.addShift h q)

/-- It has as many strands above. -/
theorem IsHeadShift.towerAfter_eq {h q : ℤ} : ∀ {S S₁ : List TowerStage}, IsHeadShift h q S S₁ →
    towerAfter n S₁ = towerAfter n S
  | [], _, H => absurd rfl H.1
  | x :: R, _, H => by
    rw [H.2]
    exact towerAfter_addShift n h q x R

/-- More degrees on the lowest stage are shifted straight strands below the tower. -/
def headArrowIso {h q : ℤ} : ∀ {S S₁ : List TowerStage} (_ : IsHeadShift h q S S₁)
    (hS : towerAfter n S = b) (hS₁ : towerAfter n S₁ = b),
    towerArrow k n S₁ hS₁ ≅ strandsArrow k n h q ≫ towerArrow k n S hS
  | [], _, H, _, _ => absurd rfl H.1
  | x :: R, _, H, hS, hS₁ => eqToIso (towerArrow_congr H.2 hS₁ _) ≪≫ headIso h q x R hS

variable {h q : ℤ} {S S' S'' S₁ S₁' S₁'' : List TowerStage} (H : IsHeadShift h q S S₁)
  (H' : IsHeadShift h q S' S₁') (H'' : IsHeadShift h q S'' S₁'') {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b} {hS'' : towerAfter n S'' = b} {hS₁ : towerAfter n S₁ = b}
  {hS₁' : towerAfter n S₁' = b} {hS₁'' : towerAfter n S₁'' = b}

/-- **Maps of towers are those of the towers with more degrees** on their lowest stages. -/
def headHom : (towerArrow k n S hS ⟶ towerArrow k n S' hS') ≃
    (towerArrow k n S₁ hS₁ ⟶ towerArrow k n S₁' hS₁') :=
  (Equiv.ofBijective _ (bijective_strands_whiskerLeft h q (towerArrow k n S hS)
    (towerArrow k n S' hS'))).trans
      ((headArrowIso H hS hS₁).symm.homCongr (headArrowIso H' hS' hS₁').symm)

/-- The map of the towers with more degrees. -/
theorem headHom_apply (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') :
    headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') f = (headArrowIso H hS hS₁).hom ≫
      strandsArrow k n h q ◁ f ≫ (headArrowIso H' hS' hS₁').inv :=
  rfl

/-- The identity. -/
theorem headHom_id : headHom H H (hS₁ := hS₁) (hS₁' := hS₁) (𝟙 (towerArrow k n S hS)) = 𝟙 _ := by
  simp [headHom_apply]

/-- Composites. -/
theorem headHom_comp (f : towerArrow k n S hS ⟶ towerArrow k n S' hS')
    (g : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS'') :
    headHom H H'' (hS₁ := hS₁) (hS₁' := hS₁'') (f ≫ g) =
      headHom H H' (hS₁' := hS₁') f ≫ headHom H' H'' g := by
  simp [headHom_apply]

/-- Isomorphisms. -/
def headHomIso (e : towerObj k n S hS ≅ towerObj k n S' hS') :
    towerObj k n S₁ hS₁ ≅ towerObj k n S₁' hS₁' where
  hom := headHom H H' e.hom
  inv := headHom H' H e.inv
  hom_inv_id := (headHom_comp H H' H e.hom e.inv).symm.trans
    ((congrArg (headHom H H) e.hom_inv_id).trans (headHom_id H))
  inv_hom_id := (headHom_comp H' H H' e.inv e.hom).symm.trans
    ((congrArg (headHom H' H') e.inv_hom_id).trans (headHom_id H'))

/-- Multiples. -/
theorem headHom_smul (s : k) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') :
    headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') (s • f) = s • headHom H H' f := by
  simp [headHom_apply, TangleBicat.whiskerLeft_smul]

/-- The map of towers given by their lowest stage and the others. -/
theorem headHom_cons {x x' : TowerStage} {R R' : List TowerStage} {hR : towerAfter n (x :: R) = b}
    {hR' : towerAfter n (x' :: R') = b} {H : IsHeadShift h q (x :: R) (x.addShift h q :: R)}
    {H' : IsHeadShift h q (x' :: R') (x'.addShift h q :: R')}
    (f : towerArrow k n (x :: R) hR ⟶ towerArrow k n (x' :: R') hR') :
    headHom H H' (hS₁ := (towerAfter_addShift n h q x R).trans hR)
        (hS₁' := (towerAfter_addShift n h q x' R').trans hR') f =
      (headIso h q x R hR).hom ≫ strandsArrow k n h q ◁ f ≫ (headIso h q x' R' hR').inv :=
  congrArg₂ (fun a b => a ≫ strandsArrow k n h q ◁ f ≫ b) (Category.id_comp _)
    (Category.comp_id _)

section Lift

variable {pos : ℕ} {B B' B₁ B₁' : List TowerStage} {hB : towerAfter m B = c}
  {hB' : towerAfter m B' = c} {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **A lift above the lowest stage** does not see its degrees. -/
theorem IsLift.headHom (hl : IsLift pos g f) (hpos : 0 < pos) :
    IsLift pos g (FoamCat.headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') f) := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, rfl, rfl⟩ := hl
  obtain ⟨x, pre, rfl⟩ := List.exists_cons_of_length_pos hpos
  obtain ⟨-, rfl⟩ := id H
  obtain ⟨-, rfl⟩ := id H'
  refine ⟨x.addShift h q :: pre, post, (towerAfter_addShift n h q x pre).trans hpre, hpost, rfl,
    rfl, rfl, ?_⟩
  refine (headHom_cons _).trans ?_
  simp only [windowMap, extendBelow]
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg (fun f => _ ≫ strandsArrow k n h q ◁ f ≫ _)
    ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  exact splitBelow_whiskerLeft _ _ _ _ _ _ _ _
    (headIso_joinIso (k := k) h q x pre (B ++ post) hpre (towerAfter_window hB hpost)
      (towerAfter_cut hpre hB hpost))
    (headIso_joinIso (k := k) h q x pre (B' ++ post) hpre (towerAfter_window hB' hpost)
      (towerAfter_cut hpre hB' hpost))

/-- **A lift at the lowest stages** sees the degrees. -/
theorem IsLift.headHom_zero (hl : IsLift 0 g f) (K : IsHeadShift h q B B₁)
    (K' : IsHeadShift h q B' B₁') :
    IsLift 0 (FoamCat.headHom K K' (hS₁ := K.towerAfter_eq.trans hB)
      (hS₁' := K'.towerAfter_eq.trans hB') g)
        (FoamCat.headHom H H' (hS₁ := hS₁) (hS₁' := hS₁') f) := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := hl
  obtain rfl := List.eq_nil_of_length_eq_zero hl
  have e : n = m := hpre
  subst e
  obtain ⟨x, B, rfl⟩ := List.exists_cons_of_ne_nil K.1
  obtain ⟨x', B', rfl⟩ := List.exists_cons_of_ne_nil K'.1
  obtain ⟨-, rfl⟩ := id H
  obtain ⟨-, rfl⟩ := id H'
  obtain ⟨-, rfl⟩ := id K
  obtain ⟨-, rfl⟩ := id K'
  refine ⟨[], post, hpre, hpost, rfl, rfl, rfl, ?_⟩
  have key : ∀ {C C' : List TowerStage} (hC : towerAfter n C = c) (hC' : towerAfter n C' = c)
      (G : towerArrow k n C hC ⟶ towerArrow k n C' hC'),
      windowMap [] post hpre hpost G = extendAbove post hC hC' hpost (towerAfter_window hC hpost)
        (towerAfter_window hC' hpost) G := fun _ _ _ => extendBelow_nil _ _ _ _ _ _
  rw [key, key]
  refine (headHom_cons _).trans ?_
  simp only [extendAbove]
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg (fun f => _ ≫ strandsArrow k n h q ◁ f ≫ _)
    ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  refine (splitBelow_whiskerRight _ _ _ _ _ _ _ _ _
    (headIso_joinIso (k := k) h q x B post hB hpost (towerAfter_window hB hpost))
    (headIso_joinIso (k := k) h q x' B' post hB' hpost (towerAfter_window hB' hpost))).trans ?_
  exact congrArg (fun G => _ ≫ G ▷ _ ≫ _) (headHom_cons g).symm

end Lift

end FoamCat

end
