/-
Towers as composites in the bicategory of complexes of tangles, and maps of their blocks.
-/
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategory
import Canon.Lemmas.FoamCategories.Kirby.TowerWhisker
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Maps of blocks of towers

The complex of a tower is the composite of its stages in the bicategory of complexes of tangles.
A map of a block of consecutive stages is extended to the tower by whiskering with the stages
below and above, read through the canonical isomorphisms between a tower and the composite of two
parts.  So extension is functorial and linear, extending twice is extending once, and maps of
disjoint blocks commute.

## Main definitions

* `FoamCat.towerArrow`: the arrow of a tower.
* `FoamCat.joinIso`: a tower as the composite of two parts.
* `FoamCat.extendBelow`, `FoamCat.extendAbove`: a map of a block, extended by the stages below
  and above it.

## Main results

* `FoamCat.joinIso_assoc`: coherence of splitting a tower in three.
* `FoamCat.extendAbove_comm`: maps of disjoint blocks commute.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

variable (k) in
/-- A tower with `b` strands above, as an arrow between numbers of points. -/
def towerArrow (n : ℕ) {b : ℕ} (S : List TowerStage) (h : towerAfter n S = b) :
    (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩ :=
  castTop h (towerComplex k n S)

/-- The strands above a tower with one more stage at the bottom, for any upper part. -/
theorem towerAfter_stage_cons (n : ℕ) (s : TowerStage) : ∀ S : List TowerStage,
    towerAfter n (s :: S) = towerAfter (towerAfter n [s]) S
  | [] => rfl
  | _ :: _ => rfl

/-- Equal towers give equal arrows. -/
theorem towerArrow_congr {n b : ℕ} {S S' : List TowerStage} (e : S = S')
    (h : towerAfter n S = b) (h' : towerAfter n S' = b) :
    towerArrow k n S h = towerArrow k n S' h' := by
  subst e
  rfl

/-- A tower with one more stage at the bottom is that stage followed by the rest. -/
def consIso {n m c : ℕ} (s : TowerStage) : ∀ (S : List TowerStage) (hs : towerAfter n [s] = m)
    (hS : towerAfter m S = c) (h : towerAfter n (s :: S) = c),
    towerArrow k n (s :: S) h ≅ towerArrow k n [s] hs ≫ towerArrow k m S hS
  | [], hs, hS, _ => by
    subst hs hS
    exact (ρ_ _).symm
  | _ :: _, hs, hS, _ => by
    subst hs hS
    exact Iso.refl _

/-- **A tower is the composite of its two parts.** -/
def joinIso : ∀ {n m c : ℕ} (S U : List TowerStage) (hS : towerAfter n S = m)
    (hU : towerAfter m U = c) (h : towerAfter n (S ++ U) = c),
    towerArrow k n (S ++ U) h ≅ towerArrow k n S hS ≫ towerArrow k m U hU
  | _, _, _, [], U, hS, hU, h => by
    subst hS
    exact (λ_ _).symm
  | n, _, _, s :: S, U, hS, hU, h =>
    consIso s (S ++ U) rfl ((towerAfter_stage_cons n s _).symm.trans h) h ≪≫
      whiskerLeftIso _ (joinIso S U ((towerAfter_stage_cons n s _).symm.trans hS) hU _) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (consIso s S rfl ((towerAfter_stage_cons n s _).symm.trans hS) hS).symm _

/-- Renaming a tower passes the splitting off of its lowest stage. -/
theorem consIso_congr {n m c : ℕ} (s : TowerStage) {S S' : List TowerStage} (e : S = S')
    (hs : towerAfter n [s] = m) (hS : towerAfter m S = c) (hS' : towerAfter m S' = c)
    (h : towerAfter n (s :: S) = c) (h' : towerAfter n (s :: S') = c) :
    eqToHom (towerArrow_congr (congrArg (s :: ·) e) h h') ≫ (consIso (k := k) s S' hs hS' h').hom =
      (consIso s S hs hS h).hom ≫
        towerArrow k n [s] hs ◁ eqToHom (towerArrow_congr e hS hS') := by
  subst e
  simp

/-- **Splitting in three**: both orders agree. -/
theorem joinIso_assoc : ∀ {n m p c q : ℕ} (S U V : List TowerStage) (hS : towerAfter n S = m)
    (hU : towerAfter m U = p) (hV : towerAfter p V = c) (hSU : towerAfter n (S ++ U) = p)
    (hUV : towerAfter m (U ++ V) = c) (h : towerAfter n (S ++ U ++ V) = c)
    (h' : towerAfter n (S ++ (U ++ V)) = c) (_ : q = c),
    eqToHom (towerArrow_congr (List.append_assoc S U V) h h') ≫
        (joinIso (k := k) S (U ++ V) hS hUV h').hom ≫
        towerArrow k n S hS ◁ (joinIso U V hU hV hUV).hom =
      (joinIso (S ++ U) V hSU hV h).hom ≫ (joinIso S U hS hU hSU).hom ▷ towerArrow k p V hV ≫
        (α_ _ _ _).hom
  | _, _, _, _, _, [], U, V, hS, hU, hV, hSU, hUV, h, h', _ => by
    subst hS
    simp only [joinIso, Iso.symm_hom]
    erw [eqToHom_refl]
    bicategory
  | n, m, p, c, _, s :: S, U, V, hS, hU, hV, hSU, hUV, h, h', e => by
    have hS' := (towerAfter_stage_cons n s S).symm.trans hS
    have hSU' := (towerAfter_stage_cons n s (S ++ U)).symm.trans hSU
    have hh := (towerAfter_stage_cons n s (S ++ U ++ V)).symm.trans h
    have hh' := (towerAfter_stage_cons n s (S ++ (U ++ V))).symm.trans h'
    have ih := joinIso_assoc (q := c) S U V hS' hU hV hSU' hUV hh hh' rfl
    simp only [joinIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      List.cons_append, Category.assoc]
    erw [reassoc_of% (consIso_congr (k := k) s (List.append_assoc S U V) rfl hh hh' h h')]
    simp only [← whiskerLeft_comp_assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
    simp only [← whiskerLeft_comp_assoc, Category.assoc]
    rw [ih]
    simp

section Extend

variable {n m p c : ℕ} (pre : List TowerStage) {B B' B'' : List TowerStage}
  (post : List TowerStage) (hpre : towerAfter n pre = m)

/-- A map of an upper part, extended by the identity on the stages below. -/
def extendBelow (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (h : towerAfter n (pre ++ B) = c) (h' : towerAfter n (pre ++ B') = c)
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    towerArrow k n (pre ++ B) h ⟶ towerArrow k n (pre ++ B') h' :=
  (joinIso pre B hpre hB h).hom ≫ towerArrow k n pre hpre ◁ g ≫
    (joinIso pre B' hpre hB' h').inv

/-- A map of a lower part, extended by the identity on the stages above. -/
def extendAbove {b : ℕ} (hB : towerAfter m B = b) (hB' : towerAfter m B' = b)
    (hpost : towerAfter b post = c) (h : towerAfter m (B ++ post) = c)
    (h' : towerAfter m (B' ++ post) = c)
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    towerArrow k m (B ++ post) h ⟶ towerArrow k m (B' ++ post) h' :=
  (joinIso B post hB hpost h).hom ≫ g ▷ towerArrow k b post hpost ≫
    (joinIso B' post hB' hpost h').inv

/-- Extending below respects composition. -/
@[reassoc]
theorem extendBelow_comp (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (hB'' : towerAfter m B'' = c) (h : towerAfter n (pre ++ B) = c)
    (h' : towerAfter n (pre ++ B') = c) (h'' : towerAfter n (pre ++ B'') = c)
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB')
    (g' : towerArrow k m B' hB' ⟶ towerArrow k m B'' hB'') :
    extendBelow pre hpre hB hB' h h' g ≫ extendBelow pre hpre hB' hB'' h' h'' g' =
      extendBelow pre hpre hB hB'' h h'' (g ≫ g') := by
  simp [extendBelow]

/-- Extending below respects identities. -/
theorem extendBelow_id (hB : towerAfter m B = c) (h : towerAfter n (pre ++ B) = c) :
    extendBelow pre hpre hB hB h h (𝟙 (towerArrow k m B hB)) = 𝟙 _ := by
  simp [extendBelow]

/-- Extending above respects composition. -/
@[reassoc]
theorem extendAbove_comp {b : ℕ} (hB : towerAfter m B = b) (hB' : towerAfter m B' = b)
    (hB'' : towerAfter m B'' = b) (hpost : towerAfter b post = c)
    (h : towerAfter m (B ++ post) = c) (h' : towerAfter m (B' ++ post) = c)
    (h'' : towerAfter m (B'' ++ post) = c)
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB')
    (g' : towerArrow k m B' hB' ⟶ towerArrow k m B'' hB'') :
    extendAbove post hB hB' hpost h h' g ≫ extendAbove post hB' hB'' hpost h' h'' g' =
      extendAbove post hB hB'' hpost h h'' (g ≫ g') := by
  simp [extendAbove]

/-- Extending above respects identities. -/
theorem extendAbove_id {b : ℕ} (hB : towerAfter m B = b) (hpost : towerAfter b post = c)
    (h : towerAfter m (B ++ post) = c) :
    extendAbove post hB hB hpost h h (𝟙 (towerArrow k m B hB)) = 𝟙 _ := by
  simp [extendAbove]

end Extend

/-- **Maps of a lower and of an upper part commute.** -/
theorem extendAbove_comm {n b c : ℕ} {S S' U U' : List TowerStage} (hS : towerAfter n S = b)
    (hS' : towerAfter n S' = b) (hU : towerAfter b U = c) (hU' : towerAfter b U' = c)
    (h : towerAfter n (S ++ U) = c) (h₁ : towerAfter n (S' ++ U) = c)
    (h₂ : towerAfter n (S ++ U') = c) (h₃ : towerAfter n (S' ++ U') = c)
    (f : towerArrow k n S hS ⟶ towerArrow k n S' hS')
    (g : towerArrow k b U hU ⟶ towerArrow k b U' hU') :
    extendAbove U hS hS' hU h h₁ f ≫ extendBelow S' hS' hU hU' h₁ h₃ g =
      extendBelow S hS hU hU' h h₂ g ≫ extendAbove U' hS hS' hU' h₂ h₃ f := by
  simp [extendAbove, extendBelow, whisker_exchange_assoc]

/-- Extending below twice is extending once. -/
theorem extendBelow_extendBelow {n m p c : ℕ} (pre pre' : List TowerStage) {B B' : List TowerStage}
    (hpre : towerAfter n pre = m) (hpre' : towerAfter m pre' = p) (hB : towerAfter p B = c)
    (hB' : towerAfter p B' = c) (hpp : towerAfter n (pre ++ pre') = p)
    (hi : towerAfter m (pre' ++ B) = c) (hi' : towerAfter m (pre' ++ B') = c)
    (h : towerAfter n (pre ++ (pre' ++ B)) = c) (h' : towerAfter n (pre ++ (pre' ++ B')) = c)
    (q : towerAfter n (pre ++ pre' ++ B) = c) (q' : towerAfter n (pre ++ pre' ++ B') = c)
    (g : towerArrow k p B hB ⟶ towerArrow k p B' hB') :
    eqToHom (towerArrow_congr (List.append_assoc pre pre' B) q h) ≫
        extendBelow pre hpre hi hi' h h' (extendBelow pre' hpre' hB hB' hi hi' g) =
      extendBelow (pre ++ pre') hpp hB hB' q q' g ≫
        eqToHom (towerArrow_congr (List.append_assoc pre pre' B') q' h') := by
  have e := joinIso_assoc (k := k) (q := c) pre pre' B hpre hpre' hB hpp hi q h rfl
  have e' := joinIso_assoc (k := k) (q := c) pre pre' B' hpre hpre' hB' hpp hi' q' h' rfl
  simp only [extendBelow, Category.assoc, whiskerLeft_comp]
  rw [reassoc_of% e]
  rw [← cancel_mono ((joinIso pre (pre' ++ B') hpre hi' h').hom ≫
    towerArrow k n pre hpre ◁ (joinIso pre' B' hpre' hB' hi').hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
    Category.comp_id, e']
  simp [whisker_exchange_assoc]

/-- Extending above twice is extending once. -/
theorem extendAbove_extendAbove {n b p c : ℕ} (post post' : List TowerStage)
    {B B' : List TowerStage} (hB : towerAfter n B = b) (hB' : towerAfter n B' = b)
    (hpost : towerAfter b post = p) (hpost' : towerAfter p post' = c)
    (hpp : towerAfter b (post ++ post') = c)
    (hi : towerAfter n (B ++ post) = p) (hi' : towerAfter n (B' ++ post) = p)
    (h : towerAfter n (B ++ post ++ post') = c) (h' : towerAfter n (B' ++ post ++ post') = c)
    (q : towerAfter n (B ++ (post ++ post')) = c) (q' : towerAfter n (B' ++ (post ++ post')) = c)
    (g : towerArrow k n B hB ⟶ towerArrow k n B' hB') :
    extendAbove post' hi hi' hpost' h h' (extendAbove post hB hB' hpost hi hi' g) ≫
        eqToHom (towerArrow_congr (List.append_assoc B' post post') h' q') =
      eqToHom (towerArrow_congr (List.append_assoc B post post') h q) ≫
        extendAbove (post ++ post') hB hB' hpp q q' g := by
  have e := joinIso_assoc (k := k) (q := c) B post post' hB hpost hpost' hi hpp h q rfl
  have e' := joinIso_assoc (k := k) (q := c) B' post post' hB' hpost hpost' hi' hpp h' q' rfl
  simp only [extendAbove, Category.assoc, comp_whiskerRight]
  rw [← cancel_mono ((joinIso B' (post ++ post') hB' hpp q').hom ≫
    towerArrow k n B' hB' ◁ (joinIso post post' hpost hpost' hpp).hom)]
  simp [e', ← whisker_exchange, reassoc_of% e]

end FoamCat

end
