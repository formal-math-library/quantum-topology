/-
Shifted straight strands hop over the stages of a tower.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Straight strands hop over stages

A stage of straight strands, moved in the two degrees, changes places with the stage above it,
naturally in the maps of that stage.  One change after the other takes it over any number of
stages; over two groups of stages this is passing the lower group and then the upper one.  Putting
such a stage below is bijective on maps, so what happens above it is read off the whole.

## Main definitions

* `FoamCat.straightSwapIso`: straight strands change places with one stage.
* `FoamCat.hopIso`: they pass any number of stages.

## Main results

* `FoamCat.IsLift.trans`: lifts of lifts.
* `FoamCat.extendBelow_straight_bijective`: putting straight strands below.
* `FoamCat.straightSwapIso_naturality`: one stage passes naturally.
* `FoamCat.exists_hopIso_append`: passing two groups of stages.
* `FoamCat.hopIso_eqUpToUnit`: a map that spans the maps of some stages passes up to a unit.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m c b pos q : ℕ}

/-- **The lift of a lift.** -/
theorem IsLift.trans {n' e : ℕ} {B B' W W' S S' : List TowerStage} {hB : towerAfter m B = c}
    {hB' : towerAfter m B' = c} {hW : towerAfter n' W = e} {hW' : towerAfter n' W' = e}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {w : towerArrow k n' W hW ⟶ towerArrow k n' W' hW'}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsLift pos w f) (h' : IsLift q g w) :
    IsLift (pos + q) g f := by
  obtain ⟨pre, post, hpre, hpost, eW, eW', rfl, hw⟩ := h'
  exact (h.of_extendBelow hpre eW eW' hw).of_extendAbove hpost rfl rfl (by simp)

variable (k) in
/-- Straight strands moved by the two degrees, as a stage. -/
abbrev straightStage (h s : ℤ) : TowerStage := (h, s, [])

/-- **Putting shifted straight strands below is bijective.** -/
theorem extendBelow_straight_bijective (h s : ℤ) {B B' : List TowerStage}
    (hn : towerAfter n [straightStage h s] = n) (hB : towerAfter n B = c)
      (hB' : towerAfter n B' = c)
    (hS : towerAfter n (straightStage h s :: B) = c)
    (hS' : towerAfter n (straightStage h s :: B') = c) :
    Function.Bijective fun g : towerArrow k n B hB ⟶ towerArrow k n B' hB' =>
      extendBelow [straightStage h s] hn hB hB' hS hS' g := by
  have hb : Function.Bijective fun η : towerArrow k n B hB ⟶ towerArrow k n B' hB' =>
      towerArrow k n [straightStage h s] hn ◁ η :=
    bijective_strands_whiskerLeft h s _ _
  exact ((joinIso [straightStage h s] B hn hB hS).symm.homCongr
    (joinIso [straightStage h s] B' hn hB' hS').symm).bijective.comp hb

/-- Straight strands pass a complex, as arrows. -/
def passArrowIso (A : (⟨n⟩ : TangleBicat k) ⟶ ⟨m⟩) (h s : ℤ) :
    strandsArrow k n h s ≫ A ≅ A ≫ strandsArrow k m h s :=
  tangleKomIso (toHtpy.mapIso (passShiftIso A h s))

/-- They do so naturally. -/
theorem passArrowIso_naturality {A A' : (⟨n⟩ : TangleBicat k) ⟶ ⟨m⟩} (g : A ⟶ A') (h s : ℤ) :
    strandsArrow k n h s ◁ g ≫ (passArrowIso A' h s).hom =
      (passArrowIso A h s).hom ≫ g ▷ strandsArrow k m h s :=
  map_passShiftIso_naturality A h s g

/-- The strands above straight strands and a stage. -/
theorem towerAfter_swap {X : TowerStage} (hX : towerAfter n [X] = m) (h s : ℤ) :
    towerAfter n [straightStage h s, X] = m ∧ towerAfter n [X, straightStage h s] = m :=
  ⟨hX, hX⟩

/-- **Straight strands change places with one stage.** -/
def straightSwapIso {X : TowerStage} (hX : towerAfter n [X] = m) (h s : ℤ) :
    towerArrow k n [straightStage h s, X] (towerAfter_swap hX h s).1 ≅
      towerArrow k n [X, straightStage h s] (towerAfter_swap hX h s).2 :=
  consIso (straightStage h s) [X] rfl hX _ ≪≫ passArrowIso (towerArrow k n [X] hX) h s ≪≫
    (consIso X [straightStage h s] hX (rfl : towerAfter m [straightStage h s] = m) _).symm

/-- A square between three isomorphisms in a row. -/
theorem straightSwap_square {C : Type*} [Category C] {A A' B B' D D' E E' : C} (a : A ≅ B) (a' : A' ≅ B')
    (b : B ≅ D) (b' : B' ≅ D') (e : E ≅ D) (e' : E' ≅ D') {x : B ⟶ B'} {y : D ⟶ D'}
    (h : x ≫ b'.hom = b.hom ≫ y) :
    (a.hom ≫ x ≫ a'.inv) ≫ (a' ≪≫ b' ≪≫ e'.symm).hom =
      (a ≪≫ b ≪≫ e.symm).hom ≫ e.hom ≫ y ≫ e'.inv := by
  simp [reassoc_of% h]

/-- **A stage passes naturally.** -/
theorem straightSwapIso_naturality {X X' : TowerStage} (hX : towerAfter n [X] = m)
    (hX' : towerAfter n [X'] = m) (h s : ℤ) (g : towerArrow k n [X] hX ⟶ towerArrow k n [X'] hX') :
    extendBelow [straightStage h s] (rfl : towerAfter n [straightStage h s] = n) hX hX'
        (towerAfter_swap hX h s).1 (towerAfter_swap hX' h s).1 g ≫
        (straightSwapIso hX' h s).hom =
      (straightSwapIso hX h s).hom ≫ extendAbove [straightStage h s] hX hX'
        (rfl : towerAfter m [straightStage h s] = m) (towerAfter_swap hX h s).2
        (towerAfter_swap hX' h s).2 g := by
  simp only [extendAbove, extendBelow]
  erw [joinIso_single, joinIso_single, joinIso_single, joinIso_single]
  exact straightSwap_square _ _ _ _ _ _ (passArrowIso_naturality (k := k) g h s)

/-- The strands at the two ends of a passage. -/
theorem towerAfter_hop (pre : List TowerStage) (h s : ℤ) (hpre : towerAfter n pre = m) :
    towerAfter n (straightStage h s :: pre) = m ∧
      towerAfter n (pre ++ [straightStage h s]) = m := by
  refine ⟨?_, by rw [towerAfter_append, hpre]; rfl⟩
  rw [towerAfter_stage_cons]
  exact hpre

/-- A unit put above two arrows. -/
theorem unit_above {x y z : TangleBicat k} (f : x ⟶ y) {g g' : y ⟶ z} {W W' : x ⟶ z}
    (i : W ≅ f ≫ g) (i' : W' ≅ f ≫ g') (e : W = W') (e' : g = g')
    (hi : eqToHom e ≫ i'.hom = i.hom ≫ f ◁ eqToHom e') :
    i.hom ≫ f ◁ (eqToHom e' ≫ (ρ_ g').inv) ≫ (α_ f g' (𝟙 z)).inv ≫ i'.inv ▷ 𝟙 z =
      eqToHom e ≫ (ρ_ W').inv := by
  subst e e'
  obtain rfl : i' = i := Iso.ext (by simpa using hi)
  simp

/-- Splitting off the empty tower above. -/
theorem joinIso_nil_right : ∀ {n m : ℕ} (S : List TowerStage) (hS : towerAfter n S = m)
    (hU : towerAfter m [] = m) (h : towerAfter n (S ++ []) = m),
    joinIso (k := k) S [] hS hU h =
      eqToIso (towerArrow_congr S.append_nil h hS) ≪≫ (ρ_ (towerArrow k n S hS)).symm
  | n, m, [], hS, hU, h => by
    subst hS
    ext
    simp only [joinIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp, Iso.symm_hom]
    exact congrArg Iso.inv (Iso.ext unitors_equal)
  | n, m, x :: S, hS, hU, h => by
    have hm := (towerAfter_stage_cons n x S).symm.trans hS
    ext
    erw [joinIso.eq_def]
    simp only [joinIso_nil_right S hm hU]
    exact unit_above _ _ _ _ _ (consIso_congr (k := k) x S.append_nil rfl _ hm h hS)

/-- Conjugation of a whiskering by units. -/
theorem unitor_conj {x y : TangleBicat k} {f f' W W' : x ⟶ y} (e : W = f) (e' : W' = f')
    (g : f ⟶ f') :
    (eqToIso e ≪≫ (ρ_ f).symm).hom ≫ g ▷ 𝟙 y ≫ (eqToIso e' ≪≫ (ρ_ f').symm).inv =
      eqToHom e ≫ g ≫ eqToHom e'.symm := by
  subst e e'
  simp

/-- Nothing is extended above. -/
theorem extendAbove_nil_right {B B' : List TowerStage} (hB : towerAfter n B = m)
    (hB' : towerAfter n B' = m) (hU : towerAfter m [] = m) (h : towerAfter n (B ++ []) = m)
    (h' : towerAfter n (B' ++ []) = m) (g : towerArrow k n B hB ⟶ towerArrow k n B' hB') :
    extendAbove [] hB hB' hU h h' g = eqToHom (towerArrow_congr B.append_nil h hB) ≫ g ≫
      eqToHom (towerArrow_congr B'.append_nil.symm hB' h') := by
  rw [extendAbove, joinIso_nil_right, joinIso_nil_right]
  exact unitor_conj _ _ g

/-- An isomorphism of a window, lifted. -/
@[simps hom]
def windowIso {B B' : List TowerStage} {hB : towerAfter m B = c} {hB' : towerAfter m B' = c}
    (pre post : List TowerStage) (hpre : towerAfter n pre = m) (hpost : towerAfter c post = b)
    (i : towerArrow k m B hB ≅ towerArrow k m B' hB') :
    towerArrow k n (pre ++ (B ++ post)) (towerAfter_cut hpre hB hpost) ≅
      towerArrow k n (pre ++ (B' ++ post)) (towerAfter_cut hpre hB' hpost) where
  hom := windowMap pre post hpre hpost i.hom
  inv := windowMap pre post hpre hpost i.inv
  hom_inv_id := by
    simp only [windowMap, extendBelow_comp, extendAbove_comp, i.hom_inv_id, extendAbove_id,
      extendBelow_id]
  inv_hom_id := by
    simp only [windowMap, extendBelow_comp, extendAbove_comp, i.inv_hom_id, extendAbove_id,
      extendBelow_id]

/-- **Straight strands pass some stages**, one after the other. -/
def hopIso : ∀ (n : ℕ) (pre : List TowerStage) {m : ℕ} (hpre : towerAfter n pre = m) (h s : ℤ),
    towerArrow k n (straightStage h s :: pre) (towerAfter_hop pre h s hpre).1 ≅
      towerArrow k n (pre ++ [straightStage h s]) (towerAfter_hop pre h s hpre).2
  | _, [], _, _, _, _ => eqToIso (towerArrow_congr rfl _ _)
  | n, X :: pre, _, hpre, h, s =>
    have hm := (towerAfter_stage_cons n X pre).symm.trans hpre
    eqToIso (towerArrow_congr (by simp) _
        (towerAfter_cut (pre := []) rfl (towerAfter_swap rfl h s).1 hm)) ≪≫
      windowIso [] pre rfl hm (straightSwapIso (k := k) rfl h s) ≪≫
      eqToIso (towerArrow_congr (by simp) _ (towerAfter_cut (pre := [X]) rfl
        (towerAfter_hop pre h s hm).1 (rfl : towerAfter _ [] = _))) ≪≫
      windowIso [X] [] rfl rfl (hopIso _ pre hm h s) ≪≫
      eqToIso (towerArrow_congr (by simp) _ (towerAfter_hop (X :: pre) h s hpre).2)

/-- A passage is the swap with the lowest stage and the passage of the others. -/
theorem exists_hopIso_cons {pre : List TowerStage} (X : TowerStage) {l : ℕ}
    (hX : towerAfter n [X] = l) (hl : towerAfter l pre = m) (hpre : towerAfter n (X :: pre) = m)
    (h s : ℤ) (hM : towerAfter n (X :: straightStage h s :: pre) = m) :
    ∃ (f : towerArrow k n (straightStage h s :: X :: pre) (towerAfter_hop (X :: pre) h s hpre).1 ⟶
        towerArrow k n (X :: straightStage h s :: pre) hM)
      (f' : towerArrow k n (X :: straightStage h s :: pre) hM ⟶
        towerArrow k n (X :: pre ++ [straightStage h s]) (towerAfter_hop (X :: pre) h s hpre).2),
      IsLift 0 (straightSwapIso hX h s).hom f ∧ IsLift 1 (hopIso l pre hl h s).hom f' ∧
        (hopIso n (X :: pre) hpre h s).hom = f ≫ f' := by
  subst hX
  refine ⟨eqToHom (towerArrow_congr (by simp) _ (towerAfter_cut (pre := []) rfl
        (towerAfter_swap rfl h s).1 hl)) ≫
      windowMap [] pre rfl hl (straightSwapIso rfl h s).hom ≫
      eqToHom (towerArrow_congr (by simp) _ hM),
    eqToHom (towerArrow_congr (by simp) hM (towerAfter_cut (pre := [X]) rfl
        (towerAfter_hop pre h s hl).1 (rfl : towerAfter m [] = m))) ≫
      windowMap [X] [] rfl rfl (hopIso _ pre hl h s).hom ≫
      eqToHom (towerArrow_congr (by simp) _ (towerAfter_hop (X :: pre) h s hpre).2),
    ⟨[], pre, rfl, hl, by simp, by simp, rfl, rfl⟩,
    ⟨[X], [], rfl, rfl, by simp, by simp, rfl, rfl⟩, ?_⟩
  rw [hopIso]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  simp only [eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
  rfl

/-- **Passing two groups of stages** is passing the lower and then the upper one. -/
theorem exists_hopIso_append : ∀ {A : List TowerStage} {n l : ℕ} {B : List TowerStage}
    (hA : towerAfter n A = l) (hB : towerAfter l B = m) (hAB : towerAfter n (A ++ B) = m)
    (h s : ℤ) (hM : towerAfter n (A ++ straightStage h s :: B) = m),
    ∃ (f : towerArrow k n (straightStage h s :: (A ++ B)) (towerAfter_hop (A ++ B) h s hAB).1 ⟶
        towerArrow k n (A ++ straightStage h s :: B) hM)
      (g : towerArrow k n (A ++ straightStage h s :: B) hM ⟶
        towerArrow k n (A ++ B ++ [straightStage h s]) (towerAfter_hop (A ++ B) h s hAB).2),
      IsLift 0 (hopIso n A hA h s).hom f ∧ IsLift A.length (hopIso l B hB h s).hom g ∧
        (hopIso n (A ++ B) hAB h s).hom = f ≫ g
  | [], n, l, B, hA, hB, hAB, h, s, hM => by
    subst hA
    obtain ⟨g, hg⟩ := exists_isLift (hopIso (k := k) n B hB h s).hom
      (S := straightStage h s :: B) (S' := B ++ [straightStage h s]) (hS := hM)
      (hS' := (towerAfter_hop B h s hB).2) (pre := []) (post := []) (by simp) (by simp) rfl rfl
    refine ⟨𝟙 _, g, ?_, hg, ?_⟩
    · have := IsLift.id_lift (k := k) (B := [straightStage h s]) (S := straightStage h s :: B)
        (hB := (towerAfter_hop [] h s (rfl : towerAfter n [] = n)).1) (hS := hM) (pre := [])
        (post := B) rfl rfl hB
      simpa [hopIso] using this
    · obtain ⟨pre, post, hpre, hpost, eS, eS', hl, rfl⟩ := hg
      obtain rfl : pre = [] := List.length_eq_zero_iff.1 hl
      obtain rfl : post = [] := by simpa using eS
      simp [windowMap, extendBelow_nil, extendAbove_nil_right]
  | X :: A, n, l, B, hA, hB, hAB, h, s, hM => by
    have hm : towerAfter (towerAfter n [X]) A = l := (towerAfter_stage_cons n X A).symm.trans hA
    have hmB : towerAfter (towerAfter n [X]) (A ++ B) = m := towerAfter_window hm hB
    have hM' : towerAfter (towerAfter n [X]) (A ++ straightStage h s :: B) = m := by
      rwa [List.cons_append, towerAfter_stage_cons] at hM
    obtain ⟨a, b, ha, hb, eab⟩ := exists_hopIso_append hm hB hmB h s hM'
    have hX₁ : towerAfter n (X :: straightStage h s :: (A ++ B)) = m := by
      rw [towerAfter_stage_cons]
      exact (towerAfter_hop _ h s hmB).1
    obtain ⟨f₁, f₂, hf₁, hf₂, ef⟩ :=
      exists_hopIso_cons (k := k) X rfl hmB hAB h s hX₁
    have hX₂ : towerAfter n (X :: straightStage h s :: A) = l := by
      rw [towerAfter_stage_cons]
      exact (towerAfter_hop _ h s hm).1
    obtain ⟨e₁, e₂, he₁, he₂, ee⟩ :=
      exists_hopIso_cons (k := k) X rfl hm hA h s hX₂
    obtain ⟨E₁, hE₁⟩ := exists_isLift e₁ (S := straightStage h s :: (X :: A ++ B))
      (S' := X :: straightStage h s :: (A ++ B)) (hS := (towerAfter_hop _ h s hAB).1) (hS' := hX₁)
      (pre := []) (post := B) (by simp) (by simp) rfl hB
    obtain ⟨E₂, hE₂⟩ := exists_isLift e₂ (S := X :: straightStage h s :: (A ++ B))
      (S' := X :: A ++ straightStage h s :: B) (hS := hX₁) (hS' := hM)
      (pre := []) (post := B) (by simp) (by simp) rfl hB
    obtain ⟨F₂, hF₂⟩ := exists_isLift b (S := X :: A ++ straightStage h s :: B)
      (S' := X :: A ++ B ++ [straightStage h s]) (hS := hM) (hS' := (towerAfter_hop _ h s hAB).2)
      (pre := [X]) (post := []) (by simp) (by simp) rfl rfl
    obtain ⟨A', hA'⟩ := exists_isLift a (S := X :: straightStage h s :: (A ++ B))
      (S' := X :: A ++ straightStage h s :: B) (hS := hX₁) (hS' := hM)
      (pre := [X]) (post := []) (by simp) (by simp) rfl rfl
    refine ⟨E₁ ≫ E₂, F₂, ee ▸ hE₁.comp hE₂, ?_, ?_⟩
    · have := hF₂.trans hb
      rwa [List.length_singleton, Nat.add_comm] at this
    · rw [eab] at hf₂
      have h₁ : f₁ = E₁ := hf₁.eq (hE₁.trans he₁)
      have h₂ : A' = E₂ := (hA'.trans ha).eq (hE₂.trans he₂)
      erw [ef]
      rw [h₁, hf₂.eq (hA'.comp hF₂), h₂]
      erw [Category.assoc]

/-- **Putting shifted straight strands above is bijective.** -/
theorem extendAbove_straight_bijective (h s : ℤ) {B B' : List TowerStage}
    (hc : towerAfter c [straightStage h s] = c) (hB : towerAfter n B = c)
    (hB' : towerAfter n B' = c) (hS : towerAfter n (B ++ [straightStage h s]) = c)
    (hS' : towerAfter n (B' ++ [straightStage h s]) = c) :
    Function.Bijective fun g : towerArrow k n B hB ⟶ towerArrow k n B' hB' =>
      extendAbove [straightStage h s] hB hB' hc hS hS' g := by
  have hb : Function.Bijective fun η : towerArrow k n B hB ⟶ towerArrow k n B' hB' =>
      η ▷ towerArrow k c [straightStage h s] hc :=
    bijective_strands_whiskerRight h s _ _
  exact ((joinIso B [straightStage h s] hB hc hS).symm.homCongr
    (joinIso B' [straightStage h s] hB' hc hS').symm).bijective.comp hb

/-- **A map of some stages passes straight strands up to a unit**, if it is not zero and the maps
between those stages are the multiples of one. -/
theorem hopIso_eqUpToUnit {k : Type} [Field k] {W W' : List TowerStage}
    (hW : towerAfter n W = m) (hW' : towerAfter n W' = m) (h s : ℤ)
    (hn : towerAfter n [straightStage h s] = n) (hm : towerAfter m [straightStage h s] = m)
    (hspan : ∃ D : towerArrow k n W hW ⟶ towerArrow k n W' hW', ∀ f, ∃ a : k, f = a • D)
    {g : towerArrow k n W hW ⟶ towerArrow k n W' hW'} (hg : g ≠ 0) :
    EqUpToUnit k ((hopIso n W hW h s).hom ≫ extendAbove [straightStage h s] hW hW' hm
        (towerAfter_hop W h s hW).2 (towerAfter_hop W' h s hW').2 g)
      (extendBelow [straightStage h s] hn hW hW' (towerAfter_hop W h s hW).1
        (towerAfter_hop W' h s hW').1 g ≫ (hopIso n W' hW' h s).hom) := by
  obtain ⟨g', hg'⟩ := (extendBelow_straight_bijective (k := k) h s hn hW hW'
    (towerAfter_hop W h s hW).1 (towerAfter_hop W' h s hW').1).2
    ((hopIso n W hW h s).hom ≫ extendAbove [straightStage h s] hW hW' hm
      (towerAfter_hop W h s hW).2 (towerAfter_hop W' h s hW').2 g ≫ (hopIso n W' hW' h s).inv)
  dsimp only at hg'
  rw [← Category.assoc, Iso.eq_comp_inv] at hg'
  obtain ⟨D, hD⟩ := hspan
  obtain ⟨a₁, rfl⟩ := hD g
  obtain ⟨a₂, rfl⟩ := hD g'
  have ha₁ : a₁ ≠ 0 := fun h0 => hg (by rw [h0, zero_smul])
  have ha₂ : a₂ ≠ 0 := by
    intro h0
    rw [h0, extendBelow_smul, Linear.smul_comp, zero_smul, eq_comm] at hg'
    refine hg ((extendAbove_straight_bijective (k := k) h s hm hW hW'
      (towerAfter_hop W h s hW).2 (towerAfter_hop W' h s hW').2).1 ?_)
    rw [← cancel_epi (hopIso n W hW h s).hom]
    refine hg'.trans ?_
    dsimp only
    rw [show (0 : towerArrow k n W hW ⟶ towerArrow k n W' hW') = (0 : k) • D from
      (zero_smul k D).symm, extendAbove_smul, zero_smul, Limits.comp_zero]
  refine ⟨Units.mk0 (a₂ * a₁⁻¹) (mul_ne_zero ha₂ (inv_ne_zero ha₁)), ?_⟩
  rw [← hg', extendBelow_smul, extendBelow_smul, Linear.smul_comp, Linear.smul_comp,
    Units.val_mk0, smul_smul, mul_assoc, inv_mul_cancel₀ ha₁, mul_one]

end FoamCat

end
