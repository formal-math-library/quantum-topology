/-
Moves outside and through a region commute with the isomorphism of the region up to units.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops

/-!
# Squares with the isomorphism of a region

Two towers agree except in the straight strands at the bottom and in a middle part.  Straight
strands are carried to the middle by hops; there any isomorphism of the two middle parts is used,
and the strands are carried down again.  A map of some stages below the middle passes this
isomorphism up to a unit, one above it exactly, and one of a window that holds the middle is
compared in the window.

## Main definitions

* `FoamCat.IsRegionConj`: the isomorphism of the towers.

## Main results

* `FoamCat.exists_isRegionConj`: it exists.
* `FoamCat.IsRegionConj.comm_lower`, `FoamCat.IsRegionConj.comm_upper`,
  `FoamCat.IsRegionConj.eqUpToUnit_through`: the three squares.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n m m' c c' b : ℕ}

/-- The strands above some stages with straight strands put among them. -/
theorem towerAfter_insert_straight {pre rest : List TowerStage} (h s : ℤ)
    (hS : towerAfter n (straightStage h s :: (pre ++ rest)) = b) :
    towerAfter n (pre ++ straightStage h s :: rest) = b := by
  rw [towerAfter_append, towerAfter_stage_cons]
  rw [towerAfter_stage_cons, towerAfter_append] at hS
  exact hS

/-- **A map that passes one group of stages up to a factor passes lifted hops so**: `f` has it
above the straight strands at the bottom, `fh` after they have passed. -/
theorem hop_comm_smul {A W W₂ B rest : List TowerStage} {l e : ℕ} (hA : towerAfter n A = l)
    {hW : towerAfter l W = e} {hW₂ : towerAfter l W₂ = e} (hB : towerAfter e B = m) (h s : ℤ)
    {g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂} {r : k}
    {hl : towerAfter l [straightStage h s] = l} {he : towerAfter e [straightStage h s] = e}
    (hsq : extendBelow [straightStage h s] hl hW hW₂ (towerAfter_hop W h s hW).1
          (towerAfter_hop W₂ h s hW₂).1 g ≫ (hopIso l W₂ hW₂ h s).hom =
        r • ((hopIso l W hW h s).hom ≫ extendAbove [straightStage h s] hW hW₂ he
          (towerAfter_hop W h s hW).2 (towerAfter_hop W₂ h s hW₂).2 g))
    {hpre : towerAfter n (A ++ W ++ B) = m} {hpre₂ : towerAfter n (A ++ W₂ ++ B) = m}
    {hS : towerAfter n (straightStage h s :: (A ++ W ++ B ++ rest)) = b}
    {hS₂ : towerAfter n (straightStage h s :: (A ++ W₂ ++ B ++ rest)) = b}
    {hM : towerAfter n (A ++ W ++ B ++ straightStage h s :: rest) = b}
    {hM₂ : towerAfter n (A ++ W₂ ++ B ++ straightStage h s :: rest) = b}
    {f : towerArrow k n _ hS ⟶ towerArrow k n _ hS₂}
    {a₁ : towerArrow k n _ hS ⟶ towerArrow k n _ hM}
    {a₂ : towerArrow k n _ hS₂ ⟶ towerArrow k n _ hM₂}
    {fh : towerArrow k n _ hM ⟶ towerArrow k n _ hM₂}
    (hf : IsLift (A.length + 1) g f) (hfh : IsLift A.length g fh)
    (ha₁ : IsLift 0 (hopIso n (A ++ W ++ B) hpre h s).hom a₁)
    (ha₂ : IsLift 0 (hopIso n (A ++ W₂ ++ B) hpre₂ h s).hom a₂) :
    f ≫ a₂ = r • (a₁ ≫ fh) := by
  have hrest : towerAfter m rest = b := by
    have := hS
    rwa [towerAfter_stage_cons, towerAfter_append,
      show towerAfter (towerAfter n [straightStage h s]) (A ++ W ++ B) = m from hpre] at this
  -- the parts of the hops
  have hAW : towerAfter n (A ++ W) = e := towerAfter_window hA hW
  have hAW₂ : towerAfter n (A ++ W₂) = e := towerAfter_window hA hW₂
  have cut : ∀ {X : List TowerStage} (_ : towerAfter n (A ++ X) = e)
      (Y : List TowerStage) (_ : towerAfter e Y = b), towerAfter n (A ++ X ++ Y) = b :=
    fun hX Y hY => towerAfter_window hX hY
  have hBr : towerAfter e (B ++ rest) = b := towerAfter_window hB hrest
  have hsBr : towerAfter e (straightStage h s :: (B ++ rest)) = b := by
    rw [towerAfter_stage_cons]; exact hBr
  obtain ⟨u₁, v₁, hu₁, hv₁, e₁⟩ := exists_hopIso_append (k := k) hAW hB hpre h s
    (by rw [towerAfter_append, hAW, towerAfter_stage_cons]; exact hB)
  obtain ⟨u₂, v₂, hu₂, hv₂, e₂⟩ := exists_hopIso_append (k := k) hAW₂ hB hpre₂ h s
    (by rw [towerAfter_append, hAW₂, towerAfter_stage_cons]; exact hB)
  obtain ⟨x₁, y₁, hx₁, hy₁, d₁⟩ := exists_hopIso_append (k := k) hA hW hAW h s
    (by rw [towerAfter_append, hA, towerAfter_stage_cons]; exact hW)
  obtain ⟨x₂, y₂, hx₂, hy₂, d₂⟩ := exists_hopIso_append (k := k) hA hW₂ hAW₂ h s
    (by rw [towerAfter_append, hA, towerAfter_stage_cons]; exact hW₂)
  have hP₁ : towerAfter n (A ++ straightStage h s :: (W ++ B ++ rest)) = b :=
    towerAfter_insert_straight h s (by simpa using hS)
  have hP₂ : towerAfter n (A ++ straightStage h s :: (W₂ ++ B ++ rest)) = b :=
    towerAfter_insert_straight h s (by simpa using hS₂)
  have hQ₁ : towerAfter n (A ++ W ++ straightStage h s :: (B ++ rest)) = b := cut hAW _ hsBr
  have hQ₂ : towerAfter n (A ++ W₂ ++ straightStage h s :: (B ++ rest)) = b := cut hAW₂ _ hsBr
  obtain ⟨p₁, hp₁⟩ := exists_isLift (k := k) (hopIso n A hA h s).hom (hS := hS) (hS' := hP₁)
    (pre := []) (post := W ++ B ++ rest) (by simp) (by simp) rfl
    (towerAfter_window (towerAfter_window hW hB) hrest)
  obtain ⟨p₂, hp₂⟩ := exists_isLift (k := k) (hopIso n A hA h s).hom (hS := hS₂) (hS' := hP₂)
    (pre := []) (post := W₂ ++ B ++ rest) (by simp) (by simp) rfl
    (towerAfter_window (towerAfter_window hW₂ hB) hrest)
  obtain ⟨q₁, hq₁⟩ := exists_isLift (k := k) (hopIso l W hW h s).hom (hS := hP₁) (hS' := hQ₁)
    (pre := A) (post := B ++ rest) (by simp) (by simp) hA hBr
  obtain ⟨q₂, hq₂⟩ := exists_isLift (k := k) (hopIso l W₂ hW₂ h s).hom (hS := hP₂) (hS' := hQ₂)
    (pre := A) (post := B ++ rest) (by simp) (by simp) hA hBr
  obtain ⟨r₁, hr₁⟩ := exists_isLift (k := k) (hopIso e B hB h s).hom (hS := hQ₁) (hS' := hM)
    (pre := A ++ W) (post := rest) (by simp) (by simp) hAW hrest
  obtain ⟨r₂, hr₂⟩ := exists_isLift (k := k) (hopIso e B hB h s).hom (hS := hQ₂) (hS' := hM₂)
    (pre := A ++ W₂) (post := rest) (by simp) (by simp) hAW₂ hrest
  have split₁ : a₁ = p₁ ≫ q₁ ≫ r₁ := by
    obtain ⟨U, hU⟩ := exists_isLift (k := k) u₁ (hS := hS) (hS' := hQ₁) (pre := [])
      (post := rest) (by simp) (by simp) rfl hrest
    obtain ⟨V, hV⟩ := exists_isLift (k := k) v₁ (hS := hQ₁) (hS' := hM) (pre := [])
      (post := rest) (by simp) (by simp) rfl hrest
    obtain ⟨X, hX⟩ := exists_isLift (k := k) x₁ (hS := hS) (hS' := hP₁) (pre := [])
      (post := B ++ rest) (by simp) (by simp) rfl hBr
    obtain ⟨Y, hY⟩ := exists_isLift (k := k) y₁ (hS := hP₁) (hS' := hQ₁) (pre := [])
      (post := B ++ rest) (by simp) (by simp) rfl hBr
    rw [e₁] at ha₁
    have hU' := hU.trans hu₁
    rw [d₁] at hU'
    rw [ha₁.eq (hU.comp hV), hU'.eq (hX.comp hY), hp₁.eq (hX.trans hx₁), hq₁.eq
      (by simpa using hY.trans hy₁), hr₁.eq (by simpa using hV.trans hv₁), Category.assoc]
  have split₂ : a₂ = p₂ ≫ q₂ ≫ r₂ := by
    obtain ⟨U, hU⟩ := exists_isLift (k := k) u₂ (hS := hS₂) (hS' := hQ₂) (pre := [])
      (post := rest) (by simp) (by simp) rfl hrest
    obtain ⟨V, hV⟩ := exists_isLift (k := k) v₂ (hS := hQ₂) (hS' := hM₂) (pre := [])
      (post := rest) (by simp) (by simp) rfl hrest
    obtain ⟨X, hX⟩ := exists_isLift (k := k) x₂ (hS := hS₂) (hS' := hP₂) (pre := [])
      (post := B ++ rest) (by simp) (by simp) rfl hBr
    obtain ⟨Y, hY⟩ := exists_isLift (k := k) y₂ (hS := hP₂) (hS' := hQ₂) (pre := [])
      (post := B ++ rest) (by simp) (by simp) rfl hBr
    rw [e₂] at ha₂
    have hU' := hU.trans hu₂
    rw [d₂] at hU'
    rw [ha₂.eq (hU.comp hV), hU'.eq (hX.comp hY), hp₂.eq (hX.trans hx₂), hq₂.eq
      (by simpa using hY.trans hy₂), hr₂.eq (by simpa using hV.trans hv₂), Category.assoc]
  -- the map in between
  obtain ⟨f₁, hf₁⟩ := exists_isLift (k := k) g (hS := hP₁) (hS' := hP₂)
    (pre := A ++ [straightStage h s]) (post := B ++ rest) (by simp) (by simp)
    (towerAfter_hop A h s hA).2 hBr
  obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) g (hS := hQ₁) (hS' := hQ₂) (pre := A)
    (post := straightStage h s :: (B ++ rest)) (by simp) (by simp) hA hsBr
  rw [List.length_append, List.length_singleton] at hf₁
  have s₁ : f ≫ p₂ = p₁ ≫ f₁ :=
    (IsLift.comm hp₁ hf₁ hf hp₂ (by simp) (by simp)).symm
  have s₂ : f₁ ≫ q₂ = r • (q₁ ≫ f₂) := by
    obtain ⟨F₁, hF₁⟩ := exists_isLift (k := k) (extendBelow [straightStage h s] hl hW hW₂
      (towerAfter_hop W h s hW).1 (towerAfter_hop W₂ h s hW₂).1 g) (hS := hP₁) (hS' := hP₂)
      (pre := A) (post := B ++ rest) (by simp) (by simp) hA hBr
    obtain ⟨F₂, hF₂⟩ := exists_isLift (k := k) (extendAbove [straightStage h s] hW hW₂ he
      (towerAfter_hop W h s hW).2 (towerAfter_hop W₂ h s hW₂).2 g) (hS := hQ₁) (hS' := hQ₂)
      (pre := A) (post := B ++ rest) (by simp) (by simp) hA hBr
    rw [hf₁.eq (hF₁.of_extendBelow (g := g) hl rfl rfl (by simp)),
      hf₂.eq (hF₂.of_extendAbove (g := g) he rfl rfl (by simp))]
    have := (hq₁.comp hF₂).smul r
    rw [← hsq] at this
    exact (hF₁.comp hq₂).eq this
  have s₃ : f₂ ≫ r₂ = r₁ ≫ fh :=
    IsLift.comm_shift hf₂ hr₂ hr₁ hfh (by simp; omega) (by simp)
  rw [split₁, split₂, reassoc_of% s₁, reassoc_of% s₂]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, s₃]

/-- **The isomorphism of two towers around a region**: hops up, an isomorphism of the middle
parts, hops down. -/
def IsRegionConj {pre mid mid' post : List TowerStage} {h s h' s' : ℤ}
    (hpre : towerAfter n pre = m) {hmid : towerAfter m (straightStage h s :: mid) = c}
    {hmid' : towerAfter m (straightStage h' s' :: mid') = c}
    (i : towerArrow k m (straightStage h s :: mid) hmid ≅
      towerArrow k m (straightStage h' s' :: mid') hmid')
    {hS : towerAfter n (straightStage h s :: (pre ++ (mid ++ post))) = b}
    {hS' : towerAfter n (straightStage h' s' :: (pre ++ (mid' ++ post))) = b}
    (E : towerArrow k n _ hS ⟶ towerArrow k n _ hS') : Prop :=
  ∃ (hM : towerAfter n (pre ++ straightStage h s :: (mid ++ post)) = b)
    (hM' : towerAfter n (pre ++ straightStage h' s' :: (mid' ++ post)) = b)
    (a : towerArrow k n _ hS ⟶ towerArrow k n _ hM)
    (j : towerArrow k n _ hM ⟶ towerArrow k n _ hM')
    (a' : towerArrow k n _ hS' ⟶ towerArrow k n _ hM'),
    IsLift 0 (hopIso n pre hpre h s).hom a ∧ IsLift pre.length i.hom j ∧
      IsLift 0 (hopIso n pre hpre h' s').hom a' ∧ E ≫ a' = a ≫ j

/-- A square read backwards. -/
theorem smul_square_back {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X X₂ Y Y₂ Z Z₂ W W₂ : C} {f : X ⟶ X₂} {f' : Y ⟶ Y₂} {E : X ⟶ Y} {E₂ : X₂ ⟶ Y₂}
    {a : X ⟶ Z} {a₂ : X₂ ⟶ Z₂} {j : Z ⟶ W} {j₂ : Z₂ ⟶ W₂} {a' : Y ⟶ W} {a₂' : Y₂ ⟶ W₂}
    [Mono a₂'] {fh : Z ⟶ Z₂} {fh' : W ⟶ W₂} {r r' : k} (hr : r' ≠ 0)
    (hE : E ≫ a' = a ≫ j) (hE₂ : E₂ ≫ a₂' = a₂ ≫ j₂) (h₁ : f ≫ a₂ = r • (a ≫ fh))
    (h₂ : fh ≫ j₂ = j ≫ fh') (h₃ : f' ≫ a₂' = r' • (a' ≫ fh')) :
    f ≫ E₂ = (r / r') • (E ≫ f') := by
  rw [← cancel_mono a₂', Category.assoc, hE₂, ← Category.assoc, h₁, Linear.smul_comp,
    Category.assoc, h₂, Linear.smul_comp, Category.assoc, h₃, Linear.comp_smul, smul_smul,
    div_mul_cancel₀ r hr, reassoc_of% hE]

section Conj

variable {pre mid mid' post : List TowerStage} {h s h' s' : ℤ} {hpre : towerAfter n pre = m}
  {hmid : towerAfter m (straightStage h s :: mid) = c}
  {hmid' : towerAfter m (straightStage h' s' :: mid') = c}
  {i : towerArrow k m (straightStage h s :: mid) hmid ≅
    towerArrow k m (straightStage h' s' :: mid') hmid'}
  {hS : towerAfter n (straightStage h s :: (pre ++ (mid ++ post))) = b}
  {hS' : towerAfter n (straightStage h' s' :: (pre ++ (mid' ++ post))) = b}
  {E : towerArrow k n _ hS ⟶ towerArrow k n _ hS'}

variable (i hS hS') in
/-- **The isomorphism exists.** -/
theorem exists_isRegionConj :
    ∃ E : towerArrow k n (straightStage h s :: (pre ++ (mid ++ post))) hS ⟶
        towerArrow k n (straightStage h' s' :: (pre ++ (mid' ++ post))) hS',
      IsIso E ∧ IsRegionConj hpre i E := by
  have hM := towerAfter_insert_straight h s hS
  have hM' := towerAfter_insert_straight h' s' hS'
  have hpost : towerAfter c post = b := by
    rwa [towerAfter_append, hpre, ← List.cons_append, towerAfter_append, hmid] at hM
  obtain ⟨a, ha⟩ := exists_isLift (k := k) (hopIso n pre hpre h s).hom (hS := hS) (hS' := hM)
    (pre := []) (post := mid ++ post) (by simp) (by simp) rfl
    (by rwa [towerAfter_append, hpre, towerAfter_stage_cons] at hM)
  obtain ⟨a', ha'⟩ := exists_isLift (k := k) (hopIso n pre hpre h' s').hom (hS := hS')
    (hS' := hM') (pre := []) (post := mid' ++ post) (by simp) (by simp) rfl
    (by rwa [towerAfter_append, hpre, towerAfter_stage_cons] at hM')
  obtain ⟨j, hj⟩ := exists_isLift (k := k) i.hom (hS := hM) (hS' := hM') (pre := pre)
    (post := post) (by simp) (by simp) hpre hpost
  have := ha.isIso
  have := ha'.isIso
  have := hj.isIso
  exact ⟨a ≫ j ≫ inv a', inferInstance, hM, hM', a, j, a', ha, hj, ha', by simp⟩

/-- Without stages below the middle it is a lift of the isomorphism. -/
theorem IsRegionConj.isLift_nil {hS : towerAfter n (straightStage h s :: ([] ++ (mid ++ post))) = b}
    {hS' : towerAfter n (straightStage h' s' :: ([] ++ (mid' ++ post))) = b}
    {hpre : towerAfter n [] = m} {E : towerArrow k n _ hS ⟶ towerArrow k n _ hS'}
    (hE : IsRegionConj hpre i E) : IsLift 0 i.hom E := by
  have e₀ : n = m := hpre
  subst e₀
  obtain ⟨hM, hM', a, j, a', ha, hj, ha', e⟩ := hE
  have hid : ∀ {h₀ s₀ : ℤ} {X : List TowerStage}
      {hX : towerAfter n (straightStage h₀ s₀ :: X) = b}
      {hX' : towerAfter n ([] ++ straightStage h₀ s₀ :: X) = b}
      {f : towerArrow k n _ hX ⟶ towerArrow k n _ hX'},
      IsLift 0 (hopIso n [] hpre h₀ s₀).hom f → f = 𝟙 _ := by
    intro h₀ s₀ X hX hX' f hf
    have h₁ := IsLift.id_lift (k := k) (n := n) (m := n) (c := n) (b := b)
      (B := [straightStage h₀ s₀]) (hB := (towerAfter_hop [] h₀ s₀ hpre).1) (pre := []) (post := X)
      (S := straightStage h₀ s₀ :: X) (hS := hX) rfl hpre
      ((towerAfter_stage_cons n _ X).symm.trans hX)
    refine hf.eq ?_
    simpa [hopIso] using h₁
  rw [hid ha', hid ha] at e
  rwa [show E = j from (Category.comp_id E).symm.trans (e.trans (Category.id_comp j))]

variable {pre₂ : List TowerStage} {hpre₂ : towerAfter n pre₂ = m}
  {hS₂ : towerAfter n (straightStage h s :: (pre₂ ++ (mid ++ post))) = b}
  {hS₂' : towerAfter n (straightStage h' s' :: (pre₂ ++ (mid' ++ post))) = b}
  {E₂ : towerArrow k n _ hS₂ ⟶ towerArrow k n _ hS₂'}

/-- **A change of stages below the middle passes up to a factor.** -/
theorem IsRegionConj.comm_lower (hE : IsRegionConj hpre i E) (hE₂ : IsRegionConj hpre₂ i E₂)
    {A W W₂ B : List TowerStage} {l e : ℕ} (eA : pre = A ++ W ++ B) (eA₂ : pre₂ = A ++ W₂ ++ B)
    (hA : towerAfter n A = l) (hB : towerAfter e B = m) {hW : towerAfter l W = e}
    {hW₂ : towerAfter l W₂ = e} (hlen : W.length = W₂.length)
    {g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂}
    {hl : towerAfter l [straightStage h s] = l} {he : towerAfter e [straightStage h s] = e}
    {hl' : towerAfter l [straightStage h' s'] = l} {he' : towerAfter e [straightStage h' s'] = e}
    {r r' : k} (hr : r' ≠ 0)
    (hsq : extendBelow [straightStage h s] hl hW hW₂ (towerAfter_hop W h s hW).1
          (towerAfter_hop W₂ h s hW₂).1 g ≫ (hopIso l W₂ hW₂ h s).hom =
        r • ((hopIso l W hW h s).hom ≫ extendAbove [straightStage h s] hW hW₂ he
          (towerAfter_hop W h s hW).2 (towerAfter_hop W₂ h s hW₂).2 g))
    (hsq' : extendBelow [straightStage h' s'] hl' hW hW₂ (towerAfter_hop W h' s' hW).1
          (towerAfter_hop W₂ h' s' hW₂).1 g ≫ (hopIso l W₂ hW₂ h' s').hom =
        r' • ((hopIso l W hW h' s').hom ≫ extendAbove [straightStage h' s'] hW hW₂ he'
          (towerAfter_hop W h' s' hW).2 (towerAfter_hop W₂ h' s' hW₂).2 g))
    {f : towerArrow k n _ hS ⟶ towerArrow k n _ hS₂}
    {f' : towerArrow k n _ hS' ⟶ towerArrow k n _ hS₂'}
    (hf : IsLift (A.length + 1) g f) (hf' : IsLift (A.length + 1) g f') :
    f ≫ E₂ = (r / r') • (E ≫ f') := by
  subst eA eA₂
  obtain ⟨hM, hM', a, j, a', ha, hj, ha', eq₁⟩ := hE
  obtain ⟨hM₂, hM₂', a₂, j₂, a₂', ha₂, hj₂, ha₂', eq₂⟩ := hE₂
  have := ha₂'.isIso
  have hpost : ∀ {h₀ s₀ : ℤ} {X : List TowerStage},
      towerAfter n (A ++ W ++ B ++ straightStage h₀ s₀ :: X) = b →
      towerAfter e (B ++ straightStage h₀ s₀ :: X) = b := by
    intro h₀ s₀ X hX
    rwa [List.append_assoc, towerAfter_append, towerAfter_window hA hW] at hX
  obtain ⟨fh, hfh⟩ := exists_isLift (k := k) g (hS := hM) (hS' := hM₂) (pre := A)
    (post := B ++ straightStage h s :: (mid ++ post)) (by simp) (by simp) hA (hpost hM)
  obtain ⟨fh', hfh'⟩ := exists_isLift (k := k) g (hS := hM') (hS' := hM₂') (pre := A)
    (post := B ++ straightStage h' s' :: (mid' ++ post)) (by simp) (by simp) hA (hpost hM')
  refine smul_square_back hr eq₁ eq₂ ?_ ?_ ?_ (fh := fh) (fh' := fh')
  · exact hop_comm_smul hA hB h s hsq hf hfh ha ha₂
  · rw [show (A ++ W ++ B).length = (A ++ W₂ ++ B).length by simp [hlen]] at hj
    exact IsLift.comm hfh hj₂ hj hfh' hlen (by simp [hlen])
  · exact hop_comm_smul hA hB h' s' hsq' hf' hfh' ha' ha₂'

variable {post₂ : List TowerStage}
  {hT₂ : towerAfter n (straightStage h s :: (pre ++ (mid ++ post₂))) = b}
  {hT₂' : towerAfter n (straightStage h' s' :: (pre ++ (mid' ++ post₂))) = b}
  {F₂ : towerArrow k n _ hT₂ ⟶ towerArrow k n _ hT₂'}

/-- **A change of stages above the middle passes exactly.** -/
theorem IsRegionConj.comm_upper (hE : IsRegionConj hpre i E) (hF₂ : IsRegionConj hpre i F₂)
    {e e' pos pos' : ℕ} {W W₂ : List TowerStage} {hW : towerAfter e W = e'}
    {hW₂ : towerAfter e W₂ = e'} {g : towerArrow k e W hW ⟶ towerArrow k e W₂ hW₂}
    {f : towerArrow k n _ hS ⟶ towerArrow k n _ hT₂}
    {f' : towerArrow k n _ hS' ⟶ towerArrow k n _ hT₂'}
    (hf : IsLift pos g f) (hf' : IsLift pos' g f') (hpos : pre.length + mid.length + 1 ≤ pos)
    (hpos' : pos' + mid.length = pos + mid'.length) : f ≫ F₂ = E ≫ f' := by
  obtain ⟨hM, hM', a, j, a', ha, hj, ha', eq₁⟩ := hE
  obtain ⟨hM₂, hM₂', a₂, j₂, a₂', ha₂, hj₂, ha₂', eq₂⟩ := hF₂
  have := ha₂'.isIso
  have hcut : ∀ {h₀ s₀ : ℤ} {md : List TowerStage}
      {hT : towerAfter n (straightStage h₀ s₀ :: (pre ++ (md ++ post))) = b}
      {hT₂ : towerAfter n (straightStage h₀ s₀ :: (pre ++ (md ++ post₂))) = b} {p : ℕ}
      {u : towerArrow k n _ hT ⟶ towerArrow k n _ hT₂}
      (hX : towerAfter n (pre ++ straightStage h₀ s₀ :: (md ++ post)) = b)
      (hX₂ : towerAfter n (pre ++ straightStage h₀ s₀ :: (md ++ post₂)) = b),
      IsLift p g u → pre.length + 1 ≤ p →
      ∃ w : towerArrow k n _ hX ⟶ towerArrow k n _ hX₂, IsLift p g w := by
    intro h₀ s₀ md hT hT₂ p u hX hX₂ hu hp
    obtain ⟨P, R, hP, hR, eS, eS₂, hlP, -⟩ := hu
    have eP : P = straightStage h₀ s₀ :: pre ++ P.drop (pre.length + 1) := by
      have h₁ := congrArg (List.take (pre.length + 1)) eS
      rw [List.take_append_of_le_length (l₁ := P) (by omega), ← List.cons_append,
        List.take_left' (by simp)] at h₁
      rw [h₁, List.take_append_drop]
    have e₁ : md ++ post = P.drop (pre.length + 1) ++ (W ++ R) := by
      rw [eP] at eS
      simpa using eS
    have e₂ : md ++ post₂ = P.drop (pre.length + 1) ++ (W₂ ++ R) := by
      rw [eP] at eS₂
      simpa using eS₂
    refine ⟨_, pre ++ straightStage h₀ s₀ :: P.drop (pre.length + 1), R, ?_, hR,
      by rw [e₁]; simp, by rw [e₂]; simp, by simp; omega, rfl⟩
    rw [eP, List.cons_append, towerAfter_stage_cons, towerAfter_append] at hP
    rw [towerAfter_append, towerAfter_stage_cons]
    exact hP
  obtain ⟨fh, hfh⟩ := hcut hM hM₂ hf (by omega)
  obtain ⟨fh', hfh'⟩ := hcut hM' hM₂' hf' (by omega)
  have := smul_square_back (r := (1 : k)) (r' := 1) (fh := fh) (fh' := fh') one_ne_zero eq₁ eq₂
    (by rw [one_smul]; exact (IsLift.comm ha hfh hf ha₂ (by simp) (by simp; omega)).symm)
    (IsLift.comm_shift hj hfh' hfh hj₂ (by simp; omega) (by simp; omega)).symm
    (by rw [one_smul]; exact (IsLift.comm ha' hfh' hf' ha₂' (by simp) (by simp; omega)).symm)
  simpa using this

variable {A : List TowerStage} {J J₂ : TowerStage} {l : ℕ}

/-- **With one stage split off below the middle**: the hop over the others, then the isomorphism
of the window of that stage and what is above it. -/
theorem IsRegionConj.peel {hpre : towerAfter n (A ++ [J]) = m}
    {hS : towerAfter n (straightStage h s :: (A ++ [J] ++ (mid ++ post))) = b}
    {hS' : towerAfter n (straightStage h' s' :: (A ++ [J] ++ (mid' ++ post))) = b}
    {E : towerArrow k n _ hS ⟶ towerArrow k n _ hS'} (hE : IsRegionConj hpre i E)
    (hA : towerAfter n A = l) (hJ : towerAfter l [J] = m) {K R : List TowerStage} {e : ℕ}
    (eK : post = K ++ R) (hR : towerAfter e R = b)
    {hB : towerAfter l (straightStage h s :: ([J] ++ (mid ++ K))) = e}
    {hB' : towerAfter l (straightStage h' s' :: ([J] ++ (mid' ++ K))) = e}
    {θ : towerArrow k l _ hB ⟶ towerArrow k l _ hB'} (hθ : IsRegionConj hJ i θ)
    {hP : towerAfter n (A ++ straightStage h s :: ([J] ++ (mid ++ post))) = b}
    {hP' : towerAfter n (A ++ straightStage h' s' :: ([J] ++ (mid' ++ post))) = b}
    {p : towerArrow k n _ hS ⟶ towerArrow k n _ hP}
    {Θ : towerArrow k n _ hP ⟶ towerArrow k n _ hP'}
    {p' : towerArrow k n _ hS' ⟶ towerArrow k n _ hP'}
    (hp : IsLift 0 (hopIso n A hA h s).hom p) (hΘ : IsLift A.length θ Θ)
    (hp' : IsLift 0 (hopIso n A hA h' s').hom p') : E ≫ p' = p ≫ Θ := by
  subst eK
  obtain ⟨hM, hM', a, j, a', ha, hj, ha', eq₁⟩ := hE
  obtain ⟨hN, hN', x, y, x', hx, hy, hx', eq₂⟩ := hθ
  obtain ⟨X, hX⟩ := exists_isLift (k := k) x (hS := hP) (hS' := hM) (pre := A) (post := R)
    (by simp) (by simp) hA hR
  obtain ⟨X', hX'⟩ := exists_isLift (k := k) x' (hS := hP') (hS' := hM') (pre := A) (post := R)
    (by simp) (by simp) hA hR
  have := (show IsLift A.length (hopIso l [J] hJ h' s').hom X' from by
    simpa using hX'.trans hx').isIso
  have hY : IsLift A.length y j := by
    obtain ⟨Y, hY⟩ := exists_isLift (k := k) y (hS := hM) (hS' := hM') (pre := A) (post := R)
      (by simp) (by simp) hA hR
    rwa [hj.eq (by simpa using hY.trans hy)]
  have split : ∀ {h₀ s₀ : ℤ} {md : List TowerStage}
      {hT : towerAfter n (straightStage h₀ s₀ :: (A ++ [J] ++ (md ++ (K ++ R)))) = b}
      {hQ : towerAfter n (A ++ straightStage h₀ s₀ :: ([J] ++ (md ++ (K ++ R)))) = b}
      {hU : towerAfter n (A ++ [J] ++ straightStage h₀ s₀ :: (md ++ (K ++ R))) = b}
      {u : towerArrow k n _ hT ⟶ towerArrow k n _ hU}
      {v : towerArrow k n _ hT ⟶ towerArrow k n _ hQ}
      {w : towerArrow k n _ hQ ⟶ towerArrow k n _ hU},
      IsLift 0 (hopIso n (A ++ [J]) hpre h₀ s₀).hom u → IsLift 0 (hopIso n A hA h₀ s₀).hom v →
        IsLift A.length (hopIso l [J] hJ h₀ s₀).hom w → u = v ≫ w := by
    intro h₀ s₀ md hT hQ hU u v w hu hv hw
    obtain ⟨f, g, hf, hg, e₀⟩ := exists_hopIso_append (k := k) hA hJ hpre h₀ s₀
      (by rw [towerAfter_append, hA, towerAfter_stage_cons]; exact hJ)
    rw [e₀] at hu
    have hrest : towerAfter m (md ++ (K ++ R)) = b := by
      rwa [towerAfter_append, hpre, towerAfter_stage_cons] at hU
    obtain ⟨F, hF⟩ := exists_isLift (k := k) f (hS := hT) (hS' := hQ) (pre := [])
      (post := md ++ (K ++ R)) (by simp) (by simp) rfl hrest
    obtain ⟨G, hG⟩ := exists_isLift (k := k) g (hS := hQ) (hS' := hU) (pre := [])
      (post := md ++ (K ++ R)) (by simp) (by simp) rfl hrest
    rw [hu.eq (hF.comp hG), hv.eq (hF.trans hf), hw.eq (by simpa using hG.trans hg)]
  have e₁ : X ≫ j = Θ ≫ X' := by
    have := hΘ.comp hX'
    rw [eq₂] at this
    exact (hX.comp hY).eq this
  rw [← cancel_mono X', Category.assoc, Category.assoc,
    ← split ha' hp' (by simpa using hX'.trans hx'), eq₁,
    split ha hp (by simpa using hX.trans hx), Category.assoc, e₁]

/-- **A map of a window that holds the middle passes up to a unit**, if it does in the window. -/
theorem IsRegionConj.eqUpToUnit_through {hpre : towerAfter n (A ++ [J]) = m}
    {hS : towerAfter n (straightStage h s :: (A ++ [J] ++ (mid ++ post))) = b}
    {hS' : towerAfter n (straightStage h' s' :: (A ++ [J] ++ (mid' ++ post))) = b}
    {E : towerArrow k n _ hS ⟶ towerArrow k n _ hS'} (hE : IsRegionConj hpre i E)
    {mid₂ mid₂' post₂ : List TowerStage} {hpre₂ : towerAfter n (A ++ [J₂]) = m'}
    {hmid₂ : towerAfter m' (straightStage h s :: mid₂) = c'}
    {hmid₂' : towerAfter m' (straightStage h' s' :: mid₂') = c'}
    {i₂ : towerArrow k m' (straightStage h s :: mid₂) hmid₂ ≅
      towerArrow k m' (straightStage h' s' :: mid₂') hmid₂'}
    {hS₂ : towerAfter n (straightStage h s :: (A ++ [J₂] ++ (mid₂ ++ post₂))) = b}
    {hS₂' : towerAfter n (straightStage h' s' :: (A ++ [J₂] ++ (mid₂' ++ post₂))) = b}
    {E₂ : towerArrow k n _ hS₂ ⟶ towerArrow k n _ hS₂'} (hE₂ : IsRegionConj hpre₂ i₂ E₂)
    (hA : towerAfter n A = l) (hJ : towerAfter l [J] = m) (hJ₂ : towerAfter l [J₂] = m')
    {K K₂ R : List TowerStage} {e : ℕ} (eK : post = K ++ R) (eK₂ : post₂ = K₂ ++ R)
    (hR : towerAfter e R = b)
    {hl : towerAfter l [straightStage h s] = l} {hl' : towerAfter l [straightStage h' s'] = l}
    {hW : towerAfter l ([J] ++ (mid ++ K)) = e} {hW' : towerAfter l ([J] ++ (mid' ++ K)) = e}
    {hW₂ : towerAfter l ([J₂] ++ (mid₂ ++ K₂)) = e}
    {hW₂' : towerAfter l ([J₂] ++ (mid₂' ++ K₂)) = e}
    {hB : towerAfter l (straightStage h s :: ([J] ++ (mid ++ K))) = e}
    {hB' : towerAfter l (straightStage h' s' :: ([J] ++ (mid' ++ K))) = e}
    {hB₂ : towerAfter l (straightStage h s :: ([J₂] ++ (mid₂ ++ K₂))) = e}
    {hB₂' : towerAfter l (straightStage h' s' :: ([J₂] ++ (mid₂' ++ K₂))) = e}
    {θ : towerArrow k l _ hB ⟶ towerArrow k l _ hB'} (hθ : IsRegionConj hJ i θ)
    {θ₂ : towerArrow k l _ hB₂ ⟶ towerArrow k l _ hB₂'} (hθ₂ : IsRegionConj hJ₂ i₂ θ₂)
    {g : towerArrow k l _ hW ⟶ towerArrow k l _ hW₂}
    {g' : towerArrow k l _ hW' ⟶ towerArrow k l _ hW₂'}
    (hwin : EqUpToUnit k (extendBelow [straightStage h s] hl hW hW₂ hB hB₂ g ≫ θ₂)
      (θ ≫ extendBelow [straightStage h' s'] hl' hW' hW₂' hB' hB₂' g'))
    {f : towerArrow k n _ hS ⟶ towerArrow k n _ hS₂}
    {f' : towerArrow k n _ hS' ⟶ towerArrow k n _ hS₂'}
    (hf : IsLift (A.length + 1) g f) (hf' : IsLift (A.length + 1) g' f') :
    EqUpToUnit k (f ≫ E₂) (E ≫ f') := by
  subst eK eK₂
  have mk : ∀ {h₀ s₀ : ℤ} {X : List TowerStage},
      towerAfter n (straightStage h₀ s₀ :: (A ++ X)) = b →
      towerAfter n (A ++ straightStage h₀ s₀ :: X) = b :=
    fun {h₀ s₀ X} hX => towerAfter_insert_straight h₀ s₀ hX
  have hP := mk (X := [J] ++ (mid ++ (K ++ R))) (by simpa using hS)
  have hP' := mk (X := [J] ++ (mid' ++ (K ++ R))) (by simpa using hS')
  have hP₂ := mk (X := [J₂] ++ (mid₂ ++ (K₂ ++ R))) (by simpa using hS₂)
  have hP₂' := mk (X := [J₂] ++ (mid₂' ++ (K₂ ++ R))) (by simpa using hS₂')
  obtain ⟨p, hp⟩ := exists_isLift (k := k) (hopIso n A hA h s).hom (hS := hS) (hS' := hP)
    (pre := []) (post := [J] ++ (mid ++ (K ++ R))) (by simp) (by simp) rfl
    (by rwa [towerAfter_append, hA, towerAfter_stage_cons] at hP)
  obtain ⟨p', hp'⟩ := exists_isLift (k := k) (hopIso n A hA h' s').hom (hS := hS') (hS' := hP')
    (pre := []) (post := [J] ++ (mid' ++ (K ++ R))) (by simp) (by simp) rfl
    (by rwa [towerAfter_append, hA, towerAfter_stage_cons] at hP')
  obtain ⟨p₂, hp₂⟩ := exists_isLift (k := k) (hopIso n A hA h s).hom (hS := hS₂) (hS' := hP₂)
    (pre := []) (post := [J₂] ++ (mid₂ ++ (K₂ ++ R))) (by simp) (by simp) rfl
    (by rwa [towerAfter_append, hA, towerAfter_stage_cons] at hP₂)
  obtain ⟨p₂', hp₂'⟩ := exists_isLift (k := k) (hopIso n A hA h' s').hom (hS := hS₂')
    (hS' := hP₂') (pre := []) (post := [J₂] ++ (mid₂' ++ (K₂ ++ R))) (by simp) (by simp) rfl
    (by rwa [towerAfter_append, hA, towerAfter_stage_cons] at hP₂')
  obtain ⟨Θ, hΘ⟩ := exists_isLift (k := k) θ (hS := hP) (hS' := hP') (pre := A) (post := R)
    (by simp) (by simp) hA hR
  obtain ⟨Θ₂, hΘ₂⟩ := exists_isLift (k := k) θ₂ (hS := hP₂) (hS' := hP₂') (pre := A) (post := R)
    (by simp) (by simp) hA hR
  obtain ⟨G, hG⟩ := exists_isLift (k := k) (extendBelow [straightStage h s] hl hW hW₂ hB hB₂ g)
    (hS := hP) (hS' := hP₂) (pre := A) (post := R) (by simp) (by simp) hA hR
  obtain ⟨G', hG'⟩ := exists_isLift (k := k)
    (extendBelow [straightStage h' s'] hl' hW' hW₂' hB' hB₂' g')
    (hS := hP') (hS' := hP₂') (pre := A) (post := R) (by simp) (by simp) hA hR
  have u₁ : f ≫ p₂ = p ≫ G := (IsLift.comm hp (hG.of_extendBelow (g := g) hl rfl rfl (by simp))
    hf hp₂ (by simp) (by simp)).symm
  have u₃ : f' ≫ p₂' = p' ≫ G' :=
    (IsLift.comm hp' (hG'.of_extendBelow (g := g') hl' rfl rfl (by simp))
      hf' hp₂' (by simp) (by simp)).symm
  have := hp₂'.isIso
  obtain ⟨r, hr⟩ := IsLift.eqUpToUnit (hG.comp hΘ₂) (hΘ.comp hG') hwin
  refine ⟨r, ?_⟩
  rw [← cancel_mono p₂', Category.assoc, hE₂.peel hA hJ₂ rfl hR hθ₂ hp₂ hΘ₂ hp₂',
    ← Category.assoc, u₁, Category.assoc, hr, Linear.smul_comp, Linear.comp_smul, Category.assoc,
    u₃, reassoc_of% (hE.peel hA hJ rfl hR hθ hp hΘ hp')]

end Conj

/-- **Nonzero maps of isomorphic windows agree up to a unit** where the maps of one of the two
pairs of windows are the multiples of one. -/
theorem eqUpToUnit_of_spanned {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {X X₂ Y Y₂ : C} {θ : X ⟶ Y} {θ₂ : X₂ ⟶ Y₂} [IsIso θ] [IsIso θ₂]
    (hspan : ∃ D : Y ⟶ Y₂, ∀ u, ∃ a : k, u = a • D) {g : X ⟶ X₂} (hg : g ≠ 0) {g' : Y ⟶ Y₂}
    (hg' : g' ≠ 0) : EqUpToUnit k (g ≫ θ₂) (θ ≫ g') := by
  obtain ⟨D, hD⟩ := hspan
  obtain ⟨x, hx⟩ := hD (inv θ ≫ g ≫ θ₂)
  obtain ⟨y, rfl⟩ := hD g'
  have hy : y ≠ 0 := fun h0 => hg' (by rw [h0, zero_smul])
  have hx0 : x ≠ 0 := by
    rintro rfl
    refine hg ?_
    rw [zero_smul, IsIso.inv_comp_eq, Limits.comp_zero] at hx
    rwa [← cancel_mono θ₂, Limits.zero_comp]
  refine ⟨Units.mk0 (x / y) (div_ne_zero hx0 hy), ?_⟩
  rw [Units.val_mk0, ← Linear.comp_smul, smul_smul, div_mul_cancel₀ x hy, ← hx,
    IsIso.hom_inv_id_assoc]

end FoamCat

end
