/-
Maps of three stages that are the same at all shifts of the outer stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Maps of blocks at all shifts

The shifts of the outer stages of three consecutive stages leave the block as shifted strands
below and above.  So a map of blocks at one pair of shifts gives one at every pair, moved by the
same differences; these maps commute with the dots below the block and above it.

## Main definitions

* `FoamCat.windowSplit`, `FoamCat.windowConj`: maps with outer factors split off.
* `FoamCat.blockArrowIso`: three stages as a composite.

## Main results

* `FoamCat.exists_shiftFamily`: one map at all shifts, commuting with the outer dots.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

section Conj

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] {a b c d b' c' : C} {S S₂ : a ⟶ a} {U U₂ : d ⟶ d}
  {X X₂ W : a ⟶ b} {Y : b ⟶ c} {Z Z₂ V : c ⟶ d} {X' X₂' W' : a ⟶ b'} {Y' : b' ⟶ c'}
  {Z' Z₂' V' : c' ⟶ d}

/-- A composite of three with the outer parts of the outer factors split off. -/
def windowSplit (α : X ≅ S ≫ W) (Y : b ⟶ c) (γ : Z ≅ V ≫ U) :
    X ≫ Y ≫ Z ≅ S ≫ (W ≫ Y ≫ V) ≫ U :=
  whiskerRightIso α (Y ≫ Z) ≪≫ whiskerLeftIso (S ≫ W) (whiskerLeftIso Y γ) ≪≫ α_ S W _ ≪≫
    whiskerLeftIso S (whiskerLeftIso W (α_ Y V U).symm ≪≫ (α_ W (Y ≫ V) U).symm)

/-- A map of the inner parts, as a map of the composites. -/
def windowConj (α : X ≅ S ≫ W) (γ : Z ≅ V ≫ U) (α' : X' ≅ S ≫ W') (γ' : Z' ≅ V' ≫ U)
    (η : W ≫ Y ≫ V ⟶ W' ≫ Y' ≫ V') : X ≫ Y ≫ Z ⟶ X' ≫ Y' ≫ Z' :=
  (windowSplit α Y γ).hom ≫ S ◁ η ▷ U ≫ (windowSplit α' Y' γ').inv

/-- A change of the outer part below. -/
theorem whiskerRight_windowSplit (α : X ≅ S ≫ W) (α₂ : X₂ ≅ S₂ ≫ W) (γ : Z ≅ V ≫ U)
    {f : X ⟶ X₂} {δ : S ⟶ S₂} (h : f ≫ α₂.hom = α.hom ≫ δ ▷ W) :
    f ▷ (Y ≫ Z) ≫ (windowSplit α₂ Y γ).hom =
      (windowSplit α Y γ).hom ≫ δ ▷ ((W ≫ Y ≫ V) ≫ U) := by
  simp only [windowSplit, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← whisker_exchange_assoc, associator_naturality_left_assoc, ← whisker_exchange]

/-- A change of the outer part above. -/
theorem whiskerLeft_windowSplit (α : X ≅ S ≫ W) (γ : Z ≅ V ≫ U) (γ₂ : Z₂ ≅ V ≫ U₂)
    {f : Z ⟶ Z₂} {δ : U ⟶ U₂} (h : f ≫ γ₂.hom = γ.hom ≫ V ◁ δ) :
    X ◁ Y ◁ f ≫ (windowSplit α Y γ₂).hom =
      (windowSplit α Y γ).hom ≫ S ◁ (W ≫ Y ≫ V) ◁ δ := by
  simp only [windowSplit, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, h]
  simp

/-- **A map of the inner parts passes a change below.** -/
theorem whiskerRight_windowConj (α : X ≅ S ≫ W) (α₂ : X₂ ≅ S₂ ≫ W) (γ : Z ≅ V ≫ U)
    (α' : X' ≅ S ≫ W') (α₂' : X₂' ≅ S₂ ≫ W') (γ' : Z' ≅ V' ≫ U)
    (η : W ≫ Y ≫ V ⟶ W' ≫ Y' ≫ V') {f : X ⟶ X₂} {f' : X' ⟶ X₂'} {δ : S ⟶ S₂}
    (h : f ≫ α₂.hom = α.hom ≫ δ ▷ W) (h' : f' ≫ α₂'.hom = α'.hom ≫ δ ▷ W') :
    f ▷ (Y ≫ Z) ≫ windowConj α₂ γ α₂' γ' η = windowConj α γ α' γ' η ≫ f' ▷ (Y' ≫ Z') := by
  rw [windowConj, reassoc_of% (whiskerRight_windowSplit (Y := Y) α α₂ γ h), windowConj,
    ← cancel_mono (windowSplit α₂' Y' γ').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerRight_windowSplit (Y := Y') α' α₂' γ' h', Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (whisker_exchange _ _).symm

/-- **A map of the inner parts passes a change above.** -/
theorem whiskerLeft_windowConj (α : X ≅ S ≫ W) (γ : Z ≅ V ≫ U) (γ₂ : Z₂ ≅ V ≫ U₂)
    (α' : X' ≅ S ≫ W') (γ' : Z' ≅ V' ≫ U) (γ₂' : Z₂' ≅ V' ≫ U₂)
    (η : W ≫ Y ≫ V ⟶ W' ≫ Y' ≫ V') {f : Z ⟶ Z₂} {f' : Z' ⟶ Z₂'} {δ : U ⟶ U₂}
    (h : f ≫ γ₂.hom = γ.hom ≫ V ◁ δ) (h' : f' ≫ γ₂'.hom = γ'.hom ≫ V' ◁ δ) :
    X ◁ Y ◁ f ≫ windowConj α γ₂ α' γ₂' η = windowConj α γ α' γ' η ≫ X' ◁ Y' ◁ f' := by
  rw [windowConj, reassoc_of% (whiskerLeft_windowSplit (Y := Y) α γ γ₂ h), windowConj,
    ← cancel_mono (windowSplit α' Y' γ₂').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerLeft_windowSplit (Y := Y') α' γ' γ₂' h', Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

/-- Maps of the inner parts correspond to those of the composites. -/
theorem windowConj_bijective (α : X ≅ S ≫ W) (γ : Z ≅ V ≫ U) (α' : X' ≅ S ≫ W')
    (γ' : Z' ≅ V' ≫ U) (hS : ∀ P P' : a ⟶ d, Function.Bijective fun η : P ⟶ P' => S ◁ η)
    (hU : ∀ P P' : a ⟶ d, Function.Bijective fun η : P ⟶ P' => η ▷ U) :
    Function.Bijective (windowConj (Y := Y) (Y' := Y') α γ α' γ') := by
  refine ⟨fun η η' h => ?_, fun g => ?_⟩
  · simp only [windowConj, cancel_epi, cancel_mono] at h
    exact (hU _ _).1 ((hS _ _).1 h)
  · obtain ⟨ζ, hζ⟩ := (hS _ _).2 ((windowSplit α Y γ).inv ≫ g ≫ (windowSplit α' Y' γ').hom)
    obtain ⟨η, hη⟩ := (hU _ _).2 ζ
    refine ⟨η, ?_⟩
    simp only [windowConj, ← (hη : η ▷ U = ζ)] at hζ ⊢
    simp [hζ]

end Conj

/-- Squares beside isomorphisms. -/
theorem square_conj {D : Type*} [Category D] {T T₂ T' T₂' P P₂ P' P₂' : D} {B : T ≅ P}
    {B₂ : T₂ ≅ P₂} {B' : T' ≅ P'} {B₂' : T₂' ≅ P₂'} {E : T ⟶ T₂} {E' : T' ⟶ T₂'} {F : P ⟶ P₂}
    {F' : P' ⟶ P₂'} {g : P ⟶ P'} {g₂ : P₂ ⟶ P₂'} (h : E ≫ B₂.hom = B.hom ≫ F)
    (h' : E' ≫ B₂'.hom = B'.hom ≫ F') (hg : F ≫ g₂ = g ≫ F') :
    E ≫ B₂.hom ≫ g₂ ≫ B₂'.inv = (B.hom ≫ g ≫ B'.inv) ≫ E' := by
  rw [reassoc_of% h, reassoc_of% hg, ← cancel_mono B₂'.hom]
  simp [h']

variable {k : Type} [CommRing k]

/-- Three stages are the composite of their arrows. -/
def blockArrowIso {n m₁ m₂ c : ℕ} (x y z : TowerStage) (hx : towerAfter n [x] = m₁)
    (hy : towerAfter m₁ [y] = m₂) (hz : towerAfter m₂ [z] = c)
    (hyz : towerAfter m₁ [y, z] = c) (h : towerAfter n [x, y, z] = c) :
    towerArrow k n [x, y, z] h ≅
      towerArrow k n [x] hx ≫ towerArrow k m₁ [y] hy ≫ towerArrow k m₂ [z] hz :=
  consIso x [y, z] hx hyz h ≪≫ whiskerLeftIso _ (consIso y [z] hy hz hyz)

/-- A map of the lowest of three stages, on the composite. -/
theorem extendAbove_blockArrowIso {n m₁ m₂ c : ℕ} {x x' : TowerStage} (y z : TowerStage)
    (hx : towerAfter n [x] = m₁) (hx' : towerAfter n [x'] = m₁) (hy : towerAfter m₁ [y] = m₂)
    (hz : towerAfter m₂ [z] = c) (hyz : towerAfter m₁ [y, z] = c)
    (h : towerAfter n [x, y, z] = c) (h' : towerAfter n [x', y, z] = c)
    (f : towerArrow k n [x] hx ⟶ towerArrow k n [x'] hx') :
    extendAbove [y, z] hx hx' hyz h h' f ≫ (blockArrowIso x' y z hx' hy hz hyz h').hom =
      (blockArrowIso x y z hx hy hz hyz h).hom ≫ f ▷ _ := by
  simp only [extendAbove, blockArrowIso, joinIso_single, Iso.trans_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← whisker_exchange]

/-- A map of the highest of three stages, on the composite. -/
theorem extendBelow_blockArrowIso {n m₁ m₂ c : ℕ} (x y : TowerStage) {z z' : TowerStage}
    (hx : towerAfter n [x] = m₁) (hy : towerAfter m₁ [y] = m₂) (hz : towerAfter m₂ [z] = c)
    (hz' : towerAfter m₂ [z'] = c) (hxy : towerAfter n [x, y] = m₂)
    (hyz : towerAfter m₁ [y, z] = c) (hyz' : towerAfter m₁ [y, z'] = c)
    (h : towerAfter n [x, y, z] = c) (h' : towerAfter n [x, y, z'] = c)
    (f : towerArrow k m₂ [z] hz ⟶ towerArrow k m₂ [z'] hz') :
    extendBelow [x, y] hxy hz hz' h h' f ≫ (blockArrowIso x y z' hx hy hz' hyz' h').hom =
      (blockArrowIso x y z hx hy hz hyz h).hom ≫
        towerArrow k n [x] hx ◁ towerArrow k m₁ [y] hy ◁ f := by
  have e := extendBelow_extendBelow (k := k) [x] [y] hx hy hz hz' hxy hyz hyz' h h' h h' f
  rw [eqToHom_refl, Category.id_comp] at e
  refine (congrArg (· ≫ _) (e.trans (Category.comp_id _)).symm).trans ?_
  simp only [extendBelow, blockArrowIso, joinIso_single, Iso.trans_hom, whiskerLeftIso_hom,
    Category.assoc, whiskerLeft_comp]
  erw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rfl

/-- **One map at all shifts.**  A map of blocks at one pair of shifts of the outer stages extends
to a family over all pairs, with the same differences, commuting with the dots at the points
below the lowest stage and above the highest. -/
theorem exists_shiftFamily {n m₁ m₂ m₁' m₂' c : ℕ} (hₓ hz : ℤ) {w w' v v' : List PlanarPiece}
    {y y' : TowerStage} (ε ε' s₀ s₀' : ℤ)
    (hw : wordAfter n w = m₁) (hy : towerAfter m₁ [y] = m₂) (hv : wordAfter m₂ v = c)
    (hw' : wordAfter n w' = m₁') (hy' : towerAfter m₁' [y'] = m₂') (hv' : wordAfter m₂' v' = c)
    (hxy : ∀ s, towerAfter n [(hₓ, s, w), y] = m₂)
    (hxy' : ∀ s, towerAfter n [(hₓ, s, w'), y'] = m₂')
    (hyz : ∀ s', towerAfter m₁ [y, (hz, s', v)] = c)
    (hyz' : ∀ s', towerAfter m₁' [y', (hz, s', v')] = c)
    (hB : ∀ s s', towerAfter n [(hₓ, s, w), y, (hz, s', v)] = c)
    (hB' : ∀ s s', towerAfter n [(hₓ, s, w'), y', (hz, s', v')] = c)
    (G₀ : towerArrow k n [(hₓ, s₀, w), y, (hz, s₀', v)] (hB s₀ s₀') ⟶
      towerArrow k n [(hₓ, s₀ + ε, w'), y', (hz, s₀' + ε', v')] (hB' _ _)) :
    ∃ G : ∀ s s' t t' : ℤ, t = s + ε → t' = s' + ε' →
      (towerArrow k n [(hₓ, s, w), y, (hz, s', v)] (hB s s') ⟶
        towerArrow k n [(hₓ, t, w'), y', (hz, t', v')] (hB' t t')),
      G s₀ s₀' _ _ rfl rfl = G₀ ∧
      (G₀ ≠ 0 → ∀ s s' t t' e e', G s s' t t' e e' ≠ 0) ∧
      (∀ (p : Fin n) s s' t t' e e' e₂,
        extendAbove (B := [(hₓ, s, w)]) (B' := [(hₓ, s + 2, w)]) [y, (hz, s', v)] hw hw (hyz s')
            (hB s s') (hB (s + 2) s')
            (stageDot hₓ s w hw (Fin.castAdd m₁ p)) ≫ G (s + 2) s' (t + 2) t' e₂ e' =
          G s s' t t' e e' ≫ extendAbove (B := [(hₓ, t, w')]) (B' := [(hₓ, t + 2, w')])
            [y', (hz, t', v')] hw' hw' (hyz' t') (hB' t t')
            (hB' (t + 2) t') (stageDot hₓ t w' hw' (Fin.castAdd m₁' p))) ∧
      ∀ (p : Fin c) s s' t t' e e' e₂,
        extendBelow (B := [(hz, s', v)]) (B' := [(hz, s' + 2, v)]) [(hₓ, s, w), y] (hxy s) hv hv
            (hB s s') (hB s (s' + 2))
            (stageDot hz s' v hv (boundaryEquiv m₂ c (Sum.inr p))) ≫
              G s (s' + 2) t (t' + 2) e e₂ =
          G s s' t t' e e' ≫ extendBelow (B := [(hz, t', v')]) (B' := [(hz, t' + 2, v')])
            [(hₓ, t, w'), y'] (hxy' t) hv' hv' (hB' t t')
            (hB' t (t' + 2)) (stageDot hz t' v' hv' (boundaryEquiv m₂' c (Sum.inr p))) := by
  -- the outer stages as shifted strands beside inner parts
  let α (s : ℤ) := stageBelowIso (k := k) hₓ s w hw
  let γ (s' : ℤ) := stageAboveIso (k := k) hz s' v hv
  let α' (s t : ℤ) (e : t = s + ε) :
      towerArrow k n [(hₓ, t, w')] hw' ≅
        strandsArrow k n hₓ s ≫ strandsArrow k n 0 ε ≫ wordArrow k n w' hw' :=
    stageBelowIso hₓ t w' hw' ≪≫ whiskerRightIso (strandsAddIso n hₓ s ε e) _ ≪≫ α_ _ _ _
  let γ' (s' t' : ℤ) (e : t' = s' + ε') :
      towerArrow k m₂' [(hz, t', v')] hv' ≅
        (wordArrow k m₂' v' hv' ≫ strandsArrow k c 0 ε') ≫ strandsArrow k c hz s' :=
    stageAboveIso hz t' v' hv' ≪≫ whiskerLeftIso _ (strandsAddAboveIso c hz s' ε' e) ≪≫
      (α_ _ _ _).symm
  let B (s s' : ℤ) := blockArrowIso (k := k) (hₓ, s, w) y (hz, s', v) hw hy hv (hyz s') (hB s s')
  let B' (t t' : ℤ) :=
    blockArrowIso (k := k) (hₓ, t, w') y' (hz, t', v') hw' hy' hv' (hyz' t') (hB' t t')
  obtain ⟨η, hη⟩ := (windowConj_bijective (α s₀) (γ s₀') (α' s₀ _ rfl) (γ' s₀' _ rfl)
    (fun P P' => bijective_strands_whiskerLeft hₓ s₀ P P')
    (fun P P' => bijective_strands_whiskerRight hz s₀' P P')).2
    ((B s₀ s₀').inv ≫ G₀ ≫ (B' _ _).hom)
  refine ⟨fun s s' t t' e e' =>
    (B s s').hom ≫ windowConj (α s) (γ s') (α' s t e) (γ' s' t' e') η ≫ (B' t t').inv,
    ?_, fun h s s' t t' e e' hz0 => h ?_, fun p s s' t t' e e' e₂ => ?_,
    fun p s s' t t' e e' e₂ => ?_⟩
  · simp [hη]
  · have e0 : windowConj (α s) (γ s') (α' s t e) (γ' s' t' e') η = 0 := by
      rw [← cancel_epi (B s s').hom, ← cancel_mono (B' t t').inv, Category.assoc]
      exact hz0.trans (by simp)
    have h0 : η = 0 := (windowConj_bijective (α s) (γ s') (α' s t e) (γ' s' t' e')
      (fun P P' => bijective_strands_whiskerLeft hₓ s P P')
      (fun P P' => bijective_strands_whiskerRight hz s' P P')).1 (e0.trans (by simp [windowConj]))
    rw [← cancel_epi (B s₀ s₀').inv, ← cancel_mono (B' _ _).hom, Category.assoc, ← hη, h0]
    simp [windowConj]
  · refine square_conj (extendAbove_blockArrowIso (x := (hₓ, s, w)) (x' := (hₓ, s + 2, w)) y
      (hz, s', v)
      hw hw hy hv _ _ _ _)
      (extendAbove_blockArrowIso (x := (hₓ, t, w')) (x' := (hₓ, t + 2, w')) y' (hz, t', v')
        hw' hw' hy' hv' _ _ _ _)
      (whiskerRight_windowConj (δ := strandsDot p hₓ s) _ _ _ _ _ _ η
        (stageDot_below hₓ s w hw p) ?_)
    simp only [α', Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    refine (reassoc_of% (stageDot_below (k := k) hₓ t w' hw' p)) _ |>.trans ?_
    refine congrArg (_ ≫ ·) ?_
    rw [← comp_whiskerRight_assoc, strandsDot_strandsAddIso p hₓ s ε e, comp_whiskerRight_assoc,
      associator_naturality_left]
  · refine square_conj (extendBelow_blockArrowIso (z := (hz, s', v)) (z' := (hz, s' + 2, v))
      (hₓ, s, w) y hw hy hv hv _ _ _ _ _ _)
      (extendBelow_blockArrowIso (z := (hz, t', v')) (z' := (hz, t' + 2, v'))
        (hₓ, t, w') y' hw' hy' hv' hv' _ _ _ _ _ _)
      (whiskerLeft_windowConj (δ := strandsDot p hz s') _ _ _ _ _ _ η
        (stageDot_above hz s' v hv p) ?_)
    simp only [γ', Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    refine (reassoc_of% (stageDot_above (k := k) hz t' v' hv' p)) _ |>.trans ?_
    refine congrArg (_ ≫ ·) ?_
    rw [← whiskerLeft_comp_assoc, strandsDot_strandsAddAboveIso p hz s' ε' e',
      whiskerLeft_comp_assoc, associator_inv_naturality_right]

end FoamCat

end
