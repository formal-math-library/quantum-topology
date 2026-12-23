import Canon.Lemmas.InfinityCat.SpanDiagram.PushedSquare

/-!
# Pushes of squares that keep universal arrows keep them

Over a target position with a preimage the push of a square is the square at that position,
followed by the fold with what comes from the units; over the other positions it sees units only.

## Main results

* `InfinityCat.PointedTuple.IsEntrywise.keepsHomUniversal_insertMap`.
-/

universe u v w

open CategoryTheory Limits SSet Simplicial Opposite

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C] {one : C} (hone : IsTerminal one)

section Split

variable {X : PointedTuple C} {d : FinPtd.{w}} {s : X.index ⟶ d} {Z : C}
  (φ : insert one X s ⟶ (constant 1).obj (op Z)) {P : Fin 2 → C} (f₀ : P 0 ⟶ Z)

/-- The first part of a split is the map on the live positions. -/
theorem toPair_inert_zero (hs : FinPtd.IsSemiInert s) :
    toPair hone φ P f₀ ≫ inert (ofFn P) 0 =
      (fromInsert one hs ≫ toInsert one hs) ≫ φ ≫ (constant 1).map f₀.op := by
  classical
  refine Hom.ext' (funext fun j => ?_) fun j l h h' => ?_
  · refine (comp_index _ _ j).trans (Eq.trans ?_ (comp_index _ _ j).symm)
    by_cases hj : ∃ i, s i = some j
    · obtain ⟨i, hi⟩ := hj
      refine Eq.trans ?_
        (congrArg (fun o => Option.bind o _) (fromInsert_comp_toInsert_index hs hi)).symm
      refine Eq.trans ?_ (comp_index φ ((constant 1).map f₀.op) j).symm
      change ((φ.index j).map fun _ => pairIndex s j).bind _ = (φ.index j).bind some
      rw [show pairIndex s j = 0 from if_pos ⟨i, hi⟩, Option.bind_fun_some]
      cases φ.index j with
      | none => rfl
      | some l => exact (inert_index_self (ofFn P) 0 l).trans rfl
    · refine Eq.trans ?_ (congrArg (fun o => Option.bind o _)
        (fromInsert_comp_toInsert_index_eq_none hs fun i hi => hj ⟨i, hi⟩)).symm
      change ((φ.index j).map fun _ => pairIndex s j).bind _ = none
      rw [show pairIndex s j = 1 from if_neg hj]
      cases φ.index j <;> rfl
  obtain ⟨l₀, hl₀, hl⟩ := Option.bind_eq_some_iff.1
    (show ((fromInsert one hs ≫ toInsert one hs).index j).bind _ = some l from h')
  obtain ⟨rfl, i, hi⟩ := of_fromInsert_comp_toInsert_index hs hl₀
  obtain ⟨k, hk, hkl⟩ := Option.bind_eq_some_iff.1
    (show (φ.index j).bind some = some l from hl)
  obtain rfl := Option.some.inj hkl
  obtain rfl : k = (0 : Fin 1) := Fin.fin_one_eq_zero k
  have h₀ : (toPair hone φ P f₀).index j = some (0 : Fin 2) :=
    (congrArg (Option.map fun _ => pairIndex s j) hk).trans (congrArg some (if_pos ⟨i, hi⟩))
  refine (comp_map _ (inert (ofFn P) 0) h₀ (inert_index_self (ofFn P) 0 0) h).trans
    (Eq.trans ?_ (comp_map _ _ hl₀ hl h').symm)
  rw [toPair_map hone φ hi hk h₀, fromInsert_comp_toInsert_map hs hl₀ rfl,
    comp_map φ ((constant 1).map f₀.op) hk rfl hl]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The second part of a split sees no live position. -/
theorem toPair_inert_one_index {i : Fin X.index.card} {j : Fin d.card} (hi : s i = some j) :
    (toPair hone φ P f₀ ≫ inert (ofFn P) 1).index j = none := by
  classical
  refine (comp_index (toPair hone φ P f₀) (inert (ofFn P) 1) j).trans ?_
  change ((φ.index j).map fun _ => pairIndex s j).bind _ = none
  rw [show pairIndex s j = 0 from if_pos ⟨i, hi⟩]
  cases φ.index j <;> rfl

end Split

section Square

variable {X X' : PointedTuple C} {d : FinPtd.{w}} {s : X.index ⟶ d} {s' : X'.index ⟶ d}
  (hs : FinPtd.IsSemiInert s) (hs' : FinPtd.IsSemiInert s') {b : X ⟶ X'} (hb : FixesPositions b)
  (hw : s ≫ 𝟙 d = b.index ≫ s') {Y Y' : PointedTuple C} {d' : FinPtd.{w}} {t : Y.index ⟶ d'}
  {t' : Y'.index ⟶ d'} (ht : FinPtd.IsSemiInert t) (ht' : FinPtd.IsSemiInert t') {bY : Y ⟶ Y'}
  (hbY : FixesPositions bY) (hwY : t ≫ 𝟙 d' = bY.index ≫ t') {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {g : d ⟶ d'} (hwf : s ≫ g = f.index ≫ t) (hwf' : s' ≫ g = f'.index ≫ t')
  (wf : f ≫ bY = b ≫ f')

include wf in
/-- Pushed squares commute. -/
theorem insertMap_square :
    insertMap hone f hs ht g hwf ≫ insertMap hone bY ht ht' (𝟙 d') hwY =
      insertMap hone b hs hs' (𝟙 d) hw ≫ insertMap hone f' hs' ht' g hwf' := by
  have hc : s ≫ g ≫ 𝟙 d' = (f ≫ bY).index ≫ t' := by
    rw [← Category.assoc, hwf, Category.assoc]
    exact (congrArg (f.index ≫ ·) hwY).trans (Category.assoc f.index bY.index t').symm
  rw [← insertMap_comp hone f hs ht g hwf bY ht' (𝟙 d') hwY hc,
    ← insertMap_comp hone b hs hs' (𝟙 d) hw f' ht' g hwf' (by
      rw [Category.id_comp]
      exact ((congrArg (s ≫ ·) (Category.comp_id g).symm).trans hc).trans
        (congrArg (fun k => Hom.index k ≫ t') wf))]
  have key : ∀ (k k' : X ⟶ Y') (γ γ' : d ⟶ d') (h : s ≫ γ = k.index ≫ t')
      (h' : s ≫ γ' = k'.index ≫ t'), k = k' → γ = γ' →
      insertMap hone k hs ht' γ h = insertMap hone k' hs ht' γ' h' := by
    rintro k _ γ _ h h' rfl rfl
    rfl
  exact key _ _ _ _ _ _ wf ((Category.comp_id g).trans (Category.id_comp g).symm)

namespace IsEntrywise

variable {F : PointedTuple C ⥤ SSet.{u}} (hF : IsEntrywise F)
  (hadj : ∀ {A' A : C} (k : A' ⟶ A), hF.EntryHasRightAdjoint k)
  (hfold : ∀ {A' A : C} (k : A' ⟶ A), KeepsFoldLeft F k)

include hF hb hbY wf hadj hfold

/-- **Pushes of squares that keep universal arrows keep them.** -/
theorem keepsHomUniversal_insertMap
    (hk : KeepsHomUniversal (F.map b) (F.map bY) (F.map f) (F.map f')) :
    KeepsHomUniversal (F.map (insertMap hone b hs hs' (𝟙 d) hw))
      (F.map (insertMap hone bY ht ht' (𝟙 d') hwY)) (F.map (insertMap hone f hs ht g hwf))
      (F.map (insertMap hone f' hs' ht' g hwf')) := by
  have := fun T => hF.quasicategory T
  have hG := insertMap_square hone hs hs' hw ht ht' hwY hwf hwf' wf
  let H := insertMap hone b hs hs' (𝟙 d) hw
  have hH : FixesPositions H := fixesPositions_insertMap hone hs hs' hw
  have hHY : FixesPositions (insertMap hone bY ht ht' (𝟙 d') hwY) :=
    fixesPositions_insertMap hone ht ht' hwY
  refine hF.keepsHomUniversal_of_inert hHY fun j j' hij => ?_
  obtain rfl : j = j' := Option.some.inj hij
  let Z : C := (insert one Y t).obj j
  let Z' : C := (insert one Y' t').obj j
  let m : Z' ⟶ Z := (insertMap hone bY ht ht' (𝟙 d') hwY).map j j hij
  let φ : insert one X s ⟶ (constant 1).obj (op Z) :=
    insertMap hone f hs ht g hwf ≫ (insert one Y t).inert j
  let φ' : insert one X' s' ⟶ (constant 1).obj (op Z') :=
    insertMap hone f' hs' ht' g hwf' ≫ (insert one Y' t').inert j
  have w : φ ≫ (constant 1).map m.op = H ≫ φ' := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    rw [← hG, Category.assoc]
    exact congrArg (_ ≫ ·) (inert_natural (insertMap hone bY ht ht' (𝟙 d') hwY) hij
      fun _ h => Option.some.inj h)
  have hlive : ∀ {T U : PointedTuple C} {τ : T.index ⟶ d} {υ : U.index ⟶ d'} (k : T ⟶ U)
      (hτ : FinPtd.IsSemiInert τ) (hυ : FinPtd.IsSemiInert υ) (hk : τ ≫ g = k.index ≫ υ)
      {i : Fin T.index.card} {l : Fin d.card}, τ i = some l →
      (insertMap hone k hτ hυ g hk ≫ (insert one U υ).inert j).index l ≠ none →
        ∃ i', υ i' = some j := by
    intro T U τ υ k hτ hυ hk i l hl hne
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨l', hl', hj'⟩ := Option.bind_eq_some_iff.1
      (show (g l).bind ((insert one U υ).inert j).index = some z from hz)
    obtain rfl : l' = j := by
      by_contra hne'
      exact Option.some_ne_none _ (hj'.symm.trans (if_neg hne'))
    exact (exists_preimage k g hk hl hl').imp fun _ h => h.2
  by_cases hj : ∃ i, t i = some j
  swap
  · have he := entry_eq_one (one := one) hbY (fun i hi => hj ⟨i, hi⟩) hwY
    have : IsIso m := isIso_of_eq_one hone he.2 he.1 m
    exact hF.keepsHomUniversal_of_units hone hs hs' hb hw m
      (fun i l hl => by_contra fun hne => hj (hlive f hs ht hwf hl hne))
      (fun i l hl => by_contra fun hne =>
        hj ((live_iff hbY hwY).2 (hlive f' hs' ht' hwf' hl hne)))
  let u := toPair hone φ (fun _ => Z) (𝟙 Z)
  let u' := toPair hone φ' ![Z', Z] (𝟙 Z')
  let k₂ := pairFamily (P := ![Z', Z]) (Q := fun _ => Z) m (𝟙 Z)
  have hu : u ≫ collapse (fun _ : Fin 2 => 𝟙 Z) = φ :=
    toPair_collapse hone φ _ _ (Category.id_comp _)
  have hu' : u' ≫ collapse (pairFamily (P := fun _ => Z') (Q := ![Z', Z]) (𝟙 Z') m) = φ' :=
    toPair_collapse hone φ' _ _ (Category.id_comp _)
  have hφ : ∀ l, φ.index l = φ'.index l := fun l => by
    have e := congrFun (congrArg Hom.index w) l
    refine ((Option.bind_fun_some _).symm.trans e).trans ?_
    exact congrArg (fun o => Option.bind o φ'.index) (rfl : H.index l = some l)
  have hsq : u ≫ entries k₂ = H ≫ u' := by
    refine Hom.ext' (funext fun l => ?_) fun l r h h' => ?_
    · refine ((comp_index _ _ l).trans (Option.bind_fun_some _)).trans
        (Eq.trans ?_ (comp_index _ _ l).symm)
      change (φ.index l).map _ = (φ'.index l).map _
      rw [hφ l]
      refine congrArg (fun z : Fin 2 => (φ'.index l).map fun _ => z) ?_
      by_cases hl : ∃ i, s i = some l
      · exact (if_pos hl).trans (if_pos ((live_iff hb hw).1 hl)).symm
      · exact (if_neg hl).trans (if_neg (mt (live_iff hb hw).2 hl)).symm
    · by_cases hl : ∃ i, s i = some l
      swap
      · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => hl ⟨i, hi⟩) _ _
      obtain ⟨i', hi'⟩ := (live_iff hb hw).1 hl
      obtain ⟨i, hi⟩ := hl
      obtain ⟨z, hz, hzr⟩ := Option.bind_eq_some_iff.1
        (show (u.index l).bind some = some r from h)
      obtain rfl := Option.some.inj hzr
      obtain ⟨z₀, hz₀, hz₁⟩ := Option.map_eq_some_iff.1 hz
      obtain rfl : z₀ = (0 : Fin 1) := Fin.fin_one_eq_zero z₀
      obtain rfl : (0 : Fin 2) = z := (if_pos ⟨i, hi⟩).symm.trans hz₁
      have hz' : φ'.index l = some (0 : Fin 1) := (hφ l).symm.trans hz₀
      have hu₀ : u'.index l = some (0 : Fin 2) :=
        (congrArg (Option.map fun _ => pairIndex s' l) hz').trans
          (congrArg some (if_pos ⟨i', hi'⟩))
      refine (comp_map u (entries k₂) hz rfl h).trans
        (Eq.trans ?_ (comp_map H u' rfl hu₀ h').symm)
      have key : ∀ (x y : insert one X s ⟶ (constant 1).obj (op Z')) (_ : x = y)
          (hx : x.index l = some (0 : Fin 1)) (hy : y.index l = some (0 : Fin 1)),
          x.map l (0 : Fin 1) hx = y.map l (0 : Fin 1) hy := by
        rintro x _ rfl hx hy
        rfl
      have hc : (φ ≫ (constant 1).map m.op).index l = some (0 : Fin 1) :=
        (congrArg (fun o => Option.bind o _) hz₀).trans rfl
      have e := key _ _ w hc (w ▸ hc)
      rw [comp_map φ ((constant 1).map m.op) hz₀ rfl hc,
        comp_map H φ' rfl hz' (w ▸ hc)] at e
      rw [toPair_map hone φ hi hz₀ hz, toPair_map hone φ' hi' hz' hu₀]
      exact ((congrArg (fun q => q ≫ 𝟙 Z ≫ φ.map l (0 : Fin 1) hz₀) (Category.id_comp m)).trans
        ((congrArg (m ≫ ·) (Category.id_comp _)).trans e)).trans
          (congrArg (· ≫ H.map l l rfl) (Category.id_comp _)).symm
  change KeepsHomUniversal (F.map H) (entryMap F m) (F.map φ) (F.map φ')
  rw [← hu, ← hu', F.map_comp, F.map_comp]
  refine KeepsHomUniversal.paste ?_ (hF.keepsHomUniversal_of_inert (fixesPositions_entries k₂)
    fun r r' hr => ?_) (hfold m)
  · rw [← F.map_comp, ← F.map_comp, hsq]
  obtain rfl : r = r' := Option.some.inj hr
  rw [entries_map k₂ r hr]
  clear hr
  revert r
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · -- the live positions
    have h₀ : u ≫ inert (ofFn fun _ : Fin 2 => Z) 0 =
        (fromInsert one hs ≫ toInsert one hs) ≫ φ :=
      (toPair_inert_zero hone φ _ hs).trans (congrArg (_ ≫ ·)
        ((congrArg (φ ≫ ·) ((constant 1).map_id (op Z))).trans (Category.comp_id φ)))
    have h₀' : u' ≫ inert (ofFn ![Z', Z]) 0 =
        (fromInsert one hs' ≫ toInsert one hs') ≫ φ' :=
      (toPair_inert_zero hone φ' _ hs').trans (congrArg (_ ≫ ·)
        ((congrArg (φ' ≫ ·) ((constant 1).map_id (op Z'))).trans (Category.comp_id φ')))
    refine (congrArg₂ (KeepsHomUniversal (F.map H) (entryMap F m))
      ((congrArg F.map h₀).trans (F.map_comp _ _))
      ((congrArg F.map h₀').trans (F.map_comp _ _))).mpr ?_
    have hterm := hF.hasTerminalArrows_map hb fun _ _ _ => hadj _
    have hT := toInsert_natural hs hone b hs' (𝟙 d) hw
    have hY : FixesPositions bY := hbY
    refine KeepsHomUniversal.cancel (b₀ := F.map b) (fun d₀ => ?_) (p := F.map (fromInsert one hs'))
      (F.map_comp _ _) ?_ ?_ ?_ (hF.keepsHomUniversal_toInsert hone hs hs' hb hw)
      (hF.keepsHomUniversal_fromInsert_toInsert hone hs hs' hb hw) ?_
    · obtain ⟨c, α, h₁, h₀, hα⟩ := hterm d₀
      exact ⟨c, Edge.mk α h₁ h₀, IsTerminalArrow.isHomUniversal hterm _ hα⟩
    · rw [← F.map_comp, ← F.map_comp, hT]
    · rw [← F.map_comp, ← F.map_comp, fromInsert_toInsert_natural hone hs hs' hb hw]
    · exact (F.map_comp _ _).symm.trans ((congrArg F.map w.symm).trans (F.map_comp _ _))
    have e₁ : toInsert one hs ≫ φ = f ≫ toInsert one ht ≫ (insert one Y t).inert j := by
      rw [← Category.assoc, toInsert_natural hs hone f ht g hwf, Category.assoc]
    have e₂ : toInsert one hs' ≫ φ' = f' ≫ toInsert one ht' ≫ (insert one Y' t').inert j := by
      rw [← Category.assoc, toInsert_natural hs' hone f' ht' g hwf', Category.assoc]
    refine (congrArg₂ (KeepsHomUniversal (F.map b) (entryMap F m))
      (((F.map_comp _ _).symm.trans (congrArg F.map e₁)).trans (F.map_comp _ _))
      (((F.map_comp _ _).symm.trans (congrArg F.map e₂)).trans (F.map_comp _ _))).mpr ?_
    refine KeepsHomUniversal.paste (by rw [← F.map_comp, ← F.map_comp, wf]) hk ?_
    rw [F.map_comp, F.map_comp]
    refine KeepsHomUniversal.paste ?_ (hF.keepsHomUniversal_toInsert hone ht ht' hY hwY)
      (hF.keepsHomUniversal_inert hHY hij)
    rw [← F.map_comp, ← F.map_comp, toInsert_natural ht hone bY ht' (𝟙 d') hwY]
  · -- the units
    exact hF.keepsHomUniversal_of_units hone hs hs' hb hw (𝟙 Z)
      (fun _ _ hi => toPair_inert_one_index hone φ _ hi)
      fun _ _ hi => toPair_inert_one_index hone φ' _ hi

end IsEntrywise

end Square

end InfinityCat.PointedTuple
