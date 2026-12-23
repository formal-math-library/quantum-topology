import Canon.Lemmas.InfinityCat.SpanDiagram.InsertionSquares
import Canon.Lemmas.InfinityCat.SpanDiagram.UniversalSquares

/-!
# Pushed squares of tuples keep universal arrows

Let an entrywise functor of tuples have right adjoints for all maps of entries and the projection
formula.  If a square of tuples over vertical maps that fix positions keeps universal arrows,
then so does its push along semi-inert maps: over a target position the live positions are those
of the square and the units contribute by the projection formula.

## Main results

* `InfinityCat.PointedTuple.fixesPositions_insertMap`.
* `InfinityCat.PointedTuple.IsEntrywise.keepsHomUniversal_insertMap`.
-/

universe u v w

open CategoryTheory Limits SSet Simplicial Opposite
open SSet.Truncated (mapHomotopyCategory)

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C] {one : C} (hone : IsTerminal one)
  {X X' : PointedTuple C} {d : FinPtd.{w}} {s : X.index ⟶ d} {s' : X'.index ⟶ d}
  (hs : FinPtd.IsSemiInert s) (hs' : FinPtd.IsSemiInert s') {b : X ⟶ X'} (hb : FixesPositions b)
  (hw : s ≫ 𝟙 d = b.index ≫ s')

/-- The push of a map that fixes positions over an identity fixes positions. -/
theorem fixesPositions_insertMap : FixesPositions (insertMap hone b hs hs' (𝟙 d) hw) :=
  ⟨rfl, rfl⟩

include hone in
/-- A map between units is invertible. -/
theorem isIso_of_eq_one {A A' : C} (hA : A = one) (hA' : A' = one) (g : A ⟶ A') : IsIso g := by
  subst hA hA'
  rw [hone.hom_ext g (𝟙 _)]
  infer_instance

include hw in
/-- The preimage of a live position moves to that of its image. -/
theorem exists_preimage_of_fixesPositions {i : Fin X.index.card} {j : Fin d.card}
    (h : s i = some j) : ∃ i', b.index i = some i' ∧ s' i' = some j :=
  exists_preimage b (𝟙 d) hw h rfl

include hb hw in
/-- A map that fixes positions does not change which positions are live. -/
theorem live_iff {j : Fin d.card} : (∃ i, s i = some j) ↔ ∃ i', s' i' = some j := by
  refine ⟨fun ⟨i, hi⟩ => (exists_preimage_of_fixesPositions hw hi).imp fun _ h => h.2,
    fun ⟨i', hi'⟩ => ?_⟩
  obtain ⟨i, hi⟩ := hb.exists_index.2.1 i'
  have e : (s i).bind some = (b.index i).bind s' := congrFun hw i
  rw [Option.bind_fun_some, hi, Option.bind_some, hi'] at e
  exact ⟨i, e⟩

include hb in
/-- A unit stays a unit. -/
theorem entry_eq_one {j : Fin d.card} (h : ∀ i, s i ≠ some j)
    (hw : s ≫ 𝟙 d = b.index ≫ s') :
    (insert one X s).obj j = one ∧ (insert one X' s').obj j = one :=
  ⟨insertEntry_eq_one one h, insertEntry_eq_one one fun i' hi' =>
    (Exists.elim ((live_iff hb hw).2 ⟨i', hi'⟩) h).elim⟩

include hb in
/-- There and back through the live positions commutes with pushed maps. -/
theorem fromInsert_toInsert_natural :
    (fromInsert one hs ≫ toInsert one hs) ≫ insertMap hone b hs hs' (𝟙 d) hw =
      insertMap hone b hs hs' (𝟙 d) hw ≫ fromInsert one hs' ≫ toInsert one hs' := by
  refine Hom.ext' (funext fun j => ?_) fun j j' h h' => ?_
  · refine ((comp_index _ _ j).trans (Option.bind_fun_some _)).trans
      (Eq.trans ?_ (comp_index _ _ j).symm)
    by_cases hj : ∃ i, s i = some j
    · obtain ⟨i', hi'⟩ := (live_iff hb hw).1 hj
      obtain ⟨i, hi⟩ := hj
      exact (fromInsert_comp_toInsert_index hs hi).trans
        (fromInsert_comp_toInsert_index hs' hi').symm
    · exact (fromInsert_comp_toInsert_index_eq_none hs fun i hi => hj ⟨i, hi⟩).trans
        (fromInsert_comp_toInsert_index_eq_none hs' fun i hi =>
          hj ((live_iff hb hw).2 ⟨i, hi⟩)).symm
  · obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1
      (show ((fromInsert one hs ≫ toInsert one hs).index j).bind some = some j' from h)
    obtain rfl := (of_fromInsert_comp_toInsert_index hs hl).1
    obtain rfl := Option.some.inj hl'
    have h₁ : (fromInsert one hs' ≫ toInsert one hs').index j = some j := h'
    refine (comp_map _ (insertMap hone b hs hs' (𝟙 d) hw) hl rfl h).trans (Eq.trans ?_
      (comp_map (insertMap hone b hs hs' (𝟙 d) hw) _ (j := j) rfl h₁ h').symm)
    rw [fromInsert_comp_toInsert_map hs hl rfl, fromInsert_comp_toInsert_map hs' h₁ rfl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

include hb in
/-- Onto the units commutes with pushed maps. -/
theorem keepUnits_natural :
    keepUnits one X s ≫ 𝟙 (unitsObj one d) =
      insertMap hone b hs hs' (𝟙 d) hw ≫ keepUnits one X' s' := by
  refine (Category.comp_id _).trans (Hom.ext' (funext fun j => ?_) fun j j' h h' => ?_)
  · refine Eq.trans ?_ (comp_index _ _ j).symm
    by_cases hj : ∃ i, s i = some j
    · exact (if_pos hj).trans (if_pos ((live_iff hb hw).1 hj)).symm
    · exact (if_neg hj).trans (if_neg (mt (live_iff hb hw).2 hj)).symm
  · by_cases hj : ∃ i, s i = some j
    · exact absurd ((if_pos hj).symm.trans h) (Option.some_ne_none _).symm
    · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => hj ⟨i, hi⟩) _ _

namespace IsEntrywise

variable {F : PointedTuple C ⥤ SSet.{u}} (hF : IsEntrywise F)

include hF hb

/-- The maps onto live positions keep universal arrows. -/
theorem keepsHomUniversal_toInsert :
    KeepsHomUniversal (F.map b) (F.map (insertMap hone b hs hs' (𝟙 d) hw))
      (F.map (toInsert one hs)) (F.map (toInsert one hs')) := by
  refine hF.keepsHomUniversal_of_inert (fixesPositions_insertMap hone hs hs' hw) fun j j' hij => ?_
  obtain rfl : j = j' := Option.some.inj hij
  have w : (toInsert one hs ≫ (insert one X s).inert j) ≫
      (constant 1).map ((insertMap hone b hs hs' (𝟙 d) hw).map j j hij).op =
      b ≫ toInsert one hs' ≫ (insert one X' s').inert j := by
    rw [Category.assoc, inert_natural (insertMap hone b hs hs' (𝟙 d) hw) hij
      fun _ h => Option.some.inj h, ← Category.assoc, toInsert_natural, Category.assoc]
  by_cases hj : ∃ i, s i = some j
  · obtain ⟨i, hi⟩ := hj
    obtain ⟨i', hbi, hi'⟩ := exists_preimage_of_fixesPositions hw hi
    have key : ∀ {T : PointedTuple C} {t : T.index ⟶ d} (ht : FinPtd.IsSemiInert t)
        {l : Fin T.index.card} (hl : t l = some j),
        ∃ h : (toInsert one ht ≫ (insert one T t).inert j).index l = some (0 : Fin 1),
          (∀ l', (toInsert one ht ≫ (insert one T t).inert j).index l' = some (0 : Fin 1) →
            l' = l) ∧ IsIso ((toInsert one ht ≫ (insert one T t).inert j).map l (0 : Fin 1) h) := by
      intro T t ht l hl
      have h : (toInsert one ht ≫ (insert one T t).inert j).index l = some (0 : Fin 1) :=
        (congrArg (fun o => Option.bind o ((insert one T t).inert j).index) hl).trans (if_pos rfl)
      refine ⟨h, fun l' h' => ?_, ?_⟩
      · obtain ⟨j', hj', hjj⟩ := Option.bind_eq_some_iff.1
          (show (t l').bind ((insert one T t).inert j).index = some (0 : Fin 1) from h')
        obtain rfl : j' = j := by
          by_contra hne
          exact Option.some_ne_none _ (hjj.symm.trans (if_neg hne))
        exact ht _ _ (hj'.trans hl.symm) fun hn => Option.some_ne_none _ (hj'.symm.trans hn)
      · rw [comp_map (toInsert one ht) ((insert one T t).inert j) hl (if_pos rfl) h]
        exact inferInstanceAs (IsIso (eqToHom rfl ≫ eqToHom (insertEntry_eq one ht hl)))
    obtain ⟨h₁, hu₁, hk₁⟩ := key hs hi
    obtain ⟨h₂, hu₂, hk₂⟩ := key hs' hi'
    exact hF.keepsHomUniversal_single hb _ w hbi h₁ hu₁ h₂ hu₂
  · have he := entry_eq_one (one := one) hb (fun i hi => hj ⟨i, hi⟩) hw
    have := isIso_of_eq_one hone he.2 he.1 ((insertMap hone b hs hs' (𝟙 d) hw).map j j hij)
    refine hF.keepsHomUniversal_none b _ (fun i => ?_) fun i => ?_
    · refine (comp_index _ _ i).trans ?_
      rcases hsi : s i with _ | l
      · exact congrArg (fun o => Option.bind o _) hsi
      · exact (congrArg (fun o => Option.bind o _) hsi).trans
          (if_neg fun e => hj ⟨i, hsi.trans (congrArg some e)⟩)
    · refine (comp_index _ _ i).trans ?_
      rcases hsi : s' i with _ | l
      · exact congrArg (fun o => Option.bind o _) hsi
      · exact (congrArg (fun o => Option.bind o _) hsi).trans
          (if_neg fun e => hj ((live_iff hb hw).2 ⟨i, hsi.trans (congrArg some e)⟩))

/-- There and back through the live positions keeps universal arrows. -/
theorem keepsHomUniversal_fromInsert_toInsert :
    KeepsHomUniversal (F.map (insertMap hone b hs hs' (𝟙 d) hw))
      (F.map (insertMap hone b hs hs' (𝟙 d) hw)) (F.map (fromInsert one hs ≫ toInsert one hs))
      (F.map (fromInsert one hs' ≫ toInsert one hs')) := by
  have hH := fixesPositions_insertMap hone hs hs' hw
  refine hF.keepsHomUniversal_of_inert hH fun j j' hij => ?_
  obtain rfl : j = j' := Option.some.inj hij
  have w : ((fromInsert one hs ≫ toInsert one hs) ≫ (insert one X s).inert j) ≫
      (constant 1).map ((insertMap hone b hs hs' (𝟙 d) hw).map j j hij).op =
      insertMap hone b hs hs' (𝟙 d) hw ≫
        (fromInsert one hs' ≫ toInsert one hs') ≫ (insert one X' s').inert j := by
    rw [Category.assoc, inert_natural (insertMap hone b hs hs' (𝟙 d) hw) hij
      fun _ h => Option.some.inj h, ← Category.assoc,
      fromInsert_toInsert_natural hone hs hs' hb hw]
    exact Category.assoc _ _ _
  have key : ∀ {T : PointedTuple C} {t : T.index ⟶ d} (ht : FinPtd.IsSemiInert t) {l : Fin d.card},
      ((fromInsert one ht ≫ toInsert one ht) ≫ (insert one T t).inert j).index l =
          some (0 : Fin 1) → l = j ∧ ∃ i, t i = some j := by
    intro T t ht l h'
    obtain ⟨j', hj', hjj⟩ := Option.bind_eq_some_iff.1
      (show ((fromInsert one ht ≫ toInsert one ht).index l).bind _ = some (0 : Fin 1) from h')
    obtain rfl : j' = j := by
      by_contra hne
      exact Option.some_ne_none _ (hjj.symm.trans (if_neg hne))
    obtain ⟨rfl, hi⟩ := of_fromInsert_comp_toInsert_index ht hj'
    exact ⟨rfl, hi⟩
  by_cases hj : ∃ i, s i = some j
  · obtain ⟨i', hi'⟩ := (live_iff hb hw).1 hj
    obtain ⟨i, hi⟩ := hj
    have key' : ∀ {T : PointedTuple C} {t : T.index ⟶ d} (ht : FinPtd.IsSemiInert t)
        {l : Fin T.index.card} (_ : t l = some j),
        ∃ h : ((fromInsert one ht ≫ toInsert one ht) ≫ (insert one T t).inert j).index j =
            some (0 : Fin 1),
          IsIso (((fromInsert one ht ≫ toInsert one ht) ≫ (insert one T t).inert j).map j
            (0 : Fin 1) h) := by
      intro T t ht l hl
      have hr := fromInsert_comp_toInsert_index (one := one) ht hl
      have h : ((fromInsert one ht ≫ toInsert one ht) ≫ (insert one T t).inert j).index j =
          some (0 : Fin 1) :=
        (congrArg (fun o => Option.bind o ((insert one T t).inert j).index) hr).trans (if_pos rfl)
      refine ⟨h, ?_⟩
      rw [comp_map _ ((insert one T t).inert j) hr (if_pos rfl) h,
        fromInsert_comp_toInsert_map ht hr rfl]
      exact inferInstanceAs (IsIso (eqToHom rfl ≫ 𝟙 ((insert one T t).obj j)))
    obtain ⟨h₁, hk₁⟩ := key' hs hi
    obtain ⟨h₂, hk₂⟩ := key' hs' hi'
    exact hF.keepsHomUniversal_single hH _ w (i := j) (j := j) hij h₁
      (fun _ h => (key hs h).1) h₂ fun _ h => (key hs' h).1
  · have he := entry_eq_one (one := one) hb (fun i hi => hj ⟨i, hi⟩) hw
    have := isIso_of_eq_one hone he.2 he.1 ((insertMap hone b hs hs' (𝟙 d) hw).map j j hij)
    refine hF.keepsHomUniversal_none _ _ (fun l => ?_) fun l => ?_ <;>
      refine Option.eq_none_iff_forall_not_mem.2 fun z hz => hj ?_ <;>
      obtain rfl : z = (0 : Fin 1) := Fin.fin_one_eq_zero z
    · exact (key hs hz).2
    · exact (live_iff hb hw).2 (key hs' hz).2

/-- The maps onto the units keep universal arrows. -/
theorem keepsHomUniversal_keepUnits :
    KeepsHomUniversal (F.map (insertMap hone b hs hs' (𝟙 d) hw)) (F.map (𝟙 (unitsObj one d)))
      (F.map (keepUnits one X s)) (F.map (keepUnits one X' s')) := by
  refine hF.keepsHomUniversal_of_inert ⟨rfl, rfl⟩ fun j j' hij => ?_
  obtain rfl : j = j' := Option.some.inj hij
  have hid : IsIso ((𝟙 (unitsObj one d) : unitsObj one d ⟶ _).map j j hij) :=
    isIso_of_eq_one hone rfl rfl _
  have w : (keepUnits one X s ≫ (unitsObj one d).inert j) ≫
      (constant 1).map ((𝟙 (unitsObj one d) : unitsObj one d ⟶ _).map j j hij).op =
      insertMap hone b hs hs' (𝟙 d) hw ≫ keepUnits one X' s' ≫ (unitsObj one d).inert j := by
    rw [Category.assoc, inert_natural (𝟙 (unitsObj one d)) hij fun _ h => Option.some.inj h,
      ← Category.assoc, keepUnits_natural hone hs hs' hb hw, Category.assoc]
  have key : ∀ {T : PointedTuple C} {t : T.index ⟶ d} {l : Fin d.card},
      (keepUnits one T t ≫ (unitsObj one d).inert j).index l = some (0 : Fin 1) →
        l = j ∧ ∀ i, t i ≠ some j := by
    intro T t l h'
    obtain ⟨j', hj', hjj⟩ := Option.bind_eq_some_iff.1
      (show ((keepUnits one T t).index l).bind _ = some (0 : Fin 1) from h')
    obtain rfl : j' = j := by
      by_contra hne
      exact Option.some_ne_none _ (hjj.symm.trans (if_neg hne))
    by_cases hl : ∃ i, t i = some l
    · exact absurd ((if_pos hl).symm.trans hj') (Option.some_ne_none _).symm
    · obtain rfl := Option.some.inj ((if_neg hl).symm.trans hj')
      exact ⟨rfl, fun i hi => hl ⟨i, hi⟩⟩
  by_cases hj : ∃ i, s i = some j
  · refine hF.keepsHomUniversal_none _ _ (fun l => ?_) fun l => ?_ <;>
      refine Option.eq_none_iff_forall_not_mem.2 fun z hz => ?_ <;>
      obtain rfl : z = (0 : Fin 1) := Fin.fin_one_eq_zero z
    · exact Exists.elim hj (key hz).2
    · exact Exists.elim ((live_iff hb hw).1 hj) (key hz).2
  · have key' : ∀ {T : PointedTuple C} {t : T.index ⟶ d} (_ : ∀ i, t i ≠ some j),
        ∃ h : (keepUnits one T t ≫ (unitsObj one d).inert j).index j = some (0 : Fin 1),
          IsIso ((keepUnits one T t ≫ (unitsObj one d).inert j).map j (0 : Fin 1) h) := by
      intro T t ht
      have h : (keepUnits one T t ≫ (unitsObj one d).inert j).index j = some (0 : Fin 1) :=
        (congrArg (fun o => Option.bind o ((unitsObj one d).inert j).index)
          (keepUnits_index ht)).trans (if_pos rfl)
      exact ⟨h, isIso_of_eq_one hone rfl (insertEntry_eq_one one ht) _⟩
    obtain ⟨h₁, hk₁⟩ := key' fun i hi => hj ⟨i, hi⟩
    obtain ⟨h₂, hk₂⟩ := key' fun i hi => hj ((live_iff hb hw).2 ⟨i, hi⟩)
    exact hF.keepsHomUniversal_single (fixesPositions_insertMap hone hs hs' hw) _ w
      (i := j) (j := j) rfl h₁ (fun _ h => (key h).1) h₂ fun _ h => (key h).1

/-- A map to one entry that sees units only keeps universal arrows when the map of the entry is
invertible. -/
theorem keepsHomUniversal_of_units {Z Z' : C} (m : Z' ⟶ Z) [IsIso m]
    {φ : insert one X s ⟶ (constant 1).obj (op Z)}
    {φ' : insert one X' s' ⟶ (constant 1).obj (op Z')}
    (hφ : ∀ i j, s i = some j → φ.index j = none)
    (hφ' : ∀ i j, s' i = some j → φ'.index j = none) :
    KeepsHomUniversal (F.map (insertMap hone b hs hs' (𝟙 d) hw)) (entryMap F m) (F.map φ)
      (F.map φ') := by
  have := fun T => hF.quasicategory T
  have key : ∀ {T : PointedTuple C} {t : T.index ⟶ d} {W : C}
      (ψ : insert one T t ⟶ (constant 1).obj (op W)),
      (∀ i j, t i = some j → ψ.index j = none) →
        ψ = keepUnits one T t ≫ fromUnits hone ψ W := by
    intro T t W ψ hψ
    refine Hom.ext' (funext fun j => ?_) fun j l h h' => ?_
    · refine Eq.trans ?_ (comp_index _ _ j).symm
      by_cases hj : ∃ i, t i = some j
      · obtain ⟨i, hi⟩ := hj
        exact (hψ i j hi).trans
          (congrArg (fun o => Option.bind o _) (keepUnits_index_eq_none hi)).symm
      · exact ((congrArg (fun o => Option.bind o _)
          (keepUnits_index fun i hi => hj ⟨i, hi⟩)).trans rfl).symm
    · by_cases hj : ∃ i, t i = some j
      · obtain ⟨i, hi⟩ := hj
        exact absurd ((hψ i j hi).symm.trans h) (Option.some_ne_none _).symm
      · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => hj ⟨i, hi⟩) _ _
  rw [key φ hφ, key φ' hφ', F.map_comp, F.map_comp]
  have := hF.isEquivalence_map_of_isIso (𝟙 (unitsObj one d))
  have := hF.isEquivalence_map_of_isIso ((constant 1).map m.op)
  refine KeepsHomUniversal.paste ?_ (hF.keepsHomUniversal_keepUnits hone hs hs' hb hw)
    KeepsHomUniversal.of_equivalences
  rw [← F.map_comp, ← F.map_comp, keepUnits_natural hone hs hs' hb hw]

end IsEntrywise

end InfinityCat.PointedTuple
