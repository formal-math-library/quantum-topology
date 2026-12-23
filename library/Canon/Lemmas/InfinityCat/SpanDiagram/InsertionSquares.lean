import Canon.Lemmas.InfinityCat.SpanDiagram.TupleInsertion
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleSquares

/-!
# A pushed map of tuples through live positions and units

Along a semi-inert map a tuple maps onto the live positions of its push and the push back onto
the tuple.  A map from a push to one entry factors through the pair of what it does on the live
positions and what it does on the units.

## Main definitions and results

* `InfinityCat.PointedTuple.toInsert`, `InfinityCat.PointedTuple.fromInsert`,
  `InfinityCat.PointedTuple.keepUnits`, `InfinityCat.PointedTuple.fromUnits`.
* `InfinityCat.PointedTuple.toPair`, `InfinityCat.PointedTuple.toPair_collapse`.
-/

universe v w

open CategoryTheory Limits Opposite

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C] {one : C}

section Live

variable {X Y : PointedTuple C} {d d' : FinPtd.{w}} {s : X.index ⟶ d} {s' : Y.index ⟶ d'}
  (hs : FinPtd.IsSemiInert s)

variable (one) in
/-- The tuple maps onto the live positions of its push. -/
noncomputable def toInsert : X ⟶ insert one X s where
  index := s
  map _ _ h := eqToHom (insertEntry_eq one hs h)

open Classical in
variable (one) in
/-- A push maps back onto the tuple through its live positions. -/
noncomputable def fromInsert : insert one X s ⟶ X where
  index j := if h : ∃ i, s i = some j then some h.choose else none
  map j i h := eqToHom (by
    have hj : ∃ i, s i = some j := by
      by_contra hj
      simp [dif_neg hj] at h
    rw [dif_pos hj] at h
    obtain rfl := Option.some.inj h
    exact (insertEntry_eq one hs hj.choose_spec).symm)

/-- Back from a live position lies its preimage. -/
theorem fromInsert_index {i : Fin X.index.card} {j : Fin d.card} (h : s i = some j) :
    (fromInsert one hs).index j = some i := by
  have hj : ∃ i, s i = some j := ⟨i, h⟩
  refine (dif_pos hj).trans (congrArg some ?_)
  exact (hs _ _ (hj.choose_spec.trans h.symm)
    fun hn => Option.some_ne_none _ (hj.choose_spec.symm.trans hn))

/-- There and back is the identity on the live positions. -/
theorem fromInsert_comp_toInsert_index {i : Fin X.index.card} {j : Fin d.card}
    (h : s i = some j) : ((fromInsert one hs) ≫ toInsert one hs).index j = some j :=
  (congrArg (fun o => Option.bind o s) (fromInsert_index hs h)).trans h

/-- There and back kills the units. -/
theorem fromInsert_comp_toInsert_index_eq_none {j : Fin d.card} (h : ∀ i, s i ≠ some j) :
    ((fromInsert one hs) ≫ toInsert one hs).index j = none :=
  congrArg (fun o => Option.bind o s) (dif_neg fun ⟨i, hi⟩ => h i hi)

/-- There and back sees only live positions, and fixes them. -/
theorem of_fromInsert_comp_toInsert_index {j j' : Fin d.card}
    (h : ((fromInsert one hs) ≫ toInsert one hs).index j = some j') :
    j = j' ∧ ∃ i, s i = some j := by
  by_cases hj : ∃ i, s i = some j
  · obtain ⟨i, hi⟩ := hj
    exact ⟨Option.some.inj ((fromInsert_comp_toInsert_index hs hi).symm.trans h), i, hi⟩
  · exact absurd ((fromInsert_comp_toInsert_index_eq_none hs fun i hi => hj ⟨i, hi⟩).symm.trans h)
      (Option.some_ne_none _).symm

/-- There and back keeps the entries. -/
theorem fromInsert_comp_toInsert_map {j j' : Fin d.card}
    (h : ((fromInsert one hs) ≫ toInsert one hs).index j = some j') (e : j = j') :
    ((fromInsert one hs) ≫ toInsert one hs).map j j' h =
      eqToHom (congrArg (insertEntry one X s) e.symm) := by
  obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1
    (show ((fromInsert one hs).index j).bind s = some j' from h)
  subst e
  rw [comp_map (fromInsert one hs) (toInsert one hs) hi hi' h]
  exact eqToHom_trans (insertEntry_eq one hs hi') (insertEntry_eq one hs hi').symm

variable (hone : IsTerminal one) (f : X ⟶ Y) (hs' : FinPtd.IsSemiInert s') (g : d ⟶ d')
  (hw : s ≫ g = f.index ≫ s')

/-- Maps onto live positions commute with pushed maps. -/
theorem toInsert_natural :
    toInsert one hs ≫ insertMap hone f hs hs' g hw = f ≫ toInsert one hs' := by
  refine Hom.ext' hw fun i j' h h' => ?_
  obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 (show (s i).bind g = some j' from h)
  obtain ⟨i', hi', hs'i⟩ := exists_preimage f g hw hj hj'
  rw [comp_map (toInsert one hs) (insertMap hone f hs hs' g hw) hj hj' h,
    comp_map f (toInsert one hs') hi' hs'i h']
  change insertMapEntry hone f hs hs' g hw j j' hj' ≫ eqToHom (insertEntry_eq one hs hj) =
    eqToHom (insertEntry_eq one hs' hs'i) ≫ f.map i i' hi'
  rw [insertMapEntry_eq hone f hs hs' g hw hj hi' hs'i hj']
  simp

variable (one X s) in
open Classical in
/-- A push maps onto the tuple of units on its positions without preimage. -/
noncomputable def keepUnits : insert one X s ⟶ unitsObj one d where
  index j := if ∃ i, s i = some j then none else some j
  map j j' h := eqToHom (by
    by_cases hj : ∃ i, s i = some j
    · exact absurd ((if_pos hj).symm.trans h) (Option.some_ne_none _).symm
    · obtain rfl := Option.some.inj ((if_neg hj).symm.trans h)
      exact (insertEntry_eq_one one fun i hi => hj ⟨i, hi⟩).symm)

/-- A unit stays where it is. -/
theorem keepUnits_index {j : Fin d.card} (h : ∀ i, s i ≠ some j) :
    (keepUnits one X s).index j = some j :=
  if_neg fun ⟨i, hi⟩ => h i hi

/-- Live positions are forgotten. -/
theorem keepUnits_index_eq_none {i : Fin X.index.card} {j : Fin d.card} (h : s i = some j) :
    (keepUnits one X s).index j = none :=
  if_pos ⟨i, h⟩

end Live

section Collapse

variable (hone : IsTerminal one) {X : PointedTuple C} {d : FinPtd.{w}} {s : X.index ⟶ d} {Z : C}
  (φ : insert one X s ⟶ (constant 1).obj (op Z))

/-- What a map from a push to one entry does on the units, from the tuple of units. -/
def fromUnits (Z' : C) : unitsObj one d ⟶ (constant 1).obj (op Z') where
  index := φ.index
  map _ _ _ := hone.from Z'

open Classical in
/-- The position in the pair of a position: the first if live, the second otherwise. -/
noncomputable def pairIndex (s : X.index ⟶ d) (j : Fin d.card) : Fin 2 :=
  if ∃ i, s i = some j then 0 else 1

open Classical in
/-- A map from a push to one entry, split over live positions and units. -/
noncomputable def toPair (P : Fin 2 → C) (f₀ : P 0 ⟶ Z) : insert one X s ⟶ ofFn P where
  index j := (φ.index j).map fun _ => pairIndex s j
  map j r h :=
    if hj : ∃ i, s i = some j then
      have hr : r = (0 : Fin 2) ∧ φ.index j = some (0 : Fin 1) := by
        obtain ⟨l, hl, hlr⟩ := Option.map_eq_some_iff.1 h
        exact ⟨hlr.symm.trans (if_pos hj), hl.trans (congrArg some (Fin.fin_one_eq_zero l))⟩
      eqToHom (congrArg P hr.1) ≫ f₀ ≫ φ.map j (0 : Fin 1) hr.2
    else
      hone.from _ ≫ eqToHom (insertEntry_eq_one one fun i hi => hj ⟨i, hi⟩).symm

/-- On a live position the split is the map. -/
theorem toPair_map {P : Fin 2 → C} {f₀ : P 0 ⟶ Z} {i : Fin X.index.card} {j : Fin d.card}
    (hj : s i = some j) (hφ : φ.index j = some (0 : Fin 1))
    (h : (toPair hone φ P f₀).index j = some (0 : Fin 2)) :
    (toPair hone φ P f₀).map j (0 : Fin 2) h = f₀ ≫ φ.map j (0 : Fin 1) hφ :=
  (dif_pos (show ∃ i, s i = some j from ⟨i, hj⟩)).trans (Category.id_comp _)

/-- A map from a push to one entry is the collapse of its split. -/
theorem toPair_collapse {P : Fin 2 → C} (f₀ : P 0 ⟶ Z) (k : ∀ r, Z ⟶ P r) (hk : k 0 ≫ f₀ = 𝟙 Z) :
    toPair hone φ P f₀ ≫ collapse k = φ := by
  classical
  refine Hom.ext' (funext fun j => ?_) fun j l h h' => ?_
  · refine (comp_index _ _ j).trans ?_
    cases hφ : φ.index j with
    | none => exact congrArg (fun o => (Option.map (fun _ => pairIndex s j) o).bind _) hφ
    | some l =>
      exact (congrArg (fun o => (Option.map (fun _ => pairIndex s j) o).bind _) hφ).trans
        (congrArg some (Fin.fin_one_eq_zero l).symm)
  obtain rfl : l = (0 : Fin 1) := Fin.fin_one_eq_zero l
  by_cases hj : ∃ i, s i = some j
  · obtain ⟨i, hi⟩ := hj
    have h₀ : (toPair hone φ P f₀).index j = some (0 : Fin 2) :=
      (congrArg (Option.map fun _ => pairIndex s j) h').trans (congrArg some (if_pos ⟨i, hi⟩))
    rw [comp_map _ _ h₀ rfl h, toPair_map hone φ hi h' h₀]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk)).trans (Category.id_comp _)
  · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => hj ⟨i, hi⟩) _ _

end Collapse

end InfinityCat.PointedTuple
