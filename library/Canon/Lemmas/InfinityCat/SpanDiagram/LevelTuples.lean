import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleInsertion
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations

/-!
# The tuples between a pushed entry and a constant tuple

For a terminal object and a map back `e : Y ⟶ X₀` the pointed sets with a marked point and a level
have tuples: at the level `0` the entry `X₀` at the marked point and units elsewhere, at the level
`1` the entry `Y` everywhere.  They form a functor which on the sets marked at the base point
compares the tuples of units with the constant tuples.

## Main definitions and results

* `InfinityCat.PointedTuple.everywhere Y`: the constant tuples.
* `InfinityCat.PointedTuple.levelTuples hone e`: the tuples by levels.
* `InfinityCat.PointedTuple.nullMarked`: the pointed sets marked at the base point.
* `InfinityCat.PointedTuple.levelTuples_nullMarked`, `InfinityCat.PointedTuple.levelTuples_zero`,
  `InfinityCat.PointedTuple.levelTuples_one`: the parts of the tuples by levels.
-/

universe v w t t'

open CategoryTheory Limits Opposite

noncomputable section

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C]

/-- The tuples with the same entry at every point. -/
def everywhere (Y : C) : FinPtd.{w} ⥤ PointedTuple C where
  obj d := ⟨d, fun _ => Y⟩
  map g := ⟨g, fun _ _ _ => 𝟙 Y⟩
  map_id _ := Hom.ext' rfl fun _ _ _ _ => rfl
  map_comp {a b c} g g' := Hom.ext' rfl fun i k h h' => by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 (show (g i).bind g' = some k from h)
    refine Eq.trans ?_ (Hom.comp_map (X := ⟨a, fun _ => Y⟩) (Y := ⟨b, fun _ => Y⟩)
      (Z := ⟨c, fun _ => Y⟩) ⟨g, fun _ _ _ => 𝟙 Y⟩ ⟨g', fun _ _ _ => 𝟙 Y⟩ hj hk h').symm
    exact (Category.id_comp _).symm

/-- The pointed sets marked at the base point. -/
def nullMarked : FinPtd.{w} ⥤ MarkedPointed.{w} where
  obj d := Under.mk (show FinPtd.of.{w} 1 ⟶ d from fun _ => none)
  map g := Under.homMk g rfl
  map_id _ := rfl
  map_comp _ _ := rfl

variable {one : C} (hone : IsTerminal one) {X₀ Y : C}

variable (one X₀ Y) in
omit [Category.{v} C] in
open Classical in
/-- The entry at a point, by levels. -/
def levelEntry (a : MarkedPointed.{w} × Fin (1 + 1)) (j : Fin a.1.right.card) : C :=
  if a.2 = 0 then insertEntry one ⟨FinPtd.of.{w} 1, fun _ => X₀⟩ a.1.hom j else Y

omit [Category.{v} C] in
/-- The entries at the level `0`. -/
theorem levelEntry_zero {a : MarkedPointed.{w} × Fin (1 + 1)} (h : a.2 = 0)
    (j : Fin a.1.right.card) :
    levelEntry one X₀ Y a j = insertEntry one ⟨FinPtd.of.{w} 1, fun _ => X₀⟩ a.1.hom j :=
  if_pos h

omit [Category.{v} C] in
/-- The entries at the level `1`. -/
theorem levelEntry_one {a : MarkedPointed.{w} × Fin (1 + 1)} (h : a.2 ≠ 0)
    (j : Fin a.1.right.card) : levelEntry one X₀ Y a j = Y :=
  if_neg h

open Classical in
/-- The map back from `Y` to a pushed entry. -/
def toEntry (e : Y ⟶ X₀) (m : MarkedPointed.{w}) (j : Fin m.right.card) :
    Y ⟶ insertEntry one ⟨FinPtd.of.{w} 1, fun _ => X₀⟩ m.hom j :=
  if h : ∃ i, m.hom i = some j then
    e ≫ eqToHom (insertEntry_eq one (X := ⟨FinPtd.of.{w} 1, fun _ => X₀⟩)
      (MarkedPointed.isSemiInert_hom m) h.choose_spec).symm
  else
    hone.from Y ≫ eqToHom (insertEntry_eq_one one fun i hi => h ⟨i, hi⟩).symm

/-- At the marked point the map back is `e`. -/
theorem toEntry_eq (e : Y ⟶ X₀) {m : MarkedPointed.{w}} {i : Fin (FinPtd.of.{w} 1).card}
    {j : Fin m.right.card} (h : m.hom i = some j) :
    toEntry hone e m j = e ≫ eqToHom (insertEntry_eq one
      (X := ⟨FinPtd.of.{w} 1, fun _ => X₀⟩) (MarkedPointed.isSemiInert_hom m) h).symm := by
  rw [toEntry, dif_pos ⟨i, h⟩]

/-- The pushed map of the identity. -/
def moveEntry (X₀ : C) {m m' : MarkedPointed.{w}} (φ : m ⟶ m') (j : Fin m.right.card)
    (j' : Fin m'.right.card) (hg : φ.right j = some j') :
    insertEntry one ⟨FinPtd.of.{w} 1, fun _ => X₀⟩ m'.hom j' ⟶
      insertEntry one ⟨FinPtd.of.{w} 1, fun _ => X₀⟩ m.hom j :=
  insertMapEntry hone (𝟙 (⟨FinPtd.of.{w} 1, fun _ => X₀⟩ : PointedTuple C))
    (MarkedPointed.isSemiInert_hom m) (MarkedPointed.isSemiInert_hom m') φ.right
    ((Under.w φ).trans (Category.id_comp m'.hom).symm) j j' hg

/-- At the marked point the pushed identity is an equality. -/
theorem moveEntry_eq {m m' : MarkedPointed.{w}} (φ : m ⟶ m') {i : Fin (FinPtd.of.{w} 1).card}
    {j : Fin m.right.card} {j' : Fin m'.right.card} (h : m.hom i = some j)
    (h' : m'.hom i = some j') (hg : φ.right j = some j') :
    moveEntry hone X₀ φ j j' hg = eqToHom
      ((insertEntry_eq one (X := ⟨FinPtd.of.{w} 1, fun _ => X₀⟩)
        (MarkedPointed.isSemiInert_hom m') h').trans
        (insertEntry_eq one (X := ⟨FinPtd.of.{w} 1, fun _ => X₀⟩)
          (MarkedPointed.isSemiInert_hom m) h).symm) := by
  rw [moveEntry, insertMapEntry_eq hone (𝟙 _) _ _ _ _ h rfl h' hg]
  change _ ≫ eqToHom rfl ≫ _ = _
  simp

/-- The marked point moves to the marked point. -/
theorem hom_of_hom {m m' : MarkedPointed.{w}} (φ : m ⟶ m') {i : Fin (FinPtd.of.{w} 1).card}
    {j : Fin m.right.card} {j' : Fin m'.right.card} (h : m.hom i = some j)
    (hg : φ.right j = some j') : m'.hom i = some j' := by
  rw [← Under.w φ]
  change (m.hom i).bind φ.right = some j'
  rw [h, Option.bind_some, hg]

/-- The map back to a pushed entry commutes with the pushed identities. -/
theorem toEntry_moveEntry (e : Y ⟶ X₀) {m m' : MarkedPointed.{w}} (φ : m ⟶ m')
    (j : Fin m.right.card) (j' : Fin m'.right.card) (hg : φ.right j = some j') :
    toEntry hone e m' j' ≫ moveEntry hone X₀ φ j j' hg = toEntry hone e m j := by
  by_cases h : ∃ i, m.hom i = some j
  · obtain ⟨i, hi⟩ := h
    rw [toEntry_eq hone e hi, toEntry_eq hone e (hom_of_hom φ hi hg),
      moveEntry_eq hone φ hi (hom_of_hom φ hi hg) hg]
    simp
  · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => h ⟨i, hi⟩) _ _

/-- Pushed identities compose. -/
theorem moveEntry_comp {m m' m'' : MarkedPointed.{w}} (φ : m ⟶ m') (ψ : m' ⟶ m'')
    (j : Fin m.right.card) (j' : Fin m'.right.card) (j'' : Fin m''.right.card)
    (hj : φ.right j = some j') (hj' : ψ.right j' = some j'')
    (h : (φ ≫ ψ).right j = some j'') :
    moveEntry hone X₀ (φ ≫ ψ) j j'' h =
      moveEntry hone X₀ ψ j' j'' hj' ≫ moveEntry hone X₀ φ j j' hj := by
  by_cases hm : ∃ i, m.hom i = some j
  · obtain ⟨i, hi⟩ := hm
    have hi' := hom_of_hom φ hi hj
    rw [moveEntry_eq hone φ hi hi' hj, moveEntry_eq hone ψ hi' (hom_of_hom ψ hi' hj') hj',
      moveEntry_eq hone (φ ≫ ψ) hi (hom_of_hom ψ hi' hj') h]
    simp
  · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => hm ⟨i, hi⟩) _ _

/-- The pushed identity of an identity. -/
theorem moveEntry_id (m : MarkedPointed.{w}) (j : Fin m.right.card)
    (h : (𝟙 m : m ⟶ m).right j = some j) : moveEntry hone X₀ (𝟙 m) j j h = 𝟙 _ := by
  by_cases hm : ∃ i, m.hom i = some j
  · obtain ⟨i, hi⟩ := hm
    rw [moveEntry_eq hone (𝟙 m) hi hi h, eqToHom_refl]
  · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => hm ⟨i, hi⟩) _ _

open Classical in
/-- The map back from `Y` to an entry, by levels. -/
def levelBack (e : Y ⟶ X₀) (a : MarkedPointed.{w} × Fin (1 + 1)) (j : Fin a.1.right.card) :
    Y ⟶ levelEntry one X₀ Y a j :=
  if h : a.2 = 0 then toEntry hone e a.1 j ≫ eqToHom (levelEntry_zero h j).symm
  else eqToHom (levelEntry_one h j).symm

/-- The level can only grow. -/
theorem level_eq_zero {a b : MarkedPointed.{w} × Fin (1 + 1)} (φ : a ⟶ b) (h : b.2 = 0) :
    a.2 = 0 :=
  le_antisymm (h ▸ leOfHom φ.2) (Fin.zero_le _)

open Classical in
/-- The map back between entries, by levels. -/
def levelMap (e : Y ⟶ X₀) {a b : MarkedPointed.{w} × Fin (1 + 1)} (φ : a ⟶ b)
    (j : Fin a.1.right.card) (j' : Fin b.1.right.card) (hg : φ.1.right j = some j') :
    levelEntry one X₀ Y b j' ⟶ levelEntry one X₀ Y a j :=
  if h : b.2 = 0 then
    eqToHom (levelEntry_zero h j') ≫ moveEntry hone X₀ φ.1 j j' hg ≫
      eqToHom (levelEntry_zero (level_eq_zero φ h) j).symm
  else eqToHom (levelEntry_one h j') ≫ levelBack hone e a j

/-- **The tuples by levels.** -/
def levelTuples (e : Y ⟶ X₀) : MarkedPointed.{w} × Fin (1 + 1) ⥤ PointedTuple C where
  obj a := ⟨a.1.right, levelEntry one X₀ Y a⟩
  map φ := ⟨φ.1.right, levelMap hone e φ⟩
  map_id a := Hom.ext' rfl fun j j' h h' => by
    obtain rfl : j = j' := Option.some.inj h'
    change levelMap hone e (𝟙 a) j j h = eqToHom rfl
    by_cases ha : a.2 = 0
    · rw [levelMap, dif_pos ha, show moveEntry hone X₀ (𝟙 a : a ⟶ a).1 j j h = 𝟙 _ from
        moveEntry_id hone a.1 j h]
      simp
    · rw [levelMap, dif_neg ha, levelBack, dif_neg ha]
      simp
  map_comp {a b c} φ ψ := Hom.ext' rfl fun j j'' h h' => by
    obtain ⟨j', hj, hj'⟩ := Option.bind_eq_some_iff.1
      (show (φ.1.right j).bind ψ.1.right = some j'' from h)
    refine Eq.trans ?_ (Hom.comp_map (X := ⟨a.1.right, levelEntry one X₀ Y a⟩)
      (Y := ⟨b.1.right, levelEntry one X₀ Y b⟩) (Z := ⟨c.1.right, levelEntry one X₀ Y c⟩)
      ⟨φ.1.right, levelMap hone e φ⟩ ⟨ψ.1.right, levelMap hone e ψ⟩ hj hj' h').symm
    change levelMap hone e (φ ≫ ψ) j j'' h =
      levelMap hone e ψ j' j'' hj' ≫ levelMap hone e φ j j' hj
    by_cases hc : c.2 = 0
    · have hb : b.2 = 0 := level_eq_zero ψ hc
      simp only [levelMap, dif_pos hc, dif_pos hb]
      rw [show moveEntry hone X₀ (φ ≫ ψ).1 j j'' h = _ from
        moveEntry_comp hone φ.1 ψ.1 j j' j'' hj hj' h]
      simp
    · simp only [levelMap, dif_neg hc]
      by_cases hb : b.2 = 0
      · have ha : a.2 = 0 := level_eq_zero φ hb
        simp only [dif_pos hb, levelBack, dif_pos ha]
        rw [← toEntry_moveEntry hone e φ.1 j j' hj]
        simp
      · simp only [dif_neg hb, levelBack]
        simp

/-- The tuples by levels lie over the pointed sets. -/
theorem levelTuples_toFinPtd (e : Y ⟶ X₀) :
    levelTuples hone e ⋙ toFinPtd = CategoryTheory.Prod.fst _ _ ⋙ Under.forget _ :=
  rfl

/-- A map into an entry that is the unit is determined. -/
theorem hom_ext_of_eq_one (hone : IsTerminal one) {W Z : C} (h : W = one) (f g : Z ⟶ W) :
    f = g := by
  subst h
  exact hone.hom_ext f g

/-- The tuples of the algebras by levels. -/
def algebraTuples (Y : C) : FinPtd.{w} × Fin (1 + 1) ⥤ PointedTuple C :=
  nullMarked.prod (𝟭 _) ⋙ levelTuples hone (hone.from Y)

omit [Category.{v} C] in
/-- At the base point the entries at the level `0` are units. -/
theorem levelEntry_nullMarked (X₀ : C) (d : FinPtd.{w}) (j : Fin d.card) :
    levelEntry one X₀ Y (nullMarked.obj d, 0) j = one :=
  (levelEntry_zero (a := (nullMarked.obj d, 0)) rfl j).trans
    (insertEntry_eq_one one fun _ h => nomatch h)

/-- On the sets marked at the base point the tuples by levels do not depend on the entry. -/
theorem levelTuples_nullMarked (e : Y ⟶ X₀) :
    nullMarked.prod (𝟭 _) ⋙ levelTuples hone e = algebraTuples hone Y := by
  have hx : ∀ x : FinPtd.{w} × Fin (1 + 1),
      levelEntry one X₀ Y (nullMarked.obj x.1, x.2) =
        levelEntry one one Y (nullMarked.obj x.1, x.2) := fun ⟨d, i⟩ => funext fun j => by
    by_cases hi : i = 0
    · subst hi
      exact (levelEntry_nullMarked X₀ d j).trans (levelEntry_nullMarked one d j).symm
    · exact (levelEntry_one hi j).trans (levelEntry_one hi j).symm
  refine CategoryTheory.Functor.ext (fun x => congrArg (PointedTuple.mk x.1) (hx x))
    fun a b φ => ?_
  refine eqToHom_comp_eqToHom (hx a) (hx b) ((algebraTuples hone Y).map φ) _ rfl
    fun j j' h h' => ?_
  obtain ⟨d, i⟩ := a
  by_cases hi : i = 0
  · subst hi
    exact hom_ext_of_eq_one hone (levelEntry_nullMarked X₀ d j) _ _
  · have hb : b.2 ≠ 0 := fun hb => hi (le_antisymm (hb ▸ leOfHom φ.2) (Fin.zero_le _))
    change levelMap hone e ((nullMarked.{w}.prod (𝟭 _)).map φ) j j' h =
      _ ≫ levelMap hone (hone.from Y) ((nullMarked.{w}.prod (𝟭 _)).map φ) j j' h' ≫ _
    simp [levelMap, levelBack, hb, hi]

/-- The algebras start at the units. -/
theorem algebraTuples_zero (Y : C) :
    Functor.prod' (𝟭 _) ((Functor.const _).obj 0) ⋙ algebraTuples hone Y = units hone := by
  have hx : ∀ d : FinPtd.{w}, levelEntry one one Y (nullMarked.obj d, 0) = fun _ => one :=
    fun d => funext (levelEntry_nullMarked one d)
  refine CategoryTheory.Functor.ext (fun d => congrArg (PointedTuple.mk d) (hx d))
    fun a b g => ?_
  exact eqToHom_comp_eqToHom (hx a) (hx b) ((units hone).map g) _ rfl
    fun j _ _ _ => hom_ext_of_eq_one hone (levelEntry_nullMarked one a j) _ _

/-- At the level `1` the tuples by levels are constant. -/
theorem levelTuples_one (e : Y ⟶ X₀) {J : Type t} [Category.{t'} J] (b : J ⥤ MarkedPointed.{w}) :
    Functor.prod' b ((Functor.const _).obj 1) ⋙ levelTuples hone e =
      b ⋙ Under.forget _ ⋙ everywhere Y := by
  have hne : (1 : Fin (1 + 1)) ≠ 0 := by decide
  have hx : ∀ x, levelEntry one X₀ Y (b.obj x, (1 : Fin (1 + 1))) = fun _ => Y :=
    fun x => funext (levelEntry_one hne)
  refine CategoryTheory.Functor.ext (fun x => congrArg (PointedTuple.mk _) (hx x))
    fun x y g => ?_
  refine eqToHom_comp_eqToHom (hx x) (hx y) ((everywhere Y).map (b.map g).right) _ rfl
    fun j j' h _ => ?_
  change levelMap hone e ((Functor.prod' b ((Functor.const J).obj (1 : Fin (1 + 1)))).map g)
    j j' h = _ ≫ 𝟙 Y ≫ _
  simp [levelMap, levelBack]

/-- At the level `0` the tuples by levels are the pushes of the entry. -/
theorem levelTuples_zero (e : Y ⟶ X₀) {J : Type t} [Category.{t'} J] (b : J ⥤ MarkedPointed.{w})
    (D : J ⥤ PointedTuple C)
    (hD : D = (Functor.const J).obj ⟨FinPtd.of.{w} 1, fun _ => X₀⟩)
    (σ : ∀ x, (D.obj x).index ⟶ (b.obj x).right) (hσ : ∀ x, FinPtd.IsSemiInert (σ x))
    (hnat : ∀ {x y : J} (φ : x ⟶ y), σ x ≫ (b.map φ).right = (D.map φ).index ≫ σ y)
    (hb : ∀ x, HEq (σ x) (b.obj x).hom) :
    Functor.prod' b ((Functor.const _).obj 0) ⋙ levelTuples hone e =
      insertDiagram hone D (b ⋙ Under.forget _) σ hσ hnat := by
  subst hD
  obtain rfl : σ = fun x => (b.obj x).hom := funext fun x => eq_of_heq (hb x)
  have hx : ∀ x, levelEntry one X₀ Y (b.obj x, (0 : Fin (1 + 1))) =
      insertEntry one ⟨FinPtd.of.{w} 1, fun _ => X₀⟩ (b.obj x).hom := fun x =>
    funext (levelEntry_zero rfl)
  refine CategoryTheory.Functor.ext (fun x => congrArg (PointedTuple.mk _) (hx x))
    fun x y g => ?_
  refine eqToHom_comp_eqToHom (hx x) (hx y)
    ((insertDiagram hone _ (b ⋙ Under.forget _) _ hσ hnat).map g) _ rfl fun j j' h _ => ?_
  change levelMap hone e ((Functor.prod' b ((Functor.const J).obj (0 : Fin (1 + 1)))).map g)
    j j' h = _
  exact dif_pos rfl

end InfinityCat.PointedTuple
