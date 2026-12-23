import Canon.InfinityCat.SemiInert
import Canon.Lemmas.InfinityCat.SpanDiagram.Tuples
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Pushing tuples along semi-inert maps

A semi-inert map out of the positions of a tuple pushes it to a tuple on the target: an entry
with a preimage is kept and every other entry is a terminal object, the unit.  Pushes along null
maps are the tuples of units and pushes along identities change nothing.

## Main definitions and results

* `InfinityCat.PointedTuple.insert`, `InfinityCat.PointedTuple.insertMap`: the push.
* `InfinityCat.PointedTuple.insertDiagram`: pushes of a diagram of tuples.
* `InfinityCat.PointedTuple.units`: the tuples of units.
* `InfinityCat.PointedTuple.insertDiagram_isNull`, `InfinityCat.PointedTuple.insertDiagram_id`.
-/

universe v w t t'

open CategoryTheory Limits

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C] {one : C}

section Push

omit [Category.{v} C]

variable (one)

open Classical in
/-- The entry at a target position: that of its preimage, or the unit. -/
noncomputable def insertEntry (X : PointedTuple C) {d : FinPtd.{w}} (s : X.index ⟶ d)
    (j : Fin d.card) : C :=
  if h : ∃ i, s i = some j then X.obj h.choose else one

/-- A tuple pushed along a map of positions. -/
noncomputable def insert (X : PointedTuple C) {d : FinPtd.{w}} (s : X.index ⟶ d) :
    PointedTuple C :=
  ⟨d, insertEntry one X s⟩

variable {X : PointedTuple C} {d : FinPtd.{w}} {s : X.index ⟶ d}

/-- A position with a preimage keeps its entry. -/
theorem insertEntry_eq (hs : FinPtd.IsSemiInert s) {i : Fin X.index.card} {j : Fin d.card}
    (h : s i = some j) : insertEntry one X s j = X.obj i := by
  have he : ∃ i, s i = some j := ⟨i, h⟩
  rw [insertEntry, dif_pos he]
  exact congrArg X.obj
    (hs _ _ (he.choose_spec.trans h.symm) (by rw [he.choose_spec]; exact Option.some_ne_none _))

/-- A position without preimage carries the unit. -/
theorem insertEntry_eq_one {j : Fin d.card} (h : ∀ i, s i ≠ some j) :
    insertEntry one X s j = one :=
  dif_neg fun ⟨i, hi⟩ => h i hi

end Push

/-- Maps into an entry that is the unit are equal. -/
theorem hom_insertEntry_ext (hone : IsTerminal one) {X : PointedTuple C} {d : FinPtd.{w}}
    {s : X.index ⟶ d} {j : Fin d.card} (h : insertEntry one X s j = one) {Z : C}
    (f g : Z ⟶ insertEntry one X s j) : f = g := by
  rw [← cancel_mono (eqToHom h)]
  exact hone.hom_ext _ _

variable (hone : IsTerminal one) {X Y : PointedTuple C} (f : X ⟶ Y) {d d' : FinPtd.{w}}
  {s : X.index ⟶ d} {s' : Y.index ⟶ d'} (hs : FinPtd.IsSemiInert s)
  (hs' : FinPtd.IsSemiInert s') (g : d ⟶ d') (hw : s ≫ g = f.index ≫ s')

include hw in
/-- The preimage of a position moves to the preimage of its image. -/
theorem exists_preimage {i : Fin X.index.card} {j : Fin d.card} {j' : Fin d'.card}
    (h : s i = some j) (hg : g j = some j') :
    ∃ i', f.index i = some i' ∧ s' i' = some j' := by
  have e : (s i).bind g = (f.index i).bind s' := congrFun hw i
  rw [h, Option.bind_some, hg] at e
  exact Option.bind_eq_some_iff.1 e.symm

open Classical in
/-- The map back from an entry to an entry over it. -/
noncomputable def insertMapEntry (j : Fin d.card) (j' : Fin d'.card) (hg : g j = some j') :
    insertEntry one Y s' j' ⟶ insertEntry one X s j :=
  if h : ∃ i, s i = some j then
    eqToHom (insertEntry_eq one hs' (exists_preimage f g hw h.choose_spec hg).choose_spec.2) ≫
      f.map h.choose _ (exists_preimage f g hw h.choose_spec hg).choose_spec.1 ≫
        eqToHom (insertEntry_eq one hs h.choose_spec).symm
  else
    hone.from _ ≫ eqToHom (insertEntry_eq_one one fun i hi => h ⟨i, hi⟩).symm

/-- The push of a map of tuples along a square of semi-inert maps. -/
noncomputable def insertMap : insert one X s ⟶ insert one Y s' where
  index := g
  map j j' hg := insertMapEntry hone f hs hs' g hw j j' hg

/-- Over a preimage the pushed map is the map. -/
theorem insertMapEntry_eq {i : Fin X.index.card} {i' : Fin Y.index.card} {j : Fin d.card}
    {j' : Fin d'.card} (h : s i = some j) (hf : f.index i = some i') (h' : s' i' = some j')
    (hg : g j = some j') :
    insertMapEntry hone f hs hs' g hw j j' hg =
      eqToHom (insertEntry_eq one hs' h') ≫ f.map i i' hf ≫
        eqToHom (insertEntry_eq one hs h).symm := by
  have he : ∃ i, s i = some j := ⟨i, h⟩
  rw [insertMapEntry, dif_pos he]
  have key : ∀ (a : Fin X.index.card) (a' : Fin Y.index.card) (ha : s a = some j)
      (hf' : f.index a = some a') (ha' : s' a' = some j'),
      eqToHom (insertEntry_eq one hs' ha') ≫ f.map a a' hf' ≫
          eqToHom (insertEntry_eq one hs ha).symm =
        eqToHom (insertEntry_eq one hs' h') ≫ f.map i i' hf ≫
          eqToHom (insertEntry_eq one hs h).symm := fun a a' ha hf' ha' => by
    obtain rfl : a = i := hs _ _ (ha.trans h.symm) (by rw [ha]; exact Option.some_ne_none _)
    obtain rfl : a' = i' := Option.some.inj (hf'.symm.trans hf)
    rfl
  exact key _ _ he.choose_spec (exists_preimage f g hw he.choose_spec hg).choose_spec.1
    (exists_preimage f g hw he.choose_spec hg).choose_spec.2

/-- The push of a composite is the composite of the pushes. -/
theorem insertMap_comp {Z : PointedTuple C} (f' : Y ⟶ Z) {d'' : FinPtd.{w}}
    {s'' : Z.index ⟶ d''} (hs'' : FinPtd.IsSemiInert s'') (g' : d' ⟶ d'')
    (hw' : s' ≫ g' = f'.index ≫ s'') (hc : s ≫ g ≫ g' = (f ≫ f').index ≫ s'') :
    insertMap hone (f ≫ f') hs hs'' (g ≫ g') hc =
      insertMap hone f hs hs' g hw ≫ insertMap hone f' hs' hs'' g' hw' := by
  refine Hom.ext' rfl fun j j'' hl hr => ?_
  obtain ⟨j', hj, hj'⟩ := Option.bind_eq_some_iff.1 (show (g j).bind g' = some j'' from hl)
  by_cases h : ∃ i, s i = some j
  · obtain ⟨i, hi⟩ := h
    obtain ⟨i', hf, hi'⟩ := exists_preimage f g hw hi hj
    obtain ⟨i'', hf', hi''⟩ := exists_preimage f' g' hw' hi' hj'
    have hff : (f ≫ f').index i = some i'' := by
      change (f.index i).bind f'.index = some i''
      rw [hf, Option.bind_some, hf']
    refine Eq.trans ?_ (Hom.comp_map (insertMap hone f hs hs' g hw)
      (insertMap hone f' hs' hs'' g' hw') hj hj' hr).symm
    change insertMapEntry hone (f ≫ f') hs hs'' (g ≫ g') hc j j'' hl =
      insertMapEntry hone f' hs' hs'' g' hw' j' j'' hj' ≫
        insertMapEntry hone f hs hs' g hw j j' hj
    rw [insertMapEntry_eq hone (f ≫ f') hs hs'' (g ≫ g') hc hi hff hi'' hl,
      insertMapEntry_eq hone f' hs' hs'' g' hw' hi' hf' hi'' hj',
      insertMapEntry_eq hone f hs hs' g hw hi hf hi' hj]
    rw [show (f ≫ f').map i i'' hff = _ from Hom.comp_map f f' hf hf' hff]
    simp
  · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => h ⟨i, hi⟩) _ _

/-- The push of an identity is an identity. -/
theorem insertMap_id (hc : s ≫ 𝟙 d = Hom.index (𝟙 X) ≫ s) :
    insertMap hone (𝟙 X) hs hs (𝟙 d) hc = 𝟙 (insert one X s) := by
  refine Hom.ext' rfl fun j j' hl hr => ?_
  obtain rfl : j = j' := Option.some.inj hl
  by_cases h : ∃ i, s i = some j
  · obtain ⟨i, hi⟩ := h
    change insertMapEntry hone (𝟙 X) hs hs (𝟙 d) hc j j hl = eqToHom rfl
    rw [insertMapEntry_eq hone (𝟙 X) hs hs (𝟙 d) hc hi rfl hi hl]
    change eqToHom _ ≫ eqToHom rfl ≫ eqToHom _ = eqToHom rfl
    simp
  · exact hom_insertEntry_ext hone (insertEntry_eq_one one fun i hi => h ⟨i, hi⟩) _ _

section Diagram

variable {J : Type t} [Category.{t'} J] (D : J ⥤ PointedTuple C) (a : J ⥤ FinPtd.{w})
  (σ : ∀ x, (D.obj x).index ⟶ a.obj x) (hσ : ∀ x, FinPtd.IsSemiInert (σ x))
  (hnat : ∀ {x y : J} (φ : x ⟶ y), σ x ≫ a.map φ = (D.map φ).index ≫ σ y)

/-- A diagram of tuples pushed along semi-inert maps of positions. -/
noncomputable def insertDiagram : J ⥤ PointedTuple C where
  obj x := insert one (D.obj x) (σ x)
  map {x y} φ := insertMap hone (D.map φ) (hσ x) (hσ y) (a.map φ) (hnat φ)
  map_id x := by
    have key : ∀ (f : D.obj x ⟶ D.obj x) (g : a.obj x ⟶ a.obj x) (hfg : σ x ≫ g = f.index ≫ σ x),
        f = 𝟙 _ → g = 𝟙 _ → insertMap hone f (hσ x) (hσ x) g hfg = 𝟙 _ := by
      rintro f g hfg rfl rfl
      exact insertMap_id hone (hσ x) hfg
    exact key _ _ _ (D.map_id x) (a.map_id x)
  map_comp {x y z} φ ψ := by
    have key : ∀ (f : D.obj x ⟶ D.obj z) (g : a.obj x ⟶ a.obj z) (hfg : σ x ≫ g = f.index ≫ σ z),
        f = D.map φ ≫ D.map ψ → g = a.map φ ≫ a.map ψ → insertMap hone f (hσ x) (hσ z) g hfg =
          insertMap hone (D.map φ) (hσ x) (hσ y) (a.map φ) (hnat φ) ≫
            insertMap hone (D.map ψ) (hσ y) (hσ z) (a.map ψ) (hnat ψ) := by
      rintro f g hfg rfl rfl
      exact insertMap_comp hone (D.map φ) (hσ x) (hσ y) (a.map φ) (hnat φ) (D.map ψ) (hσ z)
        (a.map ψ) (hnat ψ) hfg
    exact key _ _ _ (D.map_comp φ ψ) (a.map_comp φ ψ)

/-- A pushed diagram lies over the target positions. -/
theorem insertDiagram_toFinPtd : insertDiagram hone D a σ hσ hnat ⋙ toFinPtd = a :=
  rfl

end Diagram

variable (one) in
/-- The tuple of units on a pointed set. -/
def unitsObj (d : FinPtd.{w}) : PointedTuple C :=
  ⟨d, fun _ => one⟩

/-- The tuples of units, as a functor on pointed sets. -/
def units : FinPtd.{w} ⥤ PointedTuple C where
  obj := unitsObj one
  map g := { index := g, map := fun _ _ _ => 𝟙 one }
  map_id _ := Hom.ext' rfl fun _ _ _ _ => hone.hom_ext _ _
  map_comp _ _ := Hom.ext' rfl fun _ _ _ _ => hone.hom_ext _ _

/-- Maps between tuples that are equal entrywise: the composite with the equalities. -/
theorem eqToHom_comp_eqToHom {d d' : FinPtd.{w}} {o p : Fin d.card → C} {o' p' : Fin d'.card → C}
    (h : o = p) (h' : o' = p') (φ : (⟨d, p⟩ : PointedTuple C) ⟶ ⟨d', p'⟩)
    (ψ : (⟨d, o⟩ : PointedTuple C) ⟶ ⟨d', o'⟩) (hi : ψ.index = φ.index)
    (hm : ∀ i j (hψ : ψ.index i = some j) (hφ : φ.index i = some j),
      ψ.map i j hψ = eqToHom (congrFun h' j) ≫ φ.map i j hφ ≫ eqToHom (congrFun h i).symm) :
    ψ = eqToHom (congrArg (PointedTuple.mk d) h) ≫ φ ≫
      eqToHom (congrArg (PointedTuple.mk d') h').symm := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Hom.ext' hi fun i j hψ hφ => by simpa using hm i j hψ hφ

section Diagram

variable {J : Type t} [Category.{t'} J] (D : J ⥤ PointedTuple C) (a : J ⥤ FinPtd.{w})
  (σ : ∀ x, (D.obj x).index ⟶ a.obj x) (hσ : ∀ x, FinPtd.IsSemiInert (σ x))
  (hnat : ∀ {x y : J} (φ : x ⟶ y), σ x ≫ a.map φ = (D.map φ).index ≫ σ y)

/-- A pushed diagram whose entries are units is the diagram of units. -/
theorem insertDiagram_eq_units (h : ∀ x j, insertEntry one (D.obj x) (σ x) j = one) :
    insertDiagram hone D a σ hσ hnat = a ⋙ units hone := by
  have hx : ∀ x, insertEntry one (D.obj x) (σ x) = fun _ => one := fun x => funext (h x)
  refine CategoryTheory.Functor.ext (fun x => congrArg (PointedTuple.mk (a.obj x)) (hx x))
    fun x y φ => ?_
  exact eqToHom_comp_eqToHom (hx x) (hx y) ((units hone).map (a.map φ)) _ rfl
    fun i j _ _ => hom_insertEntry_ext hone (h x i) _ _

/-- Pushes along null maps are the tuples of units. -/
theorem insertDiagram_isNull (h : ∀ x, FinPtd.IsNull (σ x)) :
    insertDiagram hone D a σ hσ hnat = a ⋙ units hone :=
  insertDiagram_eq_units hone D a σ hσ hnat fun x _ => insertEntry_eq_one one fun i e => by
    rw [h x i] at e
    exact Option.some_ne_none _ e.symm

omit [Category.{v} C] in
/-- Pushes of tuples of units are the tuples of units. -/
theorem insertEntry_units (X : PointedTuple C) (hX : ∀ i, X.obj i = one) {d : FinPtd.{w}}
    (s : X.index ⟶ d) (j : Fin d.card) : insertEntry one X s j = one := by
  unfold insertEntry
  split
  · exact hX _
  · rfl

end Diagram

/-- Pushes along identities change nothing. -/
theorem insertDiagram_id {J : Type t} [Category.{t'} J] (D : J ⥤ PointedTuple C)
    (hσ : ∀ x, FinPtd.IsSemiInert (𝟙 (D.obj x).index))
    (hnat : ∀ {x y : J} (φ : x ⟶ y),
      𝟙 (D.obj x).index ≫ (D.map φ).index = (D.map φ).index ≫ 𝟙 (D.obj y).index) :
    insertDiagram hone D (D ⋙ toFinPtd) (fun x => 𝟙 (D.obj x).index) hσ hnat = D := by
  have hx : ∀ x, insertEntry one (D.obj x) (𝟙 (D.obj x).index) = (D.obj x).obj := fun x =>
    funext fun j => insertEntry_eq one (hσ x) rfl
  refine CategoryTheory.Functor.ext (fun x => congrArg (PointedTuple.mk (D.obj x).index) (hx x))
    fun x y φ => ?_
  refine eqToHom_comp_eqToHom (hx x) (hx y) (D.map φ) _ rfl fun i j hψ hφ => ?_
  exact insertMapEntry_eq hone (D.map φ) (hσ x) (hσ y) _ (hnat φ) rfl hφ rfl hψ

end InfinityCat.PointedTuple
