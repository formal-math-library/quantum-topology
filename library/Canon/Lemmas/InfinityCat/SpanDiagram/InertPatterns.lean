import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleSections
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Inert pointed maps out of the positions of a tuple

The inert pointed maps out of `{*, 1, …, n}` are coreflective among all pointed maps out of it: a
pointed map is preceded by the inert map onto the positions it keeps from the base point.  An
inert map projects, naturally, to each position: to `{*, 1}` while it is live, to `{*}` after.

## Main definitions

* `InfinityCat.PointedTuple.InertPattern n`, with `InfinityCat.PointedTuple.core n` and
  `InfinityCat.PointedTuple.coreCounit n`.
* `InfinityCat.PointedTuple.level i`, `InfinityCat.PointedTuple.atLevel i`, with
  `InfinityCat.PointedTuple.projection i` and `InfinityCat.PointedTuple.toAtLevel i`.
-/

universe w

open CategoryTheory Simplicial

noncomputable section

namespace InfinityCat.PointedTuple

variable {n : ℕ}

/-- The inert pointed maps out of the positions. -/
abbrev InertPattern (n : ℕ) : Type w :=
  ObjectProperty.FullSubcategory fun c : Pattern.{w} n => FinPtd.IsInert c.hom

/-- A morphism of pointed maps out of the positions commutes with them. -/
theorem hom_bind {c c' : Pattern.{w} n} (f : c ⟶ c') (i : Fin n) :
    (c.hom i).bind f.right = c'.hom i :=
  congrFun (Under.w f) i

/-- A position live at the target of a morphism is live at the source. -/
theorem liveAt_of_hom {c c' : Pattern.{w} n} (f : c ⟶ c') {i : Fin n} (h : liveAt i c') :
    liveAt i c := by
  obtain ⟨l, hl⟩ := h
  rw [← hom_bind f] at hl
  obtain ⟨l', hl', -⟩ := Option.bind_eq_some_iff.1 hl
  exact ⟨l', hl'⟩

/-- The positions live at a pointed map. -/
def support (c : Pattern.{w} n) : Finset (Fin n) :=
  {i | (c.hom i).isSome}

theorem mem_support {c : Pattern.{w} n} {i : Fin n} : i ∈ support c ↔ liveAt i c := by
  rw [support, Finset.mem_filter]
  exact (and_iff_right (Finset.mem_univ _)).trans Option.isSome_iff_exists

/-- The place of a live position among the live ones. -/
def place (c : Pattern.{w} n) {i : Fin n} (h : i ∈ support c) : Fin (support c).card :=
  ((support c).orderIsoOfFin rfl).symm ⟨i, h⟩

/-- A live position, from its place. -/
abbrev atPlace (c : Pattern.{w} n) (l : Fin (support c).card) : Fin n :=
  (support c).orderEmbOfFin rfl l

theorem atPlace_place (c : Pattern.{w} n) {i : Fin n} (h : i ∈ support c) :
    atPlace c (place c h) = i :=
  congrArg Subtype.val (((support c).orderIsoOfFin rfl).apply_symm_apply ⟨i, h⟩)

theorem place_eq_iff (c : Pattern.{w} n) {i : Fin n} (h : i ∈ support c)
    (l : Fin (support c).card) : place c h = l ↔ i = atPlace c l :=
  ⟨fun e => e ▸ (atPlace_place c h).symm, fun e => by
    apply ((support c).orderEmbOfFin rfl).injective
    exact (atPlace_place c h).trans e⟩

/-- The inert map onto the live positions of a pointed map. -/
def coreMap (c : Pattern.{w} n) : FinPtd.of.{w} n ⟶ FinPtd.of.{w} (support c).card := fun i =>
  if h : i ∈ support c then some (place c h) else none

theorem coreMap_of_mem (c : Pattern.{w} n) {i : Fin n} (h : i ∈ support c) :
    coreMap c i = some (place c h) :=
  dif_pos h

theorem coreMap_of_notMem (c : Pattern.{w} n) {i : Fin n} (h : i ∉ support c) :
    coreMap c i = none :=
  dif_neg h

theorem coreMap_eq_some_iff (c : Pattern.{w} n) (i : Fin n) (l : Fin (support c).card) :
    coreMap c i = some l ↔ i = atPlace c l := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hi : i ∈ support c
    · rw [coreMap_of_mem c hi] at h
      exact (place_eq_iff c hi l).1 (Option.some.inj h)
    · rw [coreMap_of_notMem c hi] at h
      exact absurd h nofun
  · subst h
    rw [coreMap_of_mem c ((support c).orderEmbOfFin_mem rfl l)]
    exact congrArg some ((place_eq_iff c _ l).2 rfl)

/-- A map of live positions along a morphism. -/
def coreMapHom {c c' : Pattern.{w} n} (_f : c ⟶ c') :
    FinPtd.of.{w} (support c).card ⟶ FinPtd.of.{w} (support c').card := fun l =>
  coreMap c' (atPlace c l)

/-- The live positions of a target come from those of the source. -/
theorem coreMap_comp_coreMapHom {c c' : Pattern.{w} n} (f : c ⟶ c') :
    coreMap c ≫ coreMapHom f = coreMap c' := by
  funext i
  change (coreMap c i).bind (coreMapHom f) = coreMap c' i
  by_cases h : i ∈ support c
  · rw [coreMap_of_mem c h, Option.bind_some, coreMapHom, atPlace_place]
  · rw [coreMap_of_notMem c h, Option.bind_none,
      coreMap_of_notMem c' fun h' => h (mem_support.2 (liveAt_of_hom f (mem_support.1 h')))]

/-- The inert map onto the live positions, as a functor. -/
def core (n : ℕ) : Pattern.{w} n ⥤ InertPattern.{w} n where
  obj c := ⟨Under.mk (coreMap c), fun l => ⟨atPlace c l, (coreMap_eq_some_iff c _ l).2 rfl,
    fun i hi => (coreMap_eq_some_iff c i l).1 hi⟩⟩
  map f := ObjectProperty.homMk (Under.homMk (coreMapHom f) (coreMap_comp_coreMapHom f))
  map_id c := ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext <| funext fun l =>
    (coreMap_eq_some_iff c _ l).2 rfl
  map_comp {c _ _} _ g := ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext <| funext fun l =>
    (congrFun (coreMap_comp_coreMapHom g) (atPlace c l)).symm

/-- The positions live at the inert map are those live at the pointed map. -/
theorem liveAt_core_iff (c : Pattern.{w} n) (i : Fin n) :
    liveAt i ((core n).obj c).obj ↔ liveAt i c := by
  rw [← mem_support (c := c)]
  refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨place c h, coreMap_of_mem c h⟩⟩
  by_contra hi
  exact absurd ((coreMap_of_notMem c hi).symm.trans hl) nofun

/-- The live positions go where the pointed map sends them. -/
def coreArrow (c : Pattern.{w} n) : ((core n).obj c).obj ⟶ c :=
  Under.homMk (fun l => c.hom (atPlace c l)) (funext fun i => by
    change (coreMap c i).bind (fun l => c.hom (atPlace c l)) = c.hom i
    by_cases h : i ∈ support c
    · rw [coreMap_of_mem c h, Option.bind_some, atPlace_place]
    · rw [coreMap_of_notMem c h, Option.bind_none]
      exact (Option.not_isSome_iff_eq_none.1 fun hs =>
        h (mem_support.2 (Option.isSome_iff_exists.1 hs))).symm)

/-- The counit of the coreflection. -/
def coreCounit (n : ℕ) : core n ⋙ ObjectProperty.ι _ ⟶ 𝟭 (Pattern.{w} n) where
  app := coreArrow
  naturality c c' f := Under.UnderMorphism.ext <| funext fun l => by
    change (coreMap c' (atPlace c l)).bind (coreArrow c').right =
      ((c.hom (atPlace c l))).bind f.right
    rw [hom_bind f]
    exact congrFun (Under.w (coreArrow c')) (atPlace c l)

/-- The two levels: live, then not. -/
@[ext]
structure Level : Type w where
  /-- The level. -/
  down : Fin 2

/-- The levels are ordered. -/
instance : Category.{0} Level.{w} where
  Hom a b := PLift (a.down ≤ b.down)
  id a := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance (a b : Level.{w}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (a.down ≤ b.down)))

/-- The number of points of a level: one while live, none after. -/
def levelCard (a : Level.{w}) : ℕ :=
  if a.down = 0 then 1 else 0

theorem levelCard_of_eq {a : Level.{w}} (h : a.down = 0) : levelCard a = 1 :=
  if_pos h

theorem eq_zero_of_fin {a : Level.{w}} (l : Fin (levelCard a)) : a.down = 0 := by
  by_contra h
  exact Nat.not_lt_zero _ (lt_of_lt_of_eq l.isLt (if_neg h))

/-- The point of the live level. -/
def levelPoint {a : Level.{w}} (h : a.down = 0) : Fin (levelCard a) :=
  ⟨0, (levelCard_of_eq h).symm ▸ Nat.one_pos⟩

theorem levelPoint_eq {a : Level.{w}} (h : a.down = 0) (l : Fin (levelCard a)) :
    levelPoint h = l :=
  Fin.ext (Nat.lt_one_iff.1 (lt_of_lt_of_eq l.isLt (levelCard_of_eq h))).symm

/-- The point of a level, if it is live. -/
def levelPoint? (a : Level.{w}) : Option (Fin (levelCard a)) :=
  if h : a.down = 0 then some (levelPoint h) else none

theorem levelPoint?_of_eq {a : Level.{w}} (h : a.down = 0) : levelPoint? a = some (levelPoint h) :=
  dif_pos h

theorem levelPoint?_of_ne {a : Level.{w}} (h : ¬a.down = 0) : levelPoint? a = none :=
  dif_neg h

theorem levelPoint?_bind {a b : Level.{w}} (f : a ⟶ b) :
    (levelPoint? a).bind (fun _ => levelPoint? b) = levelPoint? b := by
  by_cases hb : b.down = 0
  · have ha : a.down = 0 := le_antisymm (f.down.trans hb.le) (Fin.zero_le _)
    rw [levelPoint?_of_eq ha, Option.bind_some]
  · rw [levelPoint?_of_ne hb]
    cases levelPoint? a <;> rfl

/-- The pointed set of a level: one point while live, none after. -/
def levelPositions : Level.{w} ⥤ FinPtd.{w} where
  obj a := FinPtd.of (levelCard a)
  map {_ b} _ := fun _ => levelPoint? b
  map_id a := funext fun l =>
    (dif_pos (eq_zero_of_fin l)).trans (congrArg some (levelPoint_eq _ l))
  map_comp _ g := funext fun _ => (levelPoint?_bind g).symm

/-- Whether a position is live, as a level. -/
def level (i : Fin n) : InertPattern.{w} n ⥤ Level.{w} where
  obj c := ⟨if i ∈ support c.obj then 0 else 1⟩
  map {c c'} f := PLift.up (show (if i ∈ support c.obj then (0 : Fin 2) else 1) ≤
      if i ∈ support c'.obj then 0 else 1 by
    by_cases h : i ∈ support c'.obj
    · rw [if_pos h, if_pos (mem_support.2 (liveAt_of_hom f.hom (mem_support.1 h)))]
    · rw [if_neg h]
      exact Fin.le_last _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem level_obj_eq_zero_iff (i : Fin n) (c : InertPattern.{w} n) :
    ((level i).obj c).down = 0 ↔ liveAt i c.obj := by
  rw [← mem_support]
  change (if i ∈ support c.obj then (0 : Fin 2) else 1) = 0 ↔ _
  split_ifs with h <;> simp [h]

/-- The projection of an inert map to a position. -/
def projectionMap (i : Fin n) (c : InertPattern.{w} n) :
    c.obj.right ⟶ levelPositions.obj ((level i).obj c) := fun l =>
  if h : c.obj.hom i = some l then some (levelPoint ((level_obj_eq_zero_iff i c).2 ⟨l, h⟩))
  else none

/-- The projections of inert maps to a position are natural. -/
def projection (i : Fin n) :
    ObjectProperty.ι _ ⋙ Under.forget (FinPtd.of.{w} n) ⟶ level i ⋙ levelPositions where
  app := projectionMap i
  naturality c c' f := funext fun (l : Fin c.obj.right.card) => by
    change (f.hom.right l).bind (projectionMap i c') =
      (projectionMap i c l).bind (levelPositions.map ((level i).map f))
    by_cases hl : c.obj.hom i = some l
    · refine Eq.trans ?_ (congrArg (fun x => Option.bind x _)
        (show projectionMap i c l = _ from dif_pos hl)).symm
      have hf : c'.obj.hom i = f.hom.right l := by rw [← hom_bind f.hom, hl, Option.bind_some]
      change _ = levelPoint? ((level i).obj c')
      rcases hfl : f.hom.right l with _ | l'
      · rw [Option.bind_none]
        refine (levelPoint?_of_ne ?_).symm
        rw [level_obj_eq_zero_iff]
        rintro ⟨x, hx⟩
        rw [hf, hfl] at hx
        exact absurd hx nofun
      · rw [Option.bind_some]
        exact (dif_pos (hf.trans hfl)).trans
          (levelPoint?_of_eq ((level_obj_eq_zero_iff i c').2 ⟨l', hf.trans hfl⟩)).symm
    · rw [show projectionMap i c l = none from dif_neg hl, Option.bind_none]
      rcases hfl : f.hom.right l with _ | l'
      · rfl
      · rw [Option.bind_some]
        refine dif_neg fun hx => ?_
        obtain ⟨j, hj, -⟩ := c.property l
        have hj' : c'.obj.hom j = some l' := by rw [← hom_bind f.hom, hj, Option.bind_some, hfl]
        obtain rfl : i = j := (c'.property l').unique hx hj'
        exact hl hj

/-- The pointed map of a level at a position. -/
def atLevelMap (i : Fin n) (a : Level.{w}) : FinPtd.of.{w} n ⟶ levelPositions.obj a := fun j =>
  if j = i then levelPoint? a else none

/-- The inert pointed maps of the levels at a position. -/
def atLevel (i : Fin n) : Level.{w} ⥤ InertPattern.{w} n where
  obj a := ⟨Under.mk (atLevelMap i a), fun l =>
    ⟨i, (if_pos rfl).trans ((dif_pos (eq_zero_of_fin l)).trans (congrArg some (levelPoint_eq _ l))),
      fun j hj => by
        by_contra hne
        exact absurd ((if_neg hne).symm.trans hj) nofun⟩⟩
  map {a b} f := ObjectProperty.homMk (Under.homMk (levelPositions.map f) (funext fun j => by
    change (atLevelMap i a j).bind (fun _ => levelPoint? b) = atLevelMap i b j
    by_cases h : j = i
    · rw [show atLevelMap i a j = _ from if_pos h, show atLevelMap i b j = _ from if_pos h]
      exact levelPoint?_bind f
    · rw [show atLevelMap i a j = none from if_neg h, show atLevelMap i b j = none from if_neg h]
      rfl))
  map_id a := ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext (levelPositions.map_id a)
  map_comp f g :=
    ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext (levelPositions.map_comp f g)

/-- The positions live at a level. -/
theorem liveAt_atLevel_iff (i j : Fin n) (a : Level.{w}) :
    liveAt j ((atLevel i).obj a).obj ↔ j = i ∧ a.down = 0 := by
  refine ⟨fun ⟨l, hl⟩ => ⟨?_, eq_zero_of_fin l⟩, fun h =>
    ⟨levelPoint h.2, (if_pos h.1).trans (dif_pos h.2)⟩⟩
  by_contra h
  exact absurd ((if_neg h).symm.trans hl) nofun

/-- The level at a position of the pointed map of a level is the level. -/
theorem atLevel_level (i : Fin n) : atLevel.{w} i ⋙ level i = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun a => Level.ext ?_) fun _ _ _ => Subsingleton.elim _ _
  change (if i ∈ support ((atLevel i).obj a).obj then (0 : Fin 2) else 1) = a.down
  by_cases ha : a.down = 0
  · rw [if_pos (mem_support.2 ((liveAt_atLevel_iff i i a).2 ⟨rfl, ha⟩)), ha]
  · rw [if_neg fun h => ha ((liveAt_atLevel_iff i i a).1 (mem_support.1 h)).2]
    exact ((Fin.eq_one_of_ne_zero _) ha).symm

/-- An inert map projects to the pointed map of its level. -/
def toAtLevel (i : Fin n) : 𝟭 (InertPattern.{w} n) ⟶ level i ⋙ atLevel i where
  app c := ObjectProperty.homMk (Under.homMk (projectionMap i c) (funext fun j => by
    change (c.obj.hom j).bind (projectionMap i c) = atLevelMap i ((level i).obj c) j
    rcases hj : c.obj.hom j with _ | l
    · rw [Option.bind_none]
      by_cases hi : j = i
      · subst hi
        refine Eq.trans ?_ (if_pos rfl).symm
        refine (levelPoint?_of_ne fun h => ?_).symm
        obtain ⟨x, hx⟩ := (level_obj_eq_zero_iff _ c).1 h
        exact absurd (hj.symm.trans hx) nofun
      · exact (if_neg hi).symm
    · rw [Option.bind_some]
      by_cases hi : j = i
      · subst hi
        exact (dif_pos hj).trans (Eq.trans
          (levelPoint?_of_eq ((level_obj_eq_zero_iff _ c).2 ⟨l, hj⟩)).symm (if_pos rfl).symm)
      · exact (dif_neg fun h => hi ((c.property l).unique hj h)).trans (if_neg hi).symm))
  naturality c c' f := ObjectProperty.hom_ext _ <| Under.UnderMorphism.ext
    ((projection i).naturality f)

end InfinityCat.PointedTuple
