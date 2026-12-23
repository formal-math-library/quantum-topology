/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.PartlyMarked.Basic

/-!
# Semi-inert maps as finite sets with marked points that may be lost

A semi-inert map out of `⟨k⟩` is the finite set of the points it does not hit, together with the
points of `⟨k⟩` which do not go to the base point as marks.  This is a functor to the finite sets
with marked points that may be lost.  It turns the null maps into the sets without marks and the
inclusions of `⟨k⟩` as marked points into the sets with all marks, and forgetting the marked points
into losing all marks.

## Main definitions and results

* `InfinityCat.SemiInertFrom.toPartlyMarked k`: the functor.
* `InfinityCat.SemiInertFrom.placeEquiv a`, `InfinityCat.SemiInertFrom.right_placeEquiv`: the points
  of the set with marks are those of the target of the map, naturally.
* `InfinityCat.SemiInertFrom.nullMap_comp_toPartlyMarked`,
  `InfinityCat.SemiInertFrom.marked_comp_toPartlyMarked`,
  `InfinityCat.SemiInertFrom.nerveHomotopy_forgetMarks_comp`: the null maps, the maps with marked
  points and the maps that forget them.
-/

universe u

open CategoryTheory SSet

noncomputable section

namespace InfinityCat

namespace PartlyMarked

variable {ι : Type} {x y z : PartlyMarked.{u} ι}

/-- A point among the ordinary points and all marks. -/
def posIncl : x.Pos → ι ⊕ Fin x.card :=
  Sum.elim Sum.inr fun a => Sum.inl a.1

/-- A mark that is left at the end is fixed. -/
theorem pos_inr_of_mem (f : x ⟶ y) {a : ι} (ha : a ∈ x.marks) (h : a ∈ y.marks) :
    Hom.pos f (.inr ⟨a, ha⟩) = some (.inr ⟨a, h⟩) :=
  dif_pos h

/-- A mark that is not left at the end goes to the base point. -/
theorem pos_inr_of_notMem (f : x ⟶ y) {a : ι} (ha : a ∈ x.marks) (h : a ∉ y.marks) :
    Hom.pos f (.inr ⟨a, ha⟩) = none :=
  dif_neg h

/-- The values of a morphism are the images of the ordinary points. -/
theorem toFun_eq_map_pos (f : x ⟶ y) (i : Fin x.card) :
    f.toFun i = (Hom.pos f (.inl i)).map posIncl := by
  classical
  change _ = (Option.bind (f.toFun i) _).map posIncl
  rcases h : f.toFun i with _ | a | j
  · rfl
  · change _ = (dite _ _ _ : Option y.Pos).map posIncl
    rw [dif_pos (f.mem_marks i a h)]
    rfl
  · rfl

/-- A morphism is determined by the images of the ordinary points. -/
theorem hom_ext_pos {f g : x ⟶ y} (h : ∀ i, Hom.pos f (.inl i) = Hom.pos g (.inl i)) : f = g :=
  Hom.ext (funext fun i => by rw [toFun_eq_map_pos, toFun_eq_map_pos, h])

/-- Morphisms between equal sets with the same values are equal. -/
theorem hom_heq {x' y' : PartlyMarked.{u} ι} (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'}
    (h : ∀ i i', i.val = i'.val →
      (f.toFun i).map (Sum.map id Fin.val) = (f'.toFun i').map (Sum.map id Fin.val)) :
    HEq f f' := by
  subst hx hy
  exact heq_of_eq (Hom.ext (funext fun i => Option.map_injective
    (Function.injective_id.sumMap Fin.val_injective) (h i i rfl)))

/-- The morphism with given images of the ordinary points. -/
def homOfPos (h : y.marks ⊆ x.marks) (f : Fin x.card → Option y.Pos) : x ⟶ y where
  toFun i := (f i).map posIncl
  marks_le := h
  mem_marks i a ha := by
    rcases hi : f i with _ | j | b
    · rw [hi] at ha
      cases ha
    · rw [hi] at ha
      cases ha
    · rw [hi] at ha
      cases ha
      exact b.2

/-- The images are as given. -/
theorem pos_homOfPos (h : y.marks ⊆ x.marks) (f : Fin x.card → Option y.Pos) (i : Fin x.card) :
    Hom.pos (homOfPos h f) (.inl i) = f i := by
  change Option.bind ((f i).map posIncl) _ = f i
  rcases f i with _ | j | b
  · rfl
  · rfl
  · exact dif_pos b.2

/-- The identity fixes all points. -/
theorem pos_id (p : x.Pos) : Hom.pos (𝟙 x) p = some p := by
  rcases p with j | b
  · rfl
  · exact dif_pos b.2

/-- The images under a composite. -/
theorem pos_comp (f : x ⟶ y) (g : y ⟶ z) (p : x.Pos) :
    Hom.pos (f ≫ g) p = (Hom.pos f p).bind (Hom.pos g) := by
  classical
  rcases p with i | ⟨a, ha⟩
  · change Option.bind (((f.toFun i).lose z.marks).bind g.toFun) _ =
      (Option.bind (f.toFun i) _).bind (Hom.pos g)
    rcases h : f.toFun i with _ | a | j
    · rfl
    · change _ = (dite _ _ _ : Option y.Pos).bind _
      have ha := f.mem_marks i a h
      rw [dif_pos ha]
      by_cases hz : a ∈ z.marks
      · rw [MarkedPos.lose_marked hz, Option.bind_some, pos_inr_of_mem g ha hz]
        exact dif_pos hz
      · rw [MarkedPos.lose_marked_of_notMem hz, Option.bind_some, pos_inr_of_notMem g ha hz]
        rfl
    · rfl
  · by_cases hy : a ∈ y.marks
    · rw [pos_inr_of_mem f ha hy]
      rfl
    · rw [pos_inr_of_notMem f ha hy, pos_inr_of_notMem _ ha fun h => hy (g.marks_le h)]
      rfl

end PartlyMarked

namespace SemiInertFrom

variable {k : ℕ}

section Place

variable (a : SemiInertFrom.{u} k)

/-- The values of a semi-inert map. -/
abbrev val : Fin k → Option (Fin a.obj.right.card) :=
  a.obj.hom

open Classical in
/-- The points that are not hit. -/
def rest : Finset (Fin a.obj.right.card) :=
  Finset.univ.filter fun j => ∀ i, a.val i ≠ some j

theorem mem_rest {j : Fin a.obj.right.card} : j ∈ a.rest ↔ ∀ i, a.val i ≠ some j := by
  simp [rest]

/-- The set of the points that are not hit, with the points of `⟨k⟩` which do not go to the base
point as marks. -/
abbrev partlyMarked : PartlyMarked.{u} (Fin k) :=
  ⟨a.rest.card, {i | a.val i ≠ none}⟩

/-- The places of the ordinary points and of the marks in the target: the points that are not hit
keep their order. -/
def place : a.partlyMarked.Pos → Fin a.obj.right.card :=
  Sum.elim (a.rest.orderEmbOfFin rfl) fun i => (a.val i.1).get (Option.isSome_iff_ne_none.2 i.2)

/-- A mark is in the place to which the map sends it. -/
theorem val_eq_some_place {i : Fin k} (hi : i ∈ a.partlyMarked.marks) :
    a.val i = some (a.place (.inr ⟨i, hi⟩)) :=
  (Option.some_get _).symm

theorem place_bijective : Function.Bijective a.place := by
  constructor
  · have h₀ : ∀ j i, a.place (.inl j) ≠ a.place (.inr i) := fun j i h =>
      a.mem_rest.1 (a.rest.orderEmbOfFin_mem rfl j) i.1
        ((a.val_eq_some_place i.2).trans (congrArg some h.symm))
    rintro (j | i) (j' | i') h
    · exact congrArg Sum.inl ((a.rest.orderEmbOfFin rfl).injective h)
    · exact absurd h (h₀ _ _)
    · exact absurd h.symm (h₀ _ _)
    · refine congrArg Sum.inr (Subtype.ext (a.property i.1 i'.1 ?_ i.2))
      exact (a.val_eq_some_place i.2).trans
        ((congrArg some h).trans (a.val_eq_some_place i'.2).symm)
  · intro j
    by_cases hj : j ∈ a.rest
    · have : j ∈ Set.range (a.rest.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨l, rfl⟩ := this
      exact ⟨.inl l, rfl⟩
    · rw [mem_rest, not_forall] at hj
      obtain ⟨i, hi⟩ := hj
      rw [not_not] at hi
      have hi' : i ∈ a.partlyMarked.marks := fun h => by
        rw [h] at hi
        cases hi
      exact ⟨.inr ⟨i, hi'⟩, Option.some.inj ((a.val_eq_some_place hi').symm.trans hi)⟩

/-- The ordinary points and the marks are the points of the target. -/
def placeEquiv : a.partlyMarked.Pos ≃ Fin a.obj.right.card :=
  Equiv.ofBijective a.place a.place_bijective

end Place

variable {a b : SemiInertFrom.{u} k}

theorem val_bind (g : a ⟶ b) (i : Fin k) : (a.val i).bind g.hom.right = b.val i :=
  congrFun (w g) i

/-- The map of sets with marks of a map of targets. -/
def mapPartlyMarked (g : a ⟶ b) : a.partlyMarked ⟶ b.partlyMarked :=
  PartlyMarked.homOfPos
    (fun i hi h => hi ((val_bind g i).symm.trans (congrArg (Option.bind · g.hom.right) h)))
    fun i => (g.hom.right (a.place (.inl i))).map b.placeEquiv.symm

/-- The map of sets with marks is the given one on the points of the targets. -/
theorem right_place (g : a ⟶ b) (p : a.partlyMarked.Pos) :
    g.hom.right (a.place p) = (PartlyMarked.Hom.pos (mapPartlyMarked g) p).map b.place := by
  rcases p with i | ⟨i, hi⟩
  · refine Eq.trans ?_ (congrArg (Option.map b.place) (PartlyMarked.pos_homOfPos _ _ i)).symm
    rw [Option.map_map]
    rcases g.hom.right (a.place (.inl i)) with _ | j
    · rfl
    · exact congrArg some (b.placeEquiv.apply_symm_apply j).symm
  · have h := val_bind g i
    rw [a.val_eq_some_place hi] at h
    refine Eq.trans h ?_
    by_cases hb : i ∈ b.partlyMarked.marks
    · rw [PartlyMarked.pos_inr_of_mem _ hi hb]
      exact b.val_eq_some_place hb
    · rw [PartlyMarked.pos_inr_of_notMem _ hi hb]
      exact not_not.1 hb

/-- Semi-inert maps out of `⟨k⟩` as finite sets with marked points that may be lost. -/
def toPartlyMarked (k : ℕ) : SemiInertFrom.{u} k ⥤ PartlyMarked.{u} (Fin k) where
  obj := partlyMarked
  map := mapPartlyMarked
  map_id a := PartlyMarked.hom_ext_pos fun i => by
    refine Option.map_injective a.place_bijective.1 ((right_place (𝟙 a) _).symm.trans ?_)
    rw [PartlyMarked.pos_id]
    rfl
  map_comp {a b c} f g := PartlyMarked.hom_ext_pos fun i => by
    refine Option.map_injective c.place_bijective.1 ((right_place (f ≫ g) _).symm.trans ?_)
    rw [PartlyMarked.pos_comp]
    change (f.hom.right (a.place _)).bind g.hom.right = _
    rw [right_place]
    rcases PartlyMarked.Hom.pos (mapPartlyMarked f) (.inl i) with _ | p
    · rfl
    · exact right_place g p

/-- The points of the sets with marks are those of the targets, naturally. -/
theorem right_placeEquiv (g : a ⟶ b) (p : ((toPartlyMarked k).obj a).Pos) :
    g.hom.right (a.placeEquiv p) =
      (PartlyMarked.Hom.pos ((toPartlyMarked k).map g) p).map b.placeEquiv :=
  right_place g p

/-- The values of the map of sets with marks, if the places at its end are known. -/
theorem toFun_mapPartlyMarked (g : a ⟶ b) {F : Fin b.obj.right.card → Fin k ⊕ ℕ}
    (hF : ∀ p, F (b.place p) = Sum.map id Fin.val (PartlyMarked.posIncl p))
    (i : Fin a.partlyMarked.card) :
    ((mapPartlyMarked g).toFun i).map (Sum.map id Fin.val) =
      (g.hom.right (a.place (.inl i))).map F := by
  rw [PartlyMarked.toFun_eq_map_pos, right_place, Option.map_map, Option.map_map]
  exact congrArg (Option.map · _) (funext fun p => (hF p).symm)

/-- If the points that are not hit are the first `c` ones, then they keep their numbers. -/
theorem card_rest {c : ℕ} (hc : c ≤ a.obj.right.card) (h : ∀ j, j ∈ a.rest ↔ j.val < c) :
    a.rest.card = c ∧ ∀ i, (a.place (.inl i)).val = i.val := by
  have e : a.rest = Finset.univ.map (Fin.castLEEmb hc) := by
    ext j
    rw [h, Finset.mem_map]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩, fun ⟨i, _, hi⟩ => hi ▸ i.2⟩
  have e' : a.rest.card = c := by
    rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨e', fun i => ?_⟩
  have := Finset.orderEmbOfFin_unique (s := a.rest) rfl
    (f := fun i => Fin.castLE hc (Fin.cast e' i)) (fun i => (h _).2 (Fin.cast e' i).2)
    fun _ _ h => h
  exact congrArg Fin.val (congrFun this i).symm

section NullMap

variable (x : FinPtd.{u})

theorem card_rest_nullMap : ((nullMap k).obj x).rest.card = x.card ∧
    ∀ i, (((nullMap k).obj x).place (.inl i)).val = i.val :=
  card_rest le_rfl fun j => (mem_rest _).trans ⟨fun _ => j.2, fun _ _ h => by cases h⟩

theorem partlyMarked_nullMap :
    ((nullMap k).obj x).partlyMarked = PartlyMarked.ofPointed.obj x :=
  congrArg₂ PartlyMarked.mk (card_rest_nullMap x).1
    (Set.eq_empty_of_forall_notMem fun _ h => h rfl)

theorem nullMap_place (p : ((nullMap k).obj x).partlyMarked.Pos) :
    (Sum.inr ∘ Fin.val) (((nullMap k).obj x).place p) =
      Sum.map id Fin.val (PartlyMarked.posIncl p) := by
  rcases p with i | ⟨i, hi⟩
  · exact congrArg Sum.inr ((card_rest_nullMap x).2 i)
  · exact absurd rfl hi

/-- The null maps are the sets without marks. -/
theorem nullMap_comp_toPartlyMarked (k : ℕ) :
    nullMap.{u} k ⋙ toPartlyMarked k = PartlyMarked.ofPointed := by
  refine CategoryTheory.Functor.hext partlyMarked_nullMap fun x y f => ?_
  refine PartlyMarked.hom_heq (partlyMarked_nullMap x) (partlyMarked_nullMap y) fun i i' h => ?_
  refine (toFun_mapPartlyMarked ((nullMap k).map f) (nullMap_place y) i).trans ?_
  rw [show ((nullMap k).obj x).place (.inl i) = i' from
    Fin.ext (((card_rest_nullMap x).2 i).trans h)]
  exact (Option.map_map (Sum.map id Fin.val) Sum.inr (f i')).symm

end NullMap

section Marked

variable (x : MarkedFin.{u} (Fin k))

theorem card_rest_marked : ((marked id).obj x).rest.card = x.card ∧
    ∀ i, (((marked id).obj x).place (.inl i)).val = i.val := by
  refine card_rest (Nat.le_add_right _ _) fun j =>
    (mem_rest _).trans ⟨fun h => ?_, fun hj i h => ?_⟩
  · have hj : j.val < x.card + k := j.2
    by_contra hj'
    exact h ⟨j.val - x.card, by omega⟩ (congrArg some (Fin.ext (by
      change x.card + (j.val - x.card) = j.val
      omega)))
  · have : x.card + i.val = j.val := congrArg Fin.val (Option.some.inj h)
    omega

theorem partlyMarked_marked :
    ((marked id).obj x).partlyMarked = PartlyMarked.ofMarked.obj x :=
  congrArg₂ PartlyMarked.mk (card_rest_marked x).1
    (Set.eq_univ_of_forall fun _ h => by cases h)

/-- The added points as marks, the others by their numbers. -/
def markedName (n : ℕ) : Fin (n + k) → Fin k ⊕ ℕ :=
  Fin.addCases (fun i => .inr i.val) Sum.inl

theorem markedName_castAdd (n : ℕ) (i : Fin n) :
    markedName n (Fin.castAdd k i) = .inr i.val :=
  Fin.addCases_left i

theorem markedName_natAdd (n : ℕ) (i : Fin k) : markedName n (Fin.natAdd n i) = .inl i :=
  Fin.addCases_right i

theorem place_marked {i : Fin ((marked id).obj x).partlyMarked.card} {i' : Fin x.card}
    (h : i.val = i'.val) : ((marked id).obj x).place (.inl i) = Fin.castAdd k i' :=
  Fin.ext (((card_rest_marked x).2 i).trans h)

theorem markedName_place (p : ((marked id).obj x).partlyMarked.Pos) :
    markedName x.card (((marked id).obj x).place p) =
      Sum.map id Fin.val (PartlyMarked.posIncl p) := by
  rcases p with i | ⟨i, hi⟩
  · rw [place_marked x (i' := Fin.cast (card_rest_marked x).1 i) rfl]
    exact markedName_castAdd _ _
  · exact markedName_natAdd _ i

/-- The inclusions of `⟨k⟩` as marked points are the sets with all marks. -/
theorem marked_comp_toPartlyMarked (k : ℕ) :
    marked.{u} id ⋙ toPartlyMarked k = PartlyMarked.ofMarked := by
  refine CategoryTheory.Functor.hext partlyMarked_marked fun x y f => ?_
  refine PartlyMarked.hom_heq (partlyMarked_marked x) (partlyMarked_marked y) fun i i' h => ?_
  refine (toFun_mapPartlyMarked ((marked id).map f) (markedName_place y) i).trans ?_
  rw [place_marked x h]
  refine (congrArg (Option.map (markedName y.card)) (show keepMap id f (Fin.castAdd k i') =
    (f i').map (Sum.elim (Fin.natAdd y.card) (Fin.castAdd k)) from Fin.addCases_left i')).trans ?_
  rw [Option.map_map]
  refine congrArg (Option.map · (f i')) (funext ?_)
  rintro (j | j)
  · exact markedName_natAdd _ j
  · exact markedName_castAdd _ j

/-- Forgetting the marked points is losing all marks. -/
theorem nerveHomotopy_forgetMarks_comp (k : ℕ) :
    nerveHomotopy (forgetMarks.{u} id) ≫ nerveMap (toPartlyMarked k) =
      nerveHomotopy PartlyMarked.lose := by
  rw [nerveHomotopy_whiskerRight]
  refine nerveHomotopy_congr (marked_comp_toPartlyMarked k)
    (congrArg (MarkedFin.collapse ⋙ ·) (nullMap_comp_toPartlyMarked k)) fun x => ?_
  refine PartlyMarked.hom_heq (partlyMarked_marked x) (partlyMarked_nullMap _) fun i i' h => ?_
  refine (toFun_mapPartlyMarked ((forgetMarks id).app x) (nullMap_place _) i).trans ?_
  rw [place_marked x h]
  exact congrArg (Option.map (Sum.inr ∘ Fin.val))
    (show MarkedPos.fstPart x.card k (Fin.castAdd k i') = some i' from Fin.addCases_left i')

end Marked

end SemiInertFrom

end InfinityCat
