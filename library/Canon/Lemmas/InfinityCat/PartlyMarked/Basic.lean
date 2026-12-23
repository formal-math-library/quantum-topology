/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.MarkedFinSet
import Canon.InfinityCat.NerveHomotopy

/-!
# Finite sets with marked points that may be lost

The finite sets with a base point and marked points indexed by `ι` are joined to the pointed finite
sets by letting marked points become the base point, one after the other.  An object is a finite set
with the marks that are left; a morphism fixes the marks that are left at its end and sends the
others to the base point.  The sets with all marks and those with none are the two ends.

## Main definitions

* `InfinityCat.PartlyMarked ι`: the category.
* `InfinityCat.PartlyMarked.collapse`: all marked points become the base point.
* `InfinityCat.PartlyMarked.Keeps φ`, `InfinityCat.PartlyMarked.relabel φ`: some of the marks are
  left, and they are renamed.
* `InfinityCat.PartlyMarked.ofMarked`, `InfinityCat.PartlyMarked.ofPointed`: the two ends, with
  `InfinityCat.PartlyMarked.lose` from the first to the last.
* `InfinityCat.PartlyMarked.single`: all points but one are forgotten.
-/

universe u

open CategoryTheory

noncomputable section

namespace InfinityCat

namespace MarkedPos

variable {ι : Type} {m n : ℕ}

open Classical in
/-- The marked points outside a set of marks become the base point. -/
def lose (A : Set ι) (x : MarkedPos ι n) : MarkedPos ι n :=
  x.relabel fun a => if a ∈ A then some a else none

theorem lose_marked {A : Set ι} {a : ι} (h : a ∈ A) :
    lose A (marked a : MarkedPos ι n) = marked a := by
  classical
  exact congrArg (Option.map Sum.inl) (if_pos h)

theorem lose_marked_of_notMem {A : Set ι} {a : ι} (h : a ∉ A) :
    lose A (marked a : MarkedPos ι n) = base := by
  classical
  exact congrArg (Option.map Sum.inl) (if_neg h)

end MarkedPos

/-- A finite set with a base point and some of the marked points indexed by `ι`. -/
structure PartlyMarked (ι : Type) : Type u where
  /-- The number of ordinary points. -/
  card : ℕ
  /-- The marks that are left. -/
  marks : Set ι

namespace PartlyMarked

variable {ι : Type}

/-- A morphism: a map of the sets that fixes the marked points that are left at its end, the others
going to the base point. -/
@[ext]
structure Hom (x y : PartlyMarked.{u} ι) where
  /-- The values at the ordinary points. -/
  toFun : Fin x.card → MarkedPos ι y.card
  /-- The marks at the end are marks at the start. -/
  marks_le : y.marks ⊆ x.marks
  /-- The marked points among the values are left. -/
  mem_marks : ∀ i a, toFun i = MarkedPos.marked a → a ∈ y.marks

instance : Category.{0} (PartlyMarked.{u} ι) where
  Hom := Hom
  id x := ⟨MarkedPos.elem, subset_rfl, fun _ _ h => by simp at h⟩
  comp {x y z} f g :=
    { toFun := fun i => ((f.toFun i).lose z.marks).bind g.toFun
      marks_le := g.marks_le.trans f.marks_le
      mem_marks := fun i a h => by
        rcases hi : f.toFun i with _ | b | j
        · rw [hi] at h
          cases h
        · rw [hi] at h
          by_cases hb : b ∈ z.marks
          · rw [MarkedPos.lose_marked hb] at h
            cases h
            exact hb
          · rw [MarkedPos.lose_marked_of_notMem hb] at h
            cases h
        · rw [hi] at h
          exact g.mem_marks j a h }
  id_comp f := Hom.ext (funext fun i => rfl)
  comp_id {x y} f := Hom.ext (funext fun i => by
    change ((f.toFun i).lose y.marks).bind MarkedPos.elem = f.toFun i
    rcases hi : f.toFun i with _ | b | j
    · rfl
    · rw [MarkedPos.lose_marked (f.mem_marks i b hi)]
      rfl
    · rfl)
  assoc {x y z w} f g h := Hom.ext (funext fun i => by
    change ((((f.toFun i).lose z.marks).bind g.toFun).lose w.marks).bind h.toFun =
      ((f.toFun i).lose w.marks).bind fun j => ((g.toFun j).lose w.marks).bind h.toFun
    rcases hi : f.toFun i with _ | b | j
    · rfl
    · by_cases hb : b ∈ w.marks
      · rw [MarkedPos.lose_marked hb, MarkedPos.lose_marked (h.marks_le hb)]
        change ((MarkedPos.marked b).lose w.marks).bind h.toFun = _
        rw [MarkedPos.lose_marked hb]
        rfl
      · rw [MarkedPos.lose_marked_of_notMem hb]
        by_cases hb' : b ∈ z.marks
        · rw [MarkedPos.lose_marked hb']
          change ((MarkedPos.marked b).lose w.marks).bind h.toFun = _
          rw [MarkedPos.lose_marked_of_notMem hb]
          rfl
        · rw [MarkedPos.lose_marked_of_notMem hb']
          rfl
    · rfl)

/-- The points of a set with some marks: the ordinary ones and the marks that are left. -/
abbrev Pos (x : PartlyMarked.{u} ι) : Type :=
  Fin x.card ⊕ {a : ι // a ∈ x.marks}

open Classical in
/-- The image of a point, if it is not the base point. -/
def Hom.pos {x y : PartlyMarked.{u} ι} (f : x ⟶ y) : x.Pos → Option y.Pos :=
  let mark (a : ι) : Option y.Pos := if h : a ∈ y.marks then some (.inr ⟨a, h⟩) else none
  Sum.elim (fun i => Option.bind (f.toFun i) (Sum.elim mark fun j => some (.inl j)))
    fun a => mark a.1

/-- All marked points become the base point. -/
def collapse : PartlyMarked.{u} ι ⥤ FinPtd.{u} where
  obj x := FinPtd.of x.card
  map f := fun i => (f.toFun i).elem?
  map_id _ := rfl
  map_comp {x y z} f g := funext fun i => by
    change (((f.toFun i).lose z.marks).bind g.toFun).elem? =
      (f.toFun i).elem?.bind fun j => (g.toFun j).elem?
    rcases f.toFun i with _ | b | j
    · rfl
    · by_cases hb : b ∈ z.marks
      · rw [MarkedPos.lose_marked hb]
        rfl
      · rw [MarkedPos.lose_marked_of_notMem hb]
        rfl
    · rfl

variable {κ : Type}

/-- The marks on which `φ` is defined are left. -/
def Keeps (φ : ι → Option κ) : ObjectProperty (PartlyMarked.{u} ι) :=
  fun x => ∀ b, φ b ≠ none → b ∈ x.marks

/-- As long as they are left, the marks on which `φ` is defined are renamed and the others
forgotten. -/
def relabel (φ : ι → Option κ) : (Keeps.{u} φ).FullSubcategory ⥤ MarkedFin.{u} κ where
  obj x := MarkedFin.of x.obj.card
  map f := fun i => (f.hom.toFun i).relabel φ
  map_id _ := rfl
  map_comp {x y z} f g := funext fun i => by
    change (((f.hom.toFun i).lose z.obj.marks).bind g.hom.toFun).relabel φ =
      ((f.hom.toFun i).relabel φ).bind fun j => (g.hom.toFun j).relabel φ
    rcases f.hom.toFun i with _ | b | j
    · rfl
    · change _ = MarkedPos.bind ((φ b).map Sum.inl) _
      by_cases hb : b ∈ z.obj.marks
      · rw [MarkedPos.lose_marked hb]
        change (φ b).map Sum.inl = _
        cases φ b <;> rfl
      · rw [MarkedPos.lose_marked_of_notMem hb]
        have h : φ b = none := not_not.1 fun h => hb (z.property b h)
        rw [h]
        rfl
    · rfl

/-- Forgetting the renamed marks is forgetting all marks. -/
theorem relabel_comp_collapse (φ : ι → Option κ) :
    relabel.{u} φ ⋙ MarkedFin.collapse = (Keeps φ).ι ⋙ collapse := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change ((f.hom.toFun i).relabel φ).elem? = (f.hom.toFun i).elem?
  rcases f.hom.toFun i with _ | b | j
  · rfl
  · change Option.bind ((φ b).map Sum.inl) _ = none
    cases φ b <;> rfl
  · rfl

/-- The sets with all marks. -/
def ofMarked : MarkedFin.{u} ι ⥤ PartlyMarked.{u} ι where
  obj x := ⟨x.card, Set.univ⟩
  map f := ⟨f, subset_rfl, fun _ _ _ => Set.mem_univ _⟩
  map_id _ := rfl
  map_comp {x y z} f g := Hom.ext (funext fun i => by
    change (f i).bind g = ((f i).lose Set.univ).bind g
    rcases f i with _ | b | j
    · rfl
    · rw [MarkedPos.lose_marked (Set.mem_univ b)]
    · rfl)

/-- The sets without marks. -/
def ofPointed : FinPtd.{u} ⥤ PartlyMarked.{u} ι where
  obj x := ⟨x.card, ∅⟩
  map f := ⟨fun i => (f i).map Sum.inr, subset_rfl, fun i a h => by
    change Option.map Sum.inr (f i) = _ at h
    cases hf : f i with
    | none => rw [hf] at h; cases h
    | some j => rw [hf] at h; cases h⟩
  map_id _ := rfl
  map_comp {x y z} f g := Hom.ext (funext fun i => by
    change Option.map Sum.inr ((f i).bind g) =
      (MarkedPos.lose ∅ ((f i).map Sum.inr)).bind fun j => (g j).map Sum.inr
    cases f i <;> rfl)

/-- The sets with the one mark `a`. -/
def ofMark (a : ι) : MarkedFin.{u} Unit ⥤ PartlyMarked.{u} ι where
  obj x := ⟨x.card, {a}⟩
  map f := ⟨fun i => (f i).relabel fun _ => some a, subset_rfl, fun i b h => by
    change MarkedPos.relabel _ (f i) = _ at h
    rcases hf : f i with _ | c | j
    · rw [hf] at h
      cases h
    · rw [hf] at h
      cases h
      exact rfl
    · rw [hf] at h
      cases h⟩
  map_id _ := rfl
  map_comp {x y z} f g := Hom.ext (funext fun i => by
    change ((f i).bind g).relabel _ =
      (((f i).relabel fun _ => some a).lose {a}).bind fun j => (g j).relabel _
    rcases f i with _ | b | j
    · rfl
    · change (MarkedPos.marked a : MarkedPos ι _) = ((MarkedPos.marked a).lose {a}).bind _
      rw [MarkedPos.lose_marked (Set.mem_singleton a)]
      rfl
    · rfl)

/-- The set with one point only, which is ordinary or the mark `a`. -/
def one : Option ι → PartlyMarked.{u} ι
  | none => ⟨1, ∅⟩
  | some a => ⟨0, {a}⟩

/-- The mark of a point, if it has one. -/
def color {x : PartlyMarked.{u} ι} : x.Pos → Option ι :=
  Sum.elim (fun _ => none) fun a => some a.1

/-- All points but one are forgotten. -/
def single {x : PartlyMarked.{u} ι} : (z : x.Pos) → (x ⟶ one (color z))
  | .inl i => ⟨fun j => if j = i then MarkedPos.elem (0 : Fin 1) else MarkedPos.base,
      Set.empty_subset _, fun j a h => by
        split_ifs at h
        cases h⟩
  | .inr a => ⟨fun _ => MarkedPos.base, Set.singleton_subset_iff.2 a.2, fun _ _ h => by cases h⟩

/-- All marks are lost at once. -/
def lose : ofMarked.{u} (ι := ι) ⟶ MarkedFin.collapse ⋙ ofPointed where
  app x := ⟨MarkedPos.elem, Set.empty_subset _, fun _ _ h => by cases h⟩
  naturality x y f := Hom.ext (funext fun i => by
    change ((f i).lose ∅).bind MarkedPos.elem = (f i).elem?.map Sum.inr
    rcases f i with _ | b | j
    · rfl
    · rw [MarkedPos.lose_marked_of_notMem (Set.notMem_empty b)]
      rfl
    · rfl)

end PartlyMarked

end InfinityCat
