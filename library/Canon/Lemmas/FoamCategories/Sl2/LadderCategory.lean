/-
Ladders over fixed labels as the objects of a category, and elementary foams on top of them.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The category of ladders over fixed labels

For a family `R` of relations between foams, the ladders over the labels `x` are the objects of a
category. Its morphisms are the combinations of foams modulo `R`. Writing a rung on top of a ladder
is a functor, and an elementary foam on top of a ladder is natural: it passes the foams below it.

## Main definitions

* `FoamCat.Sl2.LadderOver R x`: the ladders over the labels `x`.
* `FoamCat.Sl2.LadderOver.rung`: the functor that writes a rung on top.
* `FoamCat.Sl2.LadderOver.label`: the labels above a ladder.
* `FoamCat.Sl2.LadderOver.cup`, `cap`, `dot`, `dotAt`, `merge`, `split`, `cross`: the elementary
  foams on top of a ladder.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The ladders over the labels `x`. Their morphisms are the combinations of foams modulo the
relations `R`. -/
structure LadderOver (R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m))
    (x : Option (Labels m)) : Type where
  /-- The rungs, from the top down. -/
  word : List (Rung m)

variable {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m)}
  {x : Option (Labels m)}

/-- An elementary foam on top of a word passes the foams on that word. -/
theorem foamCell_interchange {s t : List (Rung m)} {c : Cell m} (hc : c ∈ foamCells x s t)
    {lo hi : List (Rung m)} (p : Piece m lo hi) :
    foamCell x [] p s * whisk ℤ p.cod [] c - whisk ℤ p.dom [] c * foamCell x [] p t ∈
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod R x (p.dom ++ s) (p.cod ++ t) := by
  by_cases h : wordAct Rung.act s x = wordAct Rung.act t x
  · have e := exchange_mem_ideal (R := R) hc (n := foamCell (wordAct Rung.act s x) [] p [])
      (foamCell_mem_of_eq (List.append_nil _) (List.append_nil _))
    have e1 : ∀ w, wordAct Rung.act w x = wordAct Rung.act s x →
        whisk ℤ [] w (foamCell (wordAct Rung.act s x) [] p []) = foamCell x [] p w :=
      fun w hw => by rw [← hw, whisk_foamCell, List.nil_append, List.nil_append]
    rwa [e1 s rfl, e1 t h.symm] at e
  · rw [FoamCat.eq_zero_of_mem_cells_of_wordAct_ne hc h]
    simp

namespace LadderOver

instance : Category (LadderOver R x) where
  Hom u v := Hom₂ ℤ Rung.act Gen.reg Gen.dom Gen.cod R x u.word v.word
  id u := Hom₂.one R x u.word
  comp := Hom₂.comp
  id_comp := Hom₂.one_comp
  comp_id := Hom₂.comp_one
  assoc := Hom₂.comp_assoc

instance : Preadditive (LadderOver R x) where
  homGroup _ _ := Hom₂.addCommGroup ..
  add_comp _ _ _ f f' g := Hom₂.add_comp f f' g
  comp_add _ _ _ f g g' := Hom₂.comp_add f g g'

/-- Writing a rung on top. -/
def rung (r : Rung m) : LadderOver R x ⥤ LadderOver R x where
  obj u := ⟨r :: u.word⟩
  map f := Hom₂.whisker [r] [] rfl (List.append_nil _) (List.append_nil _) f
  map_id _ := Hom₂.mk_congr (map_one _)
  map_comp f g := Hom₂.whisker_comp [r] [] rfl (List.append_nil _) (List.append_nil _)
    (List.append_nil _) f g

instance (r : Rung m) : (rung r : LadderOver R x ⥤ LadderOver R x).Additive where
  map_add := Hom₂.whisker_add [r] [] rfl (List.append_nil _) (List.append_nil _) _ _

/-- Writing a rung labelled `1` on top. -/
abbrev single (a : Step m) : LadderOver R x ⥤ LadderOver R x := rung (.single a)

/-- Writing a rung labelled `2` on top. -/
abbrev double (a : Step m) : LadderOver R x ⥤ LadderOver R x := rung (.double a)

/-! ### Labels -/

/-- The labels above a ladder. -/
def top (u : LadderOver R x) : Option (Labels m) := wordAct Rung.act u.word x

/-- The label of an upright above a ladder, with the value `0` for the zero object. -/
def label (u : LadderOver R x) (j : Fin m) : ℕ := u.top.elim 0 fun ℓ => ℓ j

/-- No label exceeds `2`. -/
theorem label_le_two (u : LadderOver R x) (j : Fin m) : u.label j ≤ 2 := by
  rcases hu : u.top with _ | ℓ
  · simp [label, hu]
  · simpa [label, hu] using Nat.le_of_lt_succ (ℓ j).isLt

/-- A ladder with a label that is not `0` is not the zero object. -/
theorem exists_top {u : LadderOver R x} {j : Fin m} (h : u.label j ≠ 0) :
    ∃ ℓ : Labels m, u.top = some ℓ ∧ ∀ i, (ℓ i : ℕ) = u.label i := by
  rcases hu : u.top with _ | ℓ
  · simp [label, hu] at h
  · exact ⟨ℓ, rfl, fun i => by simp [label, hu]⟩

/-- The zero object stays zero under a further rung. -/
theorem top_single_of_none {u : LadderOver R x} (h : u.top = none) (a : Step m) :
    ((single a).obj u).top = none :=
  congrArg (Rung.single a).act h

/-- A rung labelled `1` reaches the zero object when the labels below it do not allow it. -/
theorem top_single_eq_none {a : Step m} {u : LadderOver R x} :
    ((single a).obj u).top = none ↔ u.label a.source = 0 ∨ 1 < u.label a.target := by
  change (Rung.single a).act u.top = none ↔ _
  rcases hu : u.top with _ | ℓ
  · simp [label, hu]
  · rw [label, label, hu, Option.elim_some, Option.elim_some, Rung.act]
    split_ifs with h <;> simp only [Rung.label, Rung.step] at h
    · exact iff_of_false id (by omega)
    · exact iff_of_true rfl (by omega)

/-- The labels below a rung labelled `1` with a label above it that is not `0`. -/
theorem label_of_single {a : Step m} {u : LadderOver R x} {j : Fin m}
    (h : ((single a).obj u).label j ≠ 0) : u.label a.source ≠ 0 ∧ u.label a.target ≤ 1 := by
  rw [← not_lt, ← not_or, ← top_single_eq_none]
  exact fun e => h (by simp [label, e])

/-- The labels above a rung labelled `1`. -/
theorem label_single {a : Step m} {u : LadderOver R x} (hs : u.label a.source ≠ 0)
    (ht : u.label a.target ≤ 1) :
    ((single a).obj u).label a.source + 1 = u.label a.source ∧
      ((single a).obj u).label a.target = u.label a.target + 1 ∧
        ∀ j, j ≠ a.source → j ≠ a.target → ((single a).obj u).label j = u.label j := by
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top hs
  rw [← hℓ] at hs ht
  have e : ((single a).obj u).top = _ :=
    (congrArg (Rung.single a).act hu).trans
      (dif_pos (c := 1 ≤ (ℓ a.source : ℕ) ∧ (ℓ a.target : ℕ) + 1 ≤ 2) ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, fun j hj hj' => ?_⟩ <;>
  simp only [label, e, hu, Option.elim_some, Rung.step, Rung.label, Function.update_self,
    Function.update_of_ne a.source_ne_target]
  · omega
  · rw [Function.update_of_ne hj', Function.update_of_ne hj]

/-! ### Elementary foams on top of a ladder -/

/-- The morphism given by a combination of foams. -/
def homMk {u v : LadderOver R x} (c : Cell m) (hc : c ∈ foamCells x u.word v.word) : u ⟶ v :=
  Hom₂.mk R c hc

/-- Every morphism is given by a combination of foams. -/
theorem exists_homMk {u v : LadderOver R x} (f : u ⟶ v) :
    ∃ (c : Cell m) (hc : c ∈ foamCells x u.word v.word), f = homMk c hc :=
  Hom₂.exists_mk f

/-- A combination of foams below two rungs. -/
theorem rung_map_rung_map (r r' : Rung m) {u v : LadderOver R x} {c : Cell m}
    (hc : c ∈ foamCells x u.word v.word) :
    (rung r).map ((rung r').map (homMk c hc : u ⟶ v)) =
      homMk (u := (rung r).obj ((rung r').obj u)) (v := (rung r).obj ((rung r').obj v))
        (whisk ℤ [r, r'] [] c) (whisk_left_mem_cells [r, r'] hc) :=
  Hom₂.mk_congr (whisk_whisk _ _ _ _ _)

variable {a b : Step m}

/-- Creating a rung after the opposite one. -/
def cup (h : a.reverse = b) (u : LadderOver R x) : u ⟶ (single a).obj ((single b).obj u) :=
  homMk (foamCell x [] (.create a) u.word) (foamCell_mem_of_eq rfl (by rw [← h]; rfl))

/-- Annihilating a rung after the opposite one. -/
def cap (h : a.reverse = b) (u : LadderOver R x) : (single a).obj ((single b).obj u) ⟶ u :=
  homMk (foamCell x [] (.annihilate a) u.word) (foamCell_mem_of_eq (by rw [← h]; rfl) rfl)

/-- A dot on the top rung. -/
def dot (a : Step m) (u : LadderOver R x) : (single a).obj u ⟶ (single a).obj u :=
  homMk (foamCell x [] (.rungDot a) u.word) (foamCell_mem_of_eq rfl rfl)

/-- A dot on an upright above a ladder. -/
def dotAt (j : Fin m) (u : LadderOver R x) : u ⟶ u :=
  homMk (foamCell x [] (.dot j) u.word) (foamCell_mem_of_eq rfl rfl)

/-- Closing two rungs. -/
def merge (a : Step m) (u : LadderOver R x) :
    (single a).obj ((single a).obj u) ⟶ (double a).obj u :=
  homMk (foamCell x [] (.merge a) u.word) (foamCell_mem_of_eq rfl rfl)

/-- Opening a rung labelled `2`. -/
def split (a : Step m) (u : LadderOver R x) :
    (double a).obj u ⟶ (single a).obj ((single a).obj u) :=
  homMk (foamCell x [] (.split a) u.word) (foamCell_mem_of_eq rfl rfl)

/-- Moving two rungs past each other. -/
def cross (a b : Step m) (u : LadderOver R x) :
    (single a).obj ((single b).obj u) ⟶ (single b).obj ((single a).obj u) :=
  homMk (foamCell x [] (.exchange a b) u.word) (foamCell_mem_of_eq rfl rfl)

/-- Closing and then opening two rungs. -/
def pinch (a : Step m) (u : LadderOver R x) :
    (single a).obj ((single a).obj u) ⟶ (single a).obj ((single a).obj u) :=
  merge a u ≫ split a u

/-- Moving a rung and the opposite one past each other. -/
def slide (h : a.reverse = b) (h' : b.reverse = a) (u : LadderOver R x) :
    (single a).obj ((single b).obj u) ⟶ (single b).obj ((single a).obj u) :=
  cup h' _ ≫ (single b).map (pinch a _ ≫ (single a).map (cap h u))

section Naturality

variable {u v : LadderOver R x} (f : u ⟶ v)

/-- Foams below the ends of a creation pass it. -/
@[reassoc]
theorem cup_naturality (h : a.reverse = b) :
    f ≫ cup h v = cup h u ≫ (single a).map ((single b).map f) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  subst h
  rw [rung_map_rung_map]
  have e := foamCell_interchange (R := R) hc (.create a)
  rw [show (Piece.create a).dom = [] from rfl, whisk_nil] at e
  exact (Hom₂.mk_eq_mk_iff.2 e).symm

/-- Foams below an annihilation pass it. -/
@[reassoc]
theorem cap_naturality (h : a.reverse = b) :
    (single a).map ((single b).map f) ≫ cap h v = cap h u ≫ f := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  subst h
  rw [rung_map_rung_map]
  have e := foamCell_interchange (R := R) hc (.annihilate a)
  rw [show (Piece.annihilate a).cod = [] from rfl, whisk_nil] at e
  exact (Hom₂.mk_eq_mk_iff.2 e).symm

/-- Foams below a dot pass it. -/
@[reassoc]
theorem dot_naturality (a : Step m) : (single a).map f ≫ dot a v = dot a u ≫ (single a).map f := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  exact (Hom₂.mk_eq_mk_iff.2 (foamCell_interchange (R := R) hc (.rungDot a))).symm

/-- Foams below an exchange pass it. -/
@[reassoc]
theorem cross_naturality (a b : Step m) :
    (single a).map ((single b).map f) ≫ cross a b v =
      cross a b u ≫ (single b).map ((single a).map f) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  rw [rung_map_rung_map, rung_map_rung_map]
  exact (Hom₂.mk_eq_mk_iff.2 (foamCell_interchange (R := R) hc (.exchange a b))).symm

/-- Foams below two rungs pass their closing and opening. -/
@[reassoc]
theorem pinch_naturality (a : Step m) :
    (single a).map ((single a).map f) ≫ pinch a v =
      pinch a u ≫ (single a).map ((single a).map f) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  have e : (single a).map ((single a).map (homMk c hc)) ≫ merge a v =
      merge a u ≫ (double a).map (homMk c hc) := by
    rw [rung_map_rung_map]
    exact (Hom₂.mk_eq_mk_iff.2 (foamCell_interchange (R := R) hc (.merge a))).symm
  have e' : (double a).map (homMk c hc) ≫ split a v =
      split a u ≫ (single a).map ((single a).map (homMk c hc)) := by
    rw [rung_map_rung_map]
    exact (Hom₂.mk_eq_mk_iff.2 (foamCell_interchange (R := R) hc (.split a))).symm
  rw [pinch, reassoc_of% e, e', pinch, Category.assoc]

/-- Foams below a rung and the opposite one pass the move of these past each other. -/
theorem slide_naturality (h : a.reverse = b) (h' : b.reverse = a) :
    (single a).map ((single b).map f) ≫ slide h h' v =
      slide h h' u ≫ (single b).map ((single a).map f) := by
  rw [slide, cup_naturality_assoc, ← Functor.map_comp, pinch_naturality_assoc,
    ← Functor.map_comp, cap_naturality, slide, Category.assoc, ← Functor.map_comp,
    Category.assoc, Functor.map_comp]
  simp only [Functor.map_comp]

end Naturality

end LadderOver

end FoamCat.Sl2
