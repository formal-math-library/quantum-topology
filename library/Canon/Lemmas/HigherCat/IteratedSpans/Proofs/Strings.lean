import Canon.CobordismGeneral.Algebras.Proofs.AdjunctionCell
import Canon.Lemmas.HigherCat.IteratedSpans.CellShapes

/-!
# The universal adjunction of a map of spaces

A map of spaces `f : M → G` gives a span from `M` to `G` and one back.  The strings of such spans
are the fibre powers of `f`: in a string of the places `0, …, 4`, where `M` stands at the marked
places `1` and `3` and `G` at the others, the value at an interval is the fibre power indexed by the
marked places in it.  So the maps of these strings are given by maps of sets of marked places.  The
unit and the counit of the adjunction between the two spans are of this kind, and the conditions of
an adjunction are equalities between maps of small finite sets.

## Main definitions

* `HigherCat.SpanLegs.AdjString a`: the strings of places with `a` steps.
* `HigherCat.SpanLegs.adjStrings`: the simplicial category of strings.
* `HigherCat.SpanLegs.stringAdjunction`: the adjunction in it.
-/

open CategoryTheory Simplicial Opposite CobordismGeneral.Algebras

namespace HigherCat.SpanLegs

/-- A string of places. -/
structure AdjString (a : SimplexCategory) : Type 1 where
  /-- The place of a vertex. -/
  place : Fin (a.len + 1) →o Fin 5

namespace AdjString

variable {a b : SimplexCategory}

/-- The marked places in an interval. -/
def marks (σ : AdjString a) : NonemptyInterval (Fin (a.len + 1)) ⥤ Type where
  obj I := {c : Fin 5 // (c = 1 ∨ c = 3) ∧ σ.place I.fst ≤ c ∧
    c ≤ σ.place I.snd}
  map h := ↾fun c => ⟨c.1, c.2.1, (σ.place.monotone (leOfHom h).1).trans c.2.2.1,
    c.2.2.2.trans (σ.place.monotone (leOfHom h).2)⟩

instance : Category.{0} (AdjString a) where
  Hom σ τ := {α : τ.marks ⟶ σ.marks // ∀ i, Function.Bijective (α.app (NonemptyInterval.pure i))}
  id σ := ⟨𝟙 _, fun _ => Function.bijective_id⟩
  comp α β := ⟨β.1 ≫ α.1, fun i => (α.2 i).comp (β.2 i)⟩

end AdjString

/-- The simplicial category of strings. -/
def adjStrings : SimplexCategoryᵒᵖ ⥤ Cat.{0, 1} where
  obj a := Cat.of (AdjString a.unop)
  map θ := Functor.toCatHom
    { obj σ := ⟨σ.place.comp θ.unop.toOrderHom⟩
      map α := ⟨Functor.whiskerLeft (intervalMap θ.unop.toOrderHom).monotone.functor α.1,
        fun i => α.2 _⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace AdjString

variable {a b : SimplexCategory}

/-- Maps of strings are determined by the places. -/
theorem hom_ext {σ τ : AdjString a} {α β : σ ⟶ τ}
    (h : ∀ I (c : τ.marks.obj I), (α.1.app I c).1 = (β.1.app I c).1) : α = β :=
  Subtype.ext (NatTrans.ext (funext fun I => by
    ext c
    exact Subtype.ext (h I c)))

theorem eqToHom_app {σ τ : AdjString a} (h : σ = τ) (I) (c : τ.marks.obj I) :
    ((eqToHom h).1.app I c).1 = c.1 := by
  subst h
  rfl

theorem eqToHom_comp_app {σ τ υ : AdjString a} (h : σ = τ) (α : τ ⟶ υ) (I) (c : υ.marks.obj I) :
    ((eqToHom h ≫ α).1.app I c).1 = (α.1.app I c).1 := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The map of strings that takes all marked places to one. -/
def collapse (σ τ : AdjString a) (x : Fin 5) (hx : x = 1 ∨ x = 3)
    (h : ∀ i j, i ≤ j → (∃ c : Fin 5, (c = 1 ∨ c = 3) ∧ τ.place i ≤ c ∧
      c ≤ τ.place j) → σ.place i ≤ x ∧ x ≤ σ.place j)
    (h' : ∀ i, σ.place i = 1 ∨ σ.place i = 3 → τ.place i = 1 ∨ τ.place i = 3) : σ ⟶ τ :=
  ⟨{ app I := ↾fun c => ⟨x, hx, h I.fst I.snd I.fst_le_snd ⟨c.1, c.2⟩⟩
     naturality _ _ _ := rfl },
    fun i => ⟨fun c c' _ => Subtype.ext ((c.2.2.2.antisymm c.2.2.1).trans
      (c'.2.2.2.antisymm c'.2.2.1).symm), fun d => by
        have hd : d.1 = σ.place i := d.2.2.2.antisymm d.2.2.1
        have hc := h' i (hd ▸ d.2.1)
        have hx := h i i le_rfl ⟨_, hc, le_rfl, le_rfl⟩
        exact ⟨⟨_, hc, le_rfl, le_rfl⟩, Subtype.ext ((hx.2.antisymm hx.1).trans hd.symm)⟩⟩⟩

end AdjString

/-- The universal string. -/
def fullString : adjStrings.obj (op ⦋4⦌) :=
  AdjString.mk (a := ⦋4⦌) OrderHom.id

open AdjString

/-- A map to a string all of whose marked places are at `x` is determined by its value. -/
theorem AdjString.hom_eq_eqToHom {a : SimplexCategory} {σ τ : AdjString a} {α : σ ⟶ τ} (e : σ = τ)
    {x : Fin 5} (hα : ∀ I c, (α.1.app I c).1 = x)
    (hx : ∀ i j (c : Fin 5), c = 1 ∨ c = 3 → τ.place i ≤ c → c ≤ τ.place j → c = x) :
    α = eqToHom e :=
  hom_ext fun I c => (hα I c).trans
    ((hx I.fst I.snd c.1 c.2.1 c.2.2.1 c.2.2.2).symm.trans (eqToHom_app e I c).symm)

/-- There is at most one map to a string without marked places. -/
theorem AdjString.hom_eq_of_unmarked {a : SimplexCategory} {σ τ : AdjString a} {α β : σ ⟶ τ}
    (h : ∀ i j (c : Fin 5), c = 1 ∨ c = 3 → τ.place i ≤ c → ¬c ≤ τ.place j) : α = β :=
  hom_ext fun I c => (h I.fst I.snd c.1 c.2.1 c.2.2.1 c.2.2.2).elim

/-- The adjunction. -/
def stringAdjunction : ChainAdjunction adjStrings fullString where
  T :=
    { hom := collapse (a := ⦋2⦌) (chainTriangle adjStrings fullString 0 1 2)
        (chainTriangle adjStrings fullString 2 3 4) 1 (by decide) (by decide) (by decide)
      inv := collapse (a := ⦋2⦌) (chainTriangle adjStrings fullString 2 3 4)
        (chainTriangle adjStrings fullString 0 1 2) 3 (by decide) (by decide) (by decide)
      hom_inv_id := hom_eq_eqToHom rfl (x := 1) (fun _ _ => rfl) (by decide)
      inv_hom_id := hom_eq_eqToHom rfl (x := 3) (fun _ _ => rfl) (by decide) }
  A := collapse (a := ⦋2⦌) (chainTriangle adjStrings fullString 3 3 4)
    (chainTriangle adjStrings fullString 1 3 4) 3 (by decide) (by decide) (by decide)
  B := collapse (a := ⦋2⦌) (chainTriangle adjStrings fullString 1 2 4)
    (chainTriangle adjStrings fullString 1 2 2) 1 (by decide) (by decide) (by decide)
  C := collapse (a := ⦋2⦌) (chainTriangle adjStrings fullString 0 1 1)
    (chainTriangle adjStrings fullString 0 1 3) 1 (by decide) (by decide) (by decide)
  D := collapse (a := ⦋2⦌) (chainTriangle adjStrings fullString 0 2 3)
    (chainTriangle adjStrings fullString 2 2 3) 3 (by decide) (by decide) (by decide)
  face_A := hom_eq_eqToHom _ (x := 3) (fun _ _ => rfl) (by decide)
  face_B := hom_eq_eqToHom _ (x := 1) (fun _ _ => rfl) (by decide)
  face_C := hom_eq_eqToHom _ (x := 1) (fun _ _ => rfl) (by decide)
  face_D := hom_eq_eqToHom _ (x := 3) (fun _ _ => rfl) (by decide)
  unit_copy := hom_ext fun I c => by
    refine Eq.trans (b := (3 : Fin 5)) rfl (Eq.trans ?_ (eqToHom_comp_app _ _ I c).symm)
    rfl
  counit_copy := hom_eq_of_unmarked (by decide)
  left_triangle := hom_eq_eqToHom _ (x := 1) (fun _ _ => rfl) (by decide)
  right_triangle := hom_eq_eqToHom _ (x := 1) (fun _ _ => rfl) (by decide)

end HigherCat.SpanLegs
