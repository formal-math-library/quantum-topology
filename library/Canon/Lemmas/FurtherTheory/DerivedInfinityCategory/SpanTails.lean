import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.ApexSlice
import Canon.Lemmas.InfinityCat.Stable.SpanCells

/-!
# Cocones on a span in a differential graded nerve

Let a cocone with apex `T` on a span be universal.  A pair of simplices over the two edges of the
span that agree on the other vertices is read through `T` from a single simplex out of `T`, its
tail, and from only one.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.SpanPair`: the pairs.
* `FurtherTheory.DerivedInfinityCategory.SpanPair.exists_tail`,
  `FurtherTheory.DerivedInfinityCategory.SpanPair.tail_unique`: the tail.
-/

universe w v u t

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The first coordinate of a simplex of the square. -/
abbrev coord₁ {a : ℕ} (κ : ((Δ[1] : SSet.{t}) ⊗ Δ[1]) _⦋a⦌) : Fin (a + 1) →o Fin (1 + 1) :=
  stdSimplex.asOrderHom κ.1

/-- The second coordinate of a simplex of the square. -/
abbrev coord₂ {a : ℕ} (κ : ((Δ[1] : SSet.{t}) ⊗ Δ[1]) _⦋a⦌) : Fin (a + 1) →o Fin (1 + 1) :=
  stdSimplex.asOrderHom κ.2

/-- A map on the left after another one. -/
theorem joinHom_comp {a b m n l p : ℕ} (f : Fin (b + 1) →o Fin (a + 1))
    (θ : Fin (m + 1) →o Fin (n + 1)) (g : Fin (l + 1) →o Fin (b + 1))
    (φ : Fin (p + 1) →o Fin (m + 1)) :
    (joinHom f θ).comp (joinHom g φ) = joinHom (f.comp g) (θ.comp φ) := by
  refine OrderHom.ext _ _ (funext fun z => ?_)
  rcases Nat.lt_or_ge (z : ℕ) (l + 1) with hz | hz
  · obtain ⟨w, rfl⟩ : ∃ w, joinLeft l p w = z := ⟨⟨z, hz⟩, rfl⟩
    show joinHom f θ (joinHom g φ _) = _
    rw [joinHom_joinLeft, joinHom_joinLeft, joinHom_joinLeft]
    rfl
  · obtain ⟨w, rfl⟩ : ∃ w, joinRight l p w = z :=
      ⟨⟨z - (l + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hz)⟩
    show joinHom f θ (joinHom g φ _) = _
    rw [joinHom_joinRight, joinHom_joinRight, joinHom_joinRight]
    rfl

/-- The identity on both parts is the identity. -/
theorem joinHom_id (a n : ℕ) :
    joinHom (OrderHom.id (α := Fin (a + 1))) (OrderHom.id (α := Fin (n + 1))) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun z => ?_)
  rcases Nat.lt_or_ge (z : ℕ) (a + 1) with hz | hz
  · obtain ⟨w, rfl⟩ : ∃ w, joinLeft a n w = z := ⟨⟨z, hz⟩, rfl⟩
    exact joinHom_joinLeft _ _ _
  · obtain ⟨w, rfl⟩ : ∃ w, joinRight a n w = z :=
      ⟨⟨z - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hz)⟩
    exact joinHom_joinRight _ _ _

/-- A map of joins on the left part. -/
theorem joinHom_comp_joinLeft {a b m n : ℕ} (f : Fin (b + 1) →o Fin (a + 1))
    (θ : Fin (m + 1) →o Fin (n + 1)) :
    (joinHom f θ).comp (joinLeft b m) = (joinLeft a n).comp f :=
  OrderHom.ext _ _ (funext fun z => joinHom_joinLeft f θ z)

/-- A map of joins on the right part. -/
theorem joinHom_comp_joinRight {a b m n : ℕ} (f : Fin (b + 1) →o Fin (a + 1))
    (θ : Fin (m + 1) →o Fin (n + 1)) :
    (joinHom f θ).comp (joinRight b m) = (joinRight a n).comp θ :=
  OrderHom.ext _ _ (funext fun z => joinHom_joinRight f θ z)

variable {P : Set C} {T : C} {q : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C}
  {c : TopCocone q T} {n : ℕ}

/-- Two simplices over the edges of the span with a common part. -/
structure SpanPair (q : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C) (n : ℕ)
    (x₁ x₂ : Simplex k C (1 + n + 1)) : Prop where
  left₁ : x₁.map (joinLeft 1 n) = q.app _ spanEdge₁
  left₂ : x₂.map (joinLeft 1 n) = q.app _ spanEdge₂
  common : x₁.map (joinHom (b := 0) (OrderHom.const _ 0) OrderHom.id) =
    x₂.map (joinHom (b := 0) (OrderHom.const _ 0) OrderHom.id)

open Classical in
/-- The family of simplices on joins given by the two. -/
def spanFamily {n : ℕ} (x₁ x₂ : Simplex k C (1 + n + 1)) (a : ℕ)
    (κ : (squareSpan : SSet.{t}) _⦋a⦌) : Simplex k C (a + n + 1) :=
  if ∀ l, coord₁ κ.1 l = 0 then x₂.map (joinHom (coord₂ κ.1) OrderHom.id)
  else x₁.map (joinHom (coord₁ κ.1) OrderHom.id)

/-- The family on the side below the first corner. -/
theorem spanFamily_of_coord₁ {x₁ x₂ : Simplex k C (1 + n + 1)} {a : ℕ}
    (κ : (squareSpan : SSet.{max u v}) _⦋a⦌) (hκ : ∀ l, coord₁ κ.1 l = 0) :
    spanFamily x₁ x₂ a κ = x₂.map (joinHom (coord₂ κ.1) OrderHom.id) :=
  if_pos hκ

namespace SpanPair

variable {x₁ x₂ : Simplex k C (1 + n + 1)} (h : SpanPair q n x₁ x₂)
include h

/-- Restrictions along maps that are constant on the left agree. -/
theorem map_eq {a : ℕ} (f : Fin (a + 1) →o Fin (1 + 1)) (hf : ∀ l, f l = 0) :
    x₁.map (joinHom f OrderHom.id) = x₂.map (joinHom f OrderHom.id) := by
  have e : joinHom f (OrderHom.id (α := Fin (n + 1))) =
      (joinHom (b := 0) (a := 1) (OrderHom.const _ 0) OrderHom.id).comp
        (joinHom (OrderHom.const _ 0) OrderHom.id) := by
    rw [joinHom_comp]
    exact congrArg₂ joinHom (OrderHom.ext _ _ (funext hf)) rfl
  rw [e]
  exact congrArg (Simplex.map · (joinHom (OrderHom.const _ 0) OrderHom.id)) h.common

/-- The family on the side to the right of the first corner. -/
theorem spanFamily_of_coord₂ {a : ℕ} (κ : (squareSpan : SSet.{max u v}) _⦋a⦌)
    (hκ : ∀ l, coord₂ κ.1 l = 0) :
    spanFamily x₁ x₂ a κ = x₁.map (joinHom (coord₁ κ.1) OrderHom.id) := by
  by_cases h₁ : ∀ l, coord₁ κ.1 l = 0
  · rw [spanFamily_of_coord₁ κ h₁, h.map_eq _ h₁]
    exact congrArg (fun f => x₂.map (joinHom f OrderHom.id))
      (OrderHom.ext _ _ (funext fun l => (hκ l).trans (h₁ l).symm))
  · exact if_neg h₁

omit h in
/-- Every simplex of the span lies on one of the two sides. -/
theorem coord_cases {a : ℕ} (κ : (squareSpan : SSet.{t}) _⦋a⦌) :
    (∀ l, coord₁ κ.1 l = 0) ∨ ∀ l, coord₂ κ.1 l = 0 :=
  κ.2

/-- The family is the diagram on the left. -/
theorem family_left (a : ℕ) (κ : (squareSpan : SSet.{max u v}) _⦋a⦌) :
    (spanFamily x₁ x₂ a κ).map (joinLeft a n) = q.app (op ⦋a⦌) κ := by
  obtain hκ | hκ := coord_cases κ
  · rw [spanFamily_of_coord₁ κ hκ, map_map, joinHom_comp_joinLeft, ← map_map, h.left₂]
    refine (NatTrans.naturality_apply q (SimplexCategory.mkHom (coord₂ κ.1)).op
      spanEdge₂).symm.trans (congrArg (q.app _) (squareSpan_ext fun l => ⟨?_, ?_⟩))
    · exact ((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _).trans (hκ l).symm
    · exact (by decide : ∀ i : Fin 2, ![0, 1] i = i) _
  · rw [h.spanFamily_of_coord₂ κ hκ, map_map, joinHom_comp_joinLeft, ← map_map, h.left₁]
    refine (NatTrans.naturality_apply q (SimplexCategory.mkHom (coord₁ κ.1)).op
      spanEdge₁).symm.trans (congrArg (q.app _) (squareSpan_ext fun l => ⟨?_, ?_⟩))
    · exact (by decide : ∀ i : Fin 2, ![0, 1] i = i) _
    · exact ((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _).trans (hκ l).symm

/-- The two simplices have the same last vertices. -/
theorem right_eq : x₂.map (joinRight 1 n) = x₁.map (joinRight 1 n) := by
  have e := congrArg (Simplex.map · (joinRight 0 n)) h.common
  simp only [map_map, joinHom_comp_joinRight] at e
  exact e.symm

/-- The family is constant on the right. -/
theorem family_right (a : ℕ) (κ : (squareSpan : SSet.{max u v}) _⦋a⦌) :
    (spanFamily x₁ x₂ a κ).map (joinRight a n) = x₁.map (joinRight 1 n) := by
  obtain hκ | hκ := coord_cases κ
  · rw [spanFamily_of_coord₁ κ hκ, map_map, joinHom_comp_joinRight]
    exact h.right_eq
  · rw [h.spanFamily_of_coord₂ κ hκ, map_map, joinHom_comp_joinRight]
    rfl

/-- The family is natural. -/
theorem family_natural {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1))
    (κ : (squareSpan : SSet.{max u v}) _⦋a⦌) :
    spanFamily x₁ x₂ b ((squareSpan : SSet.{max u v}).map (X := op ⦋a⦌) (Y := op ⦋b⦌)
        (SimplexCategory.mkHom f).op κ) =
      (spanFamily x₁ x₂ a κ).map (joinHom f OrderHom.id) := by
  obtain hκ | hκ := coord_cases κ
  · rw [spanFamily_of_coord₁ κ hκ, spanFamily_of_coord₁ _ fun l => hκ (f l), map_map, joinHom_comp]
    rfl
  · rw [h.spanFamily_of_coord₂ κ hκ, h.spanFamily_of_coord₂ _ fun l => hκ (f l), map_map,
      joinHom_comp]
    rfl

/-- The member of the family at the edge to the right. -/
theorem family_spanEdge₁ : spanFamily x₁ x₂ 1 spanEdge₁.{max u v} = x₁ := by
  rw [h.spanFamily_of_coord₂ spanEdge₁ fun l =>
    (by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) l]
  refine (congrArg x₁.map ?_).trans (map_self x₁)
  refine (congrArg₂ joinHom (OrderHom.ext _ _ (funext fun l => ?_)) rfl).trans (joinHom_id 1 n)
  exact (by decide : ∀ i : Fin 2, ![0, 1] i = i) l

omit h in
/-- The member of the family at the edge below. -/
theorem family_spanEdge₂ : spanFamily x₁ x₂ 1 spanEdge₂.{max u v} = x₂ := by
  rw [spanFamily_of_coord₁ spanEdge₂ fun l =>
    (by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) l]
  refine (congrArg x₂.map ?_).trans (map_self x₂)
  refine (congrArg₂ joinHom (OrderHom.ext _ _ (funext fun l => ?_)) rfl).trans (joinHom_id 1 n)
  exact (by decide : ∀ i : Fin 2, ![0, 1] i = i) l

/-- **The tail of a pair.** -/
theorem exists_tail (hc : c.IsUniversal P) (hP : ∀ j, (x₁.map (joinRight 1 n)).obj j ∈ P) :
    ∃ y : Simplex k C (n + 1), y.obj 0 = T ∧
      y.map (Fin.succOrderEmb _).toOrderHom = x₁.map (joinRight 1 n) ∧
      IsThrough (c.simplex spanEdge₁) y x₁ ∧ IsThrough (c.simplex spanEdge₂) y x₂ := by
  obtain ⟨y, h₀, h₁, hy⟩ := hc.exists_tail (x₁.map (joinRight 1 n)) hP (spanFamily x₁ x₂)
    h.family_left h.family_right h.family_natural
  refine ⟨y, h₀, h₁, ?_, ?_⟩
  · have e := hy 1 spanEdge₁
    rwa [h.family_spanEdge₁] at e
  · have e := hy 1 spanEdge₂
    rwa [family_spanEdge₂] at e

end SpanPair

/-- Simplices read through the apex of a cocone on the span are read through it on every simplex
of the span. -/
theorem isThrough_spanFamily {x₁ x₂ : Simplex k C (1 + n + 1)} (h : SpanPair q n x₁ x₂)
    {y : Simplex k C (n + 1)} (h₁ : IsThrough (c.simplex spanEdge₁) y x₁)
    (h₂ : IsThrough (c.simplex spanEdge₂) y x₂) (a : ℕ) (κ : (squareSpan : SSet.{max u v}) _⦋a⦌) :
    IsThrough (c.simplex κ) y (spanFamily x₁ x₂ a κ) := by
  obtain hκ | hκ := SpanPair.coord_cases κ
  · rw [spanFamily_of_coord₁ κ hκ]
    have e := h₂.map (coord₂ κ.1) OrderHom.id
    rw [extendFirst_id, map_self, c.map_extendLast] at e
    convert e
    refine squareSpan_ext fun l => ⟨?_, ?_⟩
    · exact (hκ l).trans ((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _).symm
    · exact ((by decide : ∀ i : Fin 2, ![0, 1] i = i) _).symm
  · rw [h.spanFamily_of_coord₂ κ hκ]
    have e := h₁.map (coord₁ κ.1) OrderHom.id
    rw [extendFirst_id, map_self, c.map_extendLast] at e
    convert e
    refine squareSpan_ext fun l => ⟨?_, ?_⟩
    · exact ((by decide : ∀ i : Fin 2, ![0, 1] i = i) _).symm
    · exact (hκ l).trans ((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _).symm

/-- The tail of a pair is unique. -/
theorem SpanPair.tail_unique {x₁ x₂ : Simplex k C (1 + n + 1)} (h : SpanPair q n x₁ x₂)
    (hc : c.IsUniversal P) {y y' : Simplex k C (n + 1)} (hy : y.obj 0 = T) (hy' : y'.obj 0 = T)
    (hP : ∀ j : Fin (n + 1), y.obj j.succ ∈ P)
    (e : y.map (Fin.succOrderEmb _).toOrderHom = y'.map (Fin.succOrderEmb _).toOrderHom)
    (h₁ : IsThrough (c.simplex spanEdge₁) y x₁) (h₂ : IsThrough (c.simplex spanEdge₂) y x₂)
    (h₁' : IsThrough (c.simplex spanEdge₁) y' x₁) (h₂' : IsThrough (c.simplex spanEdge₂) y' x₂) :
    y = y' :=
  hc.eq_of_isThrough hy hy' e hP (spanFamily x₁ x₂) (isThrough_spanFamily h h₁ h₂)
    (isThrough_spanFamily h h₁' h₂')

/-- Simplices read through the apex form a pair. -/
theorem spanPair_of_isThrough {x₁ x₂ : Simplex k C (1 + n + 1)} {y : Simplex k C (n + 1)}
    (h₁ : IsThrough (c.simplex spanEdge₁) y x₁) (h₂ : IsThrough (c.simplex spanEdge₂) y x₂) :
    SpanPair q n x₁ x₂ := by
  refine ⟨h₁.map_left.trans (c.map_castSucc _), h₂.map_left.trans (c.map_castSucc _), ?_⟩
  have e₁ := h₁.map (b := 0) (OrderHom.const _ 0) OrderHom.id
  have e₂ := h₂.map (b := 0) (OrderHom.const _ 0) OrderHom.id
  rw [extendFirst_id, map_self, c.map_extendLast] at e₁ e₂
  have e : (squareSpan : SSet.{max u v}).map (X := op ⦋1⦌) (Y := op ⦋0⦌)
      (SimplexCategory.mkHom (OrderHom.const _ 0)).op spanEdge₁ =
        (squareSpan : SSet.{max u v}).map (X := op ⦋1⦌) (Y := op ⦋0⦌)
          (SimplexCategory.mkHom (OrderHom.const _ 0)).op spanEdge₂ :=
    squareSpan_ext fun l => ⟨Eq.trans (b := 0) rfl rfl, Eq.trans (b := 0) rfl rfl⟩
  rw [e] at e₁
  exact e₁.unique e₂

end FurtherTheory.DerivedInfinityCategory
