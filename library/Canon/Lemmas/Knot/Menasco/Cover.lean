/-
Translations of the universal cover of a two-vertex square complex.
-/
import Canon.Lemmas.Knot.Menasco.SquareCover
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-!
# The universal cover of a two-vertex square complex and its translations

The vertices of the cover are the normal words (`Knot.Menasco.SquareData.Vertex`).  For every
vertex over the base vertex there is a translation that takes the base to it and commutes with
all edges, and the value of a word in a group in which the squares are relations is multiplied
accordingly.
-/

namespace Knot.Menasco.SquareData

variable {H V K : Type*} (S : SquareData H V K)

/-- The vertices of the universal cover. -/
def Vertex : Type _ := {w : List (H ⊕ V) // S.IsNormal w}

/-- The vertex at which the cover is based. -/
def base : S.Vertex := ⟨[], trivial⟩

/-- The vertex of the complex below a vertex of the cover. -/
def vside (w : S.Vertex) : Bool := wordSide w.1

/-- The action of a letter. -/
noncomputable def step : H ⊕ V → Equiv.Perm S.Vertex
  | .inl a =>
    { toFun := fun w => ⟨stepH a w.1, S.isNormal_stepH w.2⟩
      invFun := fun w => ⟨stepH a w.1, S.isNormal_stepH w.2⟩
      left_inv := fun w => Subtype.ext (S.stepH_stepH w.2)
      right_inv := fun w => Subtype.ext (S.stepH_stepH w.2) }
  | .inr b =>
    { toFun := fun w => ⟨S.stepV b w.1, S.isNormal_stepV w.2⟩
      invFun := fun w => ⟨S.stepV b w.1, S.isNormal_stepV w.2⟩
      left_inv := fun w => Subtype.ext (S.stepV_stepV w.2)
      right_inv := fun w => Subtype.ext (S.stepV_stepV w.2) }

/-- A letter acts by an involution. -/
theorem step_step (x : H ⊕ V) (w : S.Vertex) : S.step x (S.step x w) = w := by
  rcases x with a | b
  · exact Subtype.ext (S.stepH_stepH w.2)
  · exact Subtype.ext (S.stepV_stepV w.2)

/-- An edge leads to the other vertex of the complex. -/
theorem vside_step (x : H ⊕ V) (w : S.Vertex) : S.vside (S.step x w) = !S.vside w := by
  rcases x with a | b
  · exact wordSide_stepH a w.1
  · exact S.wordSide_stepV b w.1

/-- The edges round a square close up. -/
theorem step_square {k : K} {w : S.Vertex} (hs : S.side k = S.vside w) :
    S.step (.inr (S.bl (S.nw k))) (S.step (.inl (S.wh k)) w) =
      S.step (.inl (S.wh (S.nb k))) (S.step (.inr (S.bl k)) w) :=
  Subtype.ext (S.stepV_stepH_corner w.2 hs)

/-- The vertex to which a path of letters leads, the last letter of the list first. -/
noncomputable def walkTo (w : List (H ⊕ V)) (t : S.Vertex) : S.Vertex :=
  match w with
  | [] => t
  | x :: v => S.step x (walkTo v t)

/-- The vertex reached along a path from a vertex over the base lies over the end of the path. -/
theorem vside_walkTo (w : List (H ⊕ V)) {t : S.Vertex} (ht : S.vside t = false) :
    S.vside (S.walkTo w t) = wordSide w := by
  induction w with
  | nil => exact ht
  | cons x v ih => rw [walkTo, vside_step, ih]; rfl

/-- A normal word is reached along itself from the base. -/
theorem walkTo_base {w : List (H ⊕ V)} (hw : S.IsNormal w) : (S.walkTo w S.base).1 = w := by
  induction w with
  | nil => rfl
  | cons x v ih =>
    obtain ⟨hv, hx⟩ := hw
    rcases x with a | b
    · show stepH a (S.walkTo v S.base).1 = _
      rw [ih hv]
      rcases v with _ | ⟨a' | b', u⟩
      · rfl
      · simp only [CanFollow] at hx
        simp [stepH, Ne.symm hx]
      · rfl
    · show S.stepV b (S.walkTo v S.base).1 = _
      rw [ih hv]
      rcases v with _ | ⟨a' | b', u⟩
      · rfl
      · simp only [CanFollow] at hx
        simp [stepV, hx]
      · simp only [CanFollow] at hx
        simp [stepV, Ne.symm hx]

/-- A move of a word moves the vertex that it leads to, from a vertex over the base. -/
theorem walkTo_stepV (b : V) (w : List (H ⊕ V)) {t : S.Vertex} (ht : S.vside t = false) :
    S.walkTo (S.stepV b w) t = S.step (.inr b) (S.walkTo w t) := by
  induction w generalizing b with
  | nil => rfl
  | cons x v ih =>
    rcases x with a | b'
    · cases hc : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
      | none => simp only [stepV, hc, walkTo]
      | some k =>
        obtain ⟨hs, ha, hb⟩ := S.of_corner_eq_some hc
        rw [S.stepV_inl_of_corner hc, walkTo, ih]
        show _ = S.step (.inr b) (S.step (.inl a) (S.walkTo v t))
        have h := S.step_square (k := S.nw k) (w := S.walkTo v t)
          (by rw [S.side_nw, hs, S.vside_walkTo v ht]; simp [wordSide])
        rw [S.nw_nw, S.wh_nw, S.nb_nw, S.wh_nw, ha, hb] at h
        exact h.symm
    · by_cases h : b' = b
      · subst h
        simp only [stepV, if_true, walkTo, S.step_step]
      · simp only [stepV, if_neg h, walkTo]

/-- A move of a word moves the vertex that it leads to. -/
theorem walkTo_step (x : H ⊕ V) (w : S.Vertex) {t : S.Vertex} (ht : S.vside t = false) :
    S.walkTo (S.step x w).1 t = S.step x (S.walkTo w.1 t) := by
  obtain ⟨w, hw⟩ := w
  rcases x with a | b
  · show S.walkTo (stepH a w) t = _
    rcases w with _ | ⟨a' | b', v⟩
    · rfl
    · by_cases h : a' = a
      · subst h
        simp only [stepH, if_true, walkTo, S.step_step]
      · simp only [stepH, if_neg h, walkTo]
    · rfl
  · exact S.walkTo_stepV b w ht

/-- Maps of the cover that commute with the edges are determined by the image of the base. -/
theorem eq_walkTo_of_commute {f : S.Vertex → S.Vertex} (hf : ∀ x w, f (S.step x w) = S.step x (f w))
    (w : S.Vertex) : f w = S.walkTo w.1 (f S.base) := by
  have key : ∀ l, f (S.walkTo l S.base) = S.walkTo l (f S.base) := by
    intro l
    induction l with
    | nil => rfl
    | cons x v ih => rw [walkTo, hf, ih]; rfl
  have h := key w.1
  rwa [show S.walkTo w.1 S.base = w from Subtype.ext (S.walkTo_base w.2)] at h

/-- The value of a word in a group: a letter stands for its element on the way down from the base
vertex and for its inverse on the way back. -/
def value {G : Type*} [Group G] (q : H ⊕ V → G) : List (H ⊕ V) → G
  | [] => 1
  | x :: v => value q v * (if wordSide v then (q x)⁻¹ else q x)

/-- The squares are relations for the values `q`. -/
def IsSquareRelation {G : Type*} [Group G] (q : H ⊕ V → G) : Prop :=
  ∀ k, S.side k = false →
    q (.inl (S.wh k)) * (q (.inr (S.bl (S.nw k))))⁻¹ =
      q (.inr (S.bl k)) * (q (.inl (S.wh (S.nb k))))⁻¹

/-- The squares are relations at both vertices. -/
theorem IsSquareRelation.of_side {G : Type*} [Group G] {q : H ⊕ V → G}
    (hq : S.IsSquareRelation q) {k : K} (hk : S.side k = true) :
    (q (.inl (S.wh k)))⁻¹ * q (.inr (S.bl (S.nw k))) =
      (q (.inr (S.bl k)))⁻¹ * q (.inl (S.wh (S.nb k))) := by
  have h := hq (S.nw k) (by rw [S.side_nw, hk]; rfl)
  rw [S.nw_nw, S.wh_nw, S.nb_nw, S.wh_nw] at h
  have h2 : q (.inr (S.bl (S.nw k))) = q (.inl (S.wh k)) * (q (.inr (S.bl k)))⁻¹ *
      q (.inl (S.wh (S.nb k))) := by rw [h]; group
  rw [h2]
  group

/-- A black move multiplies the value by the letter. -/
theorem value_stepV {G : Type*} [Group G] {q : H ⊕ V → G} (hq : S.IsSquareRelation q) (b : V)
    (w : List (H ⊕ V)) :
    value q (S.stepV b w) = value q w * (if wordSide w then (q (.inr b))⁻¹ else q (.inr b)) := by
  induction w generalizing b with
  | nil => rfl
  | cons x v ih =>
    rcases x with a | b'
    · cases hc : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
      | none => simp only [stepV, hc]; rfl
      | some k =>
        obtain ⟨hs, ha, hb⟩ := S.of_corner_eq_some hc
        rw [S.stepV_inl_of_corner hc]
        simp only [value, wordSide_stepV, ih, mul_assoc]
        congr 1
        cases hv : wordSide v with
        | false =>
          have h := hq (S.nw k) (by rw [S.side_nw, hs]; simp [wordSide, hv])
          rw [S.nw_nw, S.wh_nw, S.nb_nw, S.wh_nw, ha, hb] at h
          simpa [wordSide, hv] using h.symm
        | true =>
          have h := IsSquareRelation.of_side S hq (k := S.nw k) (by rw [S.side_nw, hs]; simp [wordSide, hv])
          rw [S.nw_nw, S.wh_nw, S.nb_nw, S.wh_nw, ha, hb] at h
          simpa [wordSide, hv] using h.symm
    · by_cases h : b' = b
      · subst h
        simp only [stepV, if_true, value, wordSide]
        rcases Bool.eq_false_or_eq_true (wordSide v) with h' | h' <;> simp [h']
      · simp only [stepV, if_neg h]
        rfl

/-- A move multiplies the value by the letter. -/
theorem value_step {G : Type*} [Group G] {q : H ⊕ V → G} (hq : S.IsSquareRelation q)
    (x : H ⊕ V) (w : S.Vertex) :
    value q (S.step x w).1 = value q w.1 * (if S.vside w then (q x)⁻¹ else q x) := by
  rcases x with a | b
  · show value q (stepH a w.1) = _
    obtain ⟨w, -⟩ := w
    rcases w with _ | ⟨a' | b', v⟩
    · rfl
    · by_cases h : a' = a
      · subst h
        simp only [stepH, if_true, value, vside, wordSide]
        rcases Bool.eq_false_or_eq_true (wordSide v) with h' | h' <;> simp [h']
      · simp only [stepH, if_neg h]
        rfl
    · rfl
  · exact S.value_stepV hq b w.1

/-- Following a path from a vertex over the base multiplies its value on the right. -/
theorem value_walkTo {G : Type*} [Group G] {q : H ⊕ V → G} (hq : S.IsSquareRelation q)
    (w : List (H ⊕ V)) {t : S.Vertex} (ht : S.vside t = false) :
    value q (S.walkTo w t).1 = value q t.1 * value q w := by
  induction w with
  | nil => simp [walkTo, value]
  | cons x v ih =>
    rw [walkTo, S.value_step hq, ih, S.vside_walkTo v ht]
    simp [value, mul_assoc]

/-- The translation that takes the base to a vertex over the base. -/
noncomputable def translate (t : S.Vertex) (w : S.Vertex) : S.Vertex := S.walkTo w.1 t

/-- A translation commutes with the edges. -/
theorem translate_step {t : S.Vertex} (ht : S.vside t = false) (x : H ⊕ V) (w : S.Vertex) :
    S.translate t (S.step x w) = S.step x (S.translate t w) :=
  S.walkTo_step x w ht

end Knot.Menasco.SquareData
