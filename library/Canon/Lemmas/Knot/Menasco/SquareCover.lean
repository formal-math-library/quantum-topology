/-
Normal forms in the universal cover of a two-vertex square complex.
-/
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic

/-!
# Normal forms in two-vertex square complexes

A square complex with two vertices in which every edge goes from one vertex to the other, with
edges of two colours that alternate round each square, is given by the corners of its squares:
each corner lies at one of the vertices between a white and a black edge, and the two involutions
`nb`, `nw` take a corner to the corner at the other end of its black, respectively white, edge in
the same square.  When a corner is determined by its vertex and its two edges, the vertices of
the universal cover are the words in the edges without backtracking in which no black letter
stands after a white one with which it spans a square, counting from the base; a letter acts on
these words by an involution, and the squares close up.
-/

namespace Knot.Menasco

/-- The corners of a two-vertex square complex with white edges `H` and black edges `V`. -/
structure SquareData (H V K : Type*) where
  /-- The vertex of a corner. -/
  side : K → Bool
  /-- The white edge at a corner. -/
  wh : K → H
  /-- The black edge at a corner. -/
  bl : K → V
  /-- The next corner of the square along the black edge. -/
  nb : K → K
  /-- The next corner of the square along the white edge. -/
  nw : K → K
  nb_nb : ∀ k, nb (nb k) = k
  nw_nw : ∀ k, nw (nw k) = k
  nb_nw : ∀ k, nb (nw k) = nw (nb k)
  bl_nb : ∀ k, bl (nb k) = bl k
  wh_nw : ∀ k, wh (nw k) = wh k
  side_nb : ∀ k, side (nb k) = !side k
  side_nw : ∀ k, side (nw k) = !side k
  /-- A corner is determined by its vertex and its two edges. -/
  ext : ∀ k k', side k = side k' → wh k = wh k' → bl k = bl k' → k = k'

/-- The vertex at which a word of edges from the base vertex ends. -/
def wordSide {α : Type*} : List α → Bool
  | [] => false
  | _ :: w => !wordSide w

namespace SquareData

variable {H V K : Type*} (S : SquareData H V K)

open scoped Classical in
/-- The corner at a vertex between two edges, if there is one. -/
noncomputable def corner (s : Bool) (a : H) (b : V) : Option K :=
  if h : ∃ k, S.side k = s ∧ S.wh k = a ∧ S.bl k = b then some h.choose else none

/-- The corner of a vertex and two edges, found from one of its kind. -/
theorem corner_eq {s : Bool} {a : H} {b : V} {k : K} (hs : S.side k = s) (ha : S.wh k = a)
    (hb : S.bl k = b) : S.corner s a b = some k := by
  have h : ∃ k, S.side k = s ∧ S.wh k = a ∧ S.bl k = b := ⟨k, hs, ha, hb⟩
  obtain ⟨e1, e2, e3⟩ := h.choose_spec
  rw [corner, dif_pos h, S.ext _ k (e1.trans hs.symm) (e2.trans ha.symm) (e3.trans hb.symm)]

/-- The vertex and the edges of the corner that is found. -/
theorem of_corner_eq_some {s : Bool} {a : H} {b : V} {k : K} (h : S.corner s a b = some k) :
    S.side k = s ∧ S.wh k = a ∧ S.bl k = b := by
  unfold corner at h
  split at h
  · next hk => exact Option.some.inj h ▸ hk.choose_spec
  · cases h

open scoped Classical in
/-- A white edge acting on the words of the cover. -/
noncomputable def stepH (a : H) : List (H ⊕ V) → List (H ⊕ V)
  | .inl a' :: v => if a' = a then v else .inl a :: .inl a' :: v
  | w => .inl a :: w

open scoped Classical in
/-- A black edge acting on the words of the cover. -/
noncomputable def stepV : V → List (H ⊕ V) → List (H ⊕ V)
  | b, [] => [.inr b]
  | b, .inr b' :: v => if b' = b then v else .inr b :: .inr b' :: v
  | b, .inl a :: v =>
    match S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
    | some k => .inl (S.wh (S.nb k)) :: stepV (S.bl (S.nw k)) v
    | none => .inr b :: .inl a :: v

/-- A letter may follow a word of the normal form. -/
def CanFollow : H ⊕ V → List (H ⊕ V) → Prop
  | .inl a, .inl a' :: _ => a ≠ a'
  | .inr b, .inr b' :: _ => b ≠ b'
  | .inr b, .inl a :: v => S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b = none
  | _, _ => True

/-- Words without backtracking, in which no black letter follows a white one in one square. -/
def IsNormal : List (H ⊕ V) → Prop
  | [] => True
  | x :: w => IsNormal w ∧ S.CanFollow x w

/-- A white edge changes the vertex. -/
theorem wordSide_stepH (a : H) (w : List (H ⊕ V)) : wordSide (stepH a w) = !wordSide w := by
  rcases w with _ | ⟨a' | b', v⟩ <;> simp only [stepH] <;> try rfl
  split <;> simp [wordSide]

/-- A black edge changes the vertex. -/
theorem wordSide_stepV (b : V) (w : List (H ⊕ V)) : wordSide (S.stepV b w) = !wordSide w := by
  induction w generalizing b with
  | nil => rfl
  | cons x v ih =>
    rcases x with a | b'
    · simp only [stepV]
      split
      · simp [wordSide, ih]
      · simp [wordSide]
    · simp only [stepV]
      split <;> simp [wordSide]

/-- The corner used by a black edge, seen from the new word. -/
theorem corner_nb_of_corner {a : H} {b : V} {v : List (H ⊕ V)} {k : K}
    (h : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b = some k) :
    S.corner (wordSide (Sum.inl (S.wh (S.nb k)) :: S.stepV (S.bl (S.nw k)) v : List (H ⊕ V)))
      (S.wh (S.nb k)) b = some (S.nb k) := by
  obtain ⟨hs, -, hb⟩ := S.of_corner_eq_some h
  exact S.corner_eq (by rw [S.side_nb, hs]; simp [wordSide, wordSide_stepV]) rfl
    (by rw [S.bl_nb, hb])

/-- The white letter under a black move is recovered from the moved word. -/
theorem stepV_inl_of_corner {a : H} {b : V} {v : List (H ⊕ V)} {k : K}
    (h : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b = some k) :
    S.stepV b (.inl a :: v) = .inl (S.wh (S.nb k)) :: S.stepV (S.bl (S.nw k)) v := by
  simp only [stepV, h]

/-- A black edge acts on normal words by an involution. -/
theorem stepV_stepV {b : V} {w : List (H ⊕ V)} (hw : S.IsNormal w) :
    S.stepV b (S.stepV b w) = w := by
  induction w generalizing b with
  | nil => simp [stepV]
  | cons x v ih =>
    obtain ⟨hv, hx⟩ := hw
    rcases x with a | b'
    · cases hc : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
      | some k =>
        obtain ⟨-, ha, -⟩ := S.of_corner_eq_some hc
        rw [S.stepV_inl_of_corner hc, S.stepV_inl_of_corner (S.corner_nb_of_corner hc), S.nb_nb,
          ha, ← S.nb_nw, S.bl_nb, ih hv]
      | none => simp [stepV, hc]
    · by_cases h : b' = b
      · subst h
        rcases v with _ | ⟨a'' | b'', u⟩
        · simp [stepV]
        · simp only [CanFollow] at hx
          simp [stepV, hx]
        · simp only [CanFollow] at hx
          simp [stepV, Ne.symm hx]
      · simp [stepV, h]

/-- A white edge acts on normal words by an involution. -/
theorem stepH_stepH {a : H} {w : List (H ⊕ V)} (hw : S.IsNormal w) :
    stepH a (stepH a w) = w := by
  rcases w with _ | ⟨a' | b', v⟩
  · simp [stepH]
  · by_cases h : a' = a
    · subst h
      obtain ⟨-, hx⟩ := hw
      rcases v with _ | ⟨a'' | b'', u⟩
      · simp [stepH]
      · simp only [CanFollow] at hx
        simp [stepH, Ne.symm hx]
      · simp [stepH]
    · simp [stepH, h]
  · simp [stepH]

/-- A white edge keeps the normal form. -/
theorem isNormal_stepH {a : H} {w : List (H ⊕ V)} (hw : S.IsNormal w) :
    S.IsNormal (stepH a w) := by
  rcases w with _ | ⟨a' | b', v⟩
  · exact ⟨trivial, trivial⟩
  · by_cases h : a' = a
    · simp only [stepH, if_pos h]
      exact hw.1
    · simp only [stepH, if_neg h]
      exact ⟨hw, Ne.symm h⟩
  · exact ⟨hw, trivial⟩

/-- A black edge keeps the normal form. -/
theorem isNormal_stepV {b : V} {w : List (H ⊕ V)} (hw : S.IsNormal w) :
    S.IsNormal (S.stepV b w) := by
  induction w generalizing b with
  | nil => exact ⟨trivial, trivial⟩
  | cons x v ih =>
    obtain ⟨hv, hx⟩ := id hw
    rcases x with a | b'
    · cases hc : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
      | some k =>
        rw [S.stepV_inl_of_corner hc]
        refine ⟨ih hv, ?_⟩
        generalize hy : S.stepV (S.bl (S.nw k)) v = y
        rcases y with _ | ⟨a₂ | b₂, u⟩
        · trivial
        · intro he
          -- the same move brings `a₂ :: u` back to `v`, whose top is then `a`
          obtain ⟨hs, ha, -⟩ := S.of_corner_eq_some hc
          have hvy : wordSide (Sum.inl a₂ :: u : List (H ⊕ V)) = !wordSide v := by
            rw [← hy, wordSide_stepV]
          have hc2 : S.corner (wordSide (Sum.inl a₂ :: u : List (H ⊕ V))) a₂ (S.bl (S.nw k)) =
              some (S.nw (S.nw (S.nb (S.nw k)))) := by
            rw [S.nw_nw]
            refine S.corner_eq ?_ ?_ ?_
            · rw [S.side_nb, S.side_nw, hs, hvy]
              simp [wordSide]
            · rw [S.nb_nw, S.wh_nw, he]
            · rw [S.bl_nb]
          have hv2 : v = S.stepV (S.bl (S.nw k)) (.inl a₂ :: u) := by rw [← hy, S.stepV_stepV hv]
          rw [S.nw_nw] at hc2
          rw [hv2, S.stepV_inl_of_corner hc2, S.nb_nb, S.wh_nw, ha] at hx
          exact hx rfl
        · trivial
      | none =>
        simp only [stepV, hc]
        exact ⟨hw, hc⟩
    · by_cases h : b' = b
      · simp only [stepV, if_pos h]
        exact hv
      · simp only [stepV, if_neg h]
        exact ⟨hw, Ne.symm h⟩

/-- The two ways round a square agree. -/
theorem stepV_stepH_corner {k : K} {w : List (H ⊕ V)} (hw : S.IsNormal w)
    (hs : S.side k = wordSide w) :
    S.stepV (S.bl (S.nw k)) (stepH (S.wh k) w) =
      stepH (S.wh (S.nb k)) (S.stepV (S.bl k) w) := by
  by_cases htop : ∃ v, w = .inl (S.wh k) :: v
  · obtain ⟨v, rfl⟩ := htop
    rw [S.stepV_inl_of_corner (S.corner_eq hs rfl rfl)]
    simp [stepH]
  · have h1 : stepH (S.wh k) w = .inl (S.wh k) :: w := by
      rcases w with _ | ⟨a' | b', v⟩
      · rfl
      · have : a' ≠ S.wh k := fun h => htop ⟨v, h ▸ rfl⟩
        simp [stepH, this]
      · rfl
    have hc : S.corner (wordSide (Sum.inl (S.wh k) :: w : List (H ⊕ V))) (S.wh k)
        (S.bl (S.nw k)) = some (S.nw k) :=
      S.corner_eq (by simp [S.side_nw, hs, wordSide]) (S.wh_nw k) rfl
    rw [h1, S.stepV_inl_of_corner hc, S.nw_nw, S.nb_nw, S.wh_nw]
    generalize hy : S.stepV (S.bl k) w = y
    rcases y with _ | ⟨a₂ | b₂, u⟩
    · rfl
    · have hne : a₂ ≠ S.wh (S.nb k) := by
        intro he
        refine htop ⟨S.stepV (S.bl (S.nw (S.nb k))) u, ?_⟩
        have hc2 : S.corner (wordSide (Sum.inl a₂ :: u : List (H ⊕ V))) a₂ (S.bl k) =
            some (S.nb k) :=
          S.corner_eq (by rw [S.side_nb, hs, ← hy, wordSide_stepV]) he.symm (S.bl_nb k)
        rw [← S.stepV_stepV (b := S.bl k) hw, hy, S.stepV_inl_of_corner hc2, S.nb_nb]
      simp [stepH, hne]
    · rfl

end SquareData

end Knot.Menasco
