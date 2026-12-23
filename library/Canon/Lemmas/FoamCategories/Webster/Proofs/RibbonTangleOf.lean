import Canon.FoamCategories.Webster.Diagram
import Canon.Lemmas.RibbonTangleFunctor.ElementaryTangles
import Canon.Models.TangleStacking.JuxtapositionExists
import Canon.Models.TangleStacking.StackingExists
import Canon.Models.TangleStacking.VerticalTangle

/-!
# The ribbon tangle of a diagram

A diagram of coloured framed tangles in slices draws a ribbon tangle in space: from the bottom, the
crossings, cups and caps of its slices are stacked on each other, each of them between vertical
ribbons. A viewer who sees the preferred side of the ribbons sees `x` grow to the left. So the ends
of a row, read from left to right, are the letters of a word from its end.

## Main definitions

* `FoamCat.Webster.Diagram.DrawsRibbon`: the diagram draws the ribbon tangle.

## Main results

* `FoamCat.Webster.Diagram.exists_drawsRibbon`: every diagram draws a ribbon tangle.
-/

universe w

open ComparisonTheorems.RibbonTangleFunctor TangleStacking

namespace FoamCat.Webster

variable {P : Type w}

/-- The ribbon tangle `K` begins at the bottom with the ribbon tangle `E` between parallel vertical
ribbons, those with the letters `L` at smaller `x` and those with the letters `R` at larger `x`, and
goes on as the ribbon tangle `B`. -/
def BeginsWith (L R : List (P × Bool)) (E B K : RibbonTangle P) : Prop :=
  ∃ A₁ A₂ : RibbonTangle P,
    (A₁.source = L ++ E.source ∧ A₁.target = L ++ E.target ∧
      (verticalOn L).IsJuxtaposition E A₁) ∧
    (A₂.source = A₁.source ++ R ∧ A₂.target = A₁.target ++ R ∧
      A₁.IsJuxtaposition (verticalOn R) A₂) ∧
    K.source = A₂.source ∧ K.target = B.target ∧ A₂.IsStacking B K

/-- A ribbon tangle between vertical ribbons can be continued by any ribbon tangle that begins with
the letters at its top. -/
theorem exists_beginsWith {L R : List (P × Bool)} {E B : RibbonTangle P}
    (h : L ++ (E.target ++ R) = B.source) : ∃ K, BeginsWith L R E B K := by
  obtain ⟨A₁, hs₁, ht₁, h₁⟩ := exists_isJuxtaposition (verticalOn L) E
  obtain ⟨A₂, hs₂, ht₂, h₂⟩ := exists_isJuxtaposition A₁ (verticalOn R)
  obtain ⟨K, hs, ht, hK⟩ := exists_isStacking A₂ B (by rw [ht₂, ht₁, ← h, List.append_assoc]; rfl)
  exact ⟨K, A₁, A₂, ⟨hs₁, ht₁, h₁⟩, ⟨hs₂, ht₂, h₂⟩, hs, ht, hK⟩

/-- The word at the bottom of a tangle that begins with a tangle between vertical ribbons. -/
theorem BeginsWith.source_eq {L R : List (P × Bool)} {E B K : RibbonTangle P}
    (h : BeginsWith L R E B K) : K.source = L ++ (E.source ++ R) := by
  obtain ⟨A₁, A₂, ⟨hs₁, -, -⟩, ⟨hs₂, -, -⟩, hs, -, -⟩ := h
  rw [hs, hs₂, hs₁, List.append_assoc]

/-- The word at the top of a tangle that begins with a tangle between vertical ribbons. -/
theorem BeginsWith.target_eq {L R : List (P × Bool)} {E B K : RibbonTangle P}
    (h : BeginsWith L R E B K) : K.target = B.target := by
  obtain ⟨_, _, _, _, _, ht, -⟩ := h
  exact ht

namespace Diagram

/-- The diagram draws the ribbon tangle `K`, as in webster-knot-invariants-higher-rep p.83. A diagram
without slices draws the vertical ribbons over its row. Any other diagram draws a tangle which begins
with the crossing, the cup or the cap of its first slice, between vertical ribbons over the other
ends, and goes on as a tangle that is drawn by the rest. The ends of a row are the letters of a word
from right to left, and a letter is `true` where its ribbon runs upward. -/
def DrawsRibbon : {n m : ℕ} → {r : Fin n → P × Bool} → {s : Fin m → P × Bool} →
    Diagram r s → RibbonTangle P → Prop
  | _, _, _, _, nil r, K => K = verticalOn (rowList id r)
  | n, _, _, _, positive r i T, K => ∃ E B, T.DrawsRibbon B ∧
      IsCrossing E true (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i)) ∧
      BeginsWith ((rowList id r).take (n - 2 - i)) ((rowList id r).drop (n - 2 - i + 2)) E B K
  | n, _, _, _, negative r i T, K => ∃ E B, T.DrawsRibbon B ∧
      IsCrossing E false (r (KLRAlgebra.lo i)) (r (KLRAlgebra.hi i)) ∧
      BeginsWith ((rowList id r).take (n - 2 - i)) ((rowList id r).drop (n - 2 - i + 2)) E B K
  | _, _, _, _, cup (n := n) r j _ T, K => ∃ E B, T.DrawsRibbon B ∧ IsCup E (r j.succ) ∧
      BeginsWith ((rowList id r).take (n - j)) ((rowList id r).drop (n - j + 2)) E B K
  | _, _, _, _, cap (n := n) r j _ T, K => ∃ E B, T.DrawsRibbon B ∧ IsCap E (r j.castSucc) ∧
      BeginsWith ((rowList id r).take (n - j)) ((rowList id r).drop (n - j + 2)) E B K

variable {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}

/-- The letters of a row around two neighbours that cross. -/
theorem rowList_eq_append_crossing (r : Fin n → P × Bool) (i : Fin (n - 1)) :
    rowList id r = (rowList id r).take (n - 2 - i) ++
      ([r (KLRAlgebra.hi i), r (KLRAlgebra.lo i)] ++ (rowList id r).drop (n - 2 - i + 2)) := by
  have := i.isLt
  exact rowList_eq_append id r (n - 2 - i) (KLRAlgebra.hi i) (KLRAlgebra.lo i)
    (by show (i : ℕ) + 1 + (n - 2 - i) + 1 = n; omega)
    (by show (i : ℕ) + (n - 2 - i) + 2 = n; omega)

/-- The letters of a row around the two ends of a cup or a cap. -/
theorem rowList_eq_append_arc (r : Fin (n + 2) → P × Bool) (j : Fin (n + 1)) :
    rowList id r = (rowList id r).take (n - j) ++
      ([r j.succ, r j.castSucc] ++ (rowList id r).drop (n - j + 2)) := by
  have := j.isLt
  exact rowList_eq_append id r (n - j) j.succ j.castSucc (by simp; omega) (by simp; omega)

/-- The letters at the bottom of a ribbon tangle that is drawn by a diagram. -/
theorem DrawsRibbon.source_eq {T : Diagram r s} {K : RibbonTangle P} (h : T.DrawsRibbon K) :
    K.source = rowList id r := by
  cases T with
  | nil => exact congrArg RibbonTangle.source h
  | positive r i T =>
    obtain ⟨E, B, -, hE, hK⟩ := h
    rw [hK.source_eq, hE.1]
    exact (rowList_eq_append_crossing r i).symm
  | negative r i T =>
    obtain ⟨E, B, -, hE, hK⟩ := h
    rw [hK.source_eq, hE.1]
    exact (rowList_crossingPerm id r i).symm
  | cup r j h' T =>
    obtain ⟨E, B, -, hE, hK⟩ := h
    rw [hK.source_eq, hE.1]
    exact (rowList_gapSkip id r j).symm
  | cap r j h' T =>
    obtain ⟨E, B, -, hE, hK⟩ := h
    rw [hK.source_eq, hE.1, ← h']
    exact (rowList_eq_append_arc r j).symm

/-- The letters at the top of a ribbon tangle that is drawn by a diagram. -/
theorem DrawsRibbon.target_eq {T : Diagram r s} {K : RibbonTangle P} (h : T.DrawsRibbon K) :
    K.target = rowList id s := by
  induction T generalizing K with
  | nil => exact congrArg RibbonTangle.target h
  | positive _ _ _ ih | negative _ _ _ ih | cup _ _ _ _ ih | cap _ _ _ _ ih =>
    obtain ⟨E, B, hB, -, hK⟩ := h
    exact hK.target_eq.trans (ih hB)

/-- Every ribbon tangle above a positive crossing is continued by it to the bottom. -/
theorem exists_beginsWith_positive {r : Fin n → P × Bool} {i : Fin (n - 1)}
    {T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s} {B : RibbonTangle P} (h : T.DrawsRibbon B) :
    ∃ K E, IsCrossing E true (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i)) ∧
      BeginsWith ((rowList id r).take (n - 2 - i)) ((rowList id r).drop (n - 2 - i + 2)) E B K := by
  obtain ⟨E, hE⟩ := exists_isCrossing true (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i))
  obtain ⟨K, hK⟩ := exists_beginsWith (E := E) (B := B)
    (by rw [h.source_eq, hE.2.1]; exact (rowList_crossingPerm id r i).symm)
  exact ⟨K, E, hE, hK⟩

/-- Every ribbon tangle above a negative crossing is continued by it to the bottom. -/
theorem exists_beginsWith_negative {r : Fin n → P × Bool} {i : Fin (n - 1)} {T : Diagram r s}
    {B : RibbonTangle P} (h : T.DrawsRibbon B) :
    ∃ K E, IsCrossing E false (r (KLRAlgebra.lo i)) (r (KLRAlgebra.hi i)) ∧
      BeginsWith ((rowList id r).take (n - 2 - i)) ((rowList id r).drop (n - 2 - i + 2)) E B K := by
  obtain ⟨E, hE⟩ := exists_isCrossing false (r (KLRAlgebra.lo i)) (r (KLRAlgebra.hi i))
  obtain ⟨K, hK⟩ := exists_beginsWith (E := E) (B := B)
    (by rw [h.source_eq, hE.2.1]; exact (rowList_eq_append_crossing r i).symm)
  exact ⟨K, E, hE, hK⟩

/-- Every ribbon tangle above a cup is continued by it to the bottom. -/
theorem exists_beginsWith_cup {r : Fin (n + 2) → P × Bool} {j : Fin (n + 1)}
    (h' : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) {T : Diagram r s}
    {B : RibbonTangle P} (h : T.DrawsRibbon B) :
    ∃ K E, IsCup E (r j.succ) ∧
      BeginsWith ((rowList id r).take (n - j)) ((rowList id r).drop (n - j + 2)) E B K := by
  obtain ⟨E, hE⟩ := exists_isCup (r j.succ)
  obtain ⟨K, hK⟩ := exists_beginsWith (E := E) (B := B) (by
    rw [h.source_eq, hE.2.1, show ((r j.succ).1, !(r j.succ).2) = r j.castSucc by simp [h']]
    exact (rowList_eq_append_arc r j).symm)
  exact ⟨K, E, hE, hK⟩

/-- Every ribbon tangle above a cap is continued by it to the bottom. -/
theorem exists_beginsWith_cap {r : Fin (n + 2) → P × Bool} {j : Fin (n + 1)}
    {T : Diagram (r ∘ gapSkip j) s} {B : RibbonTangle P} (h : T.DrawsRibbon B) :
    ∃ K E, IsCap E (r j.castSucc) ∧
      BeginsWith ((rowList id r).take (n - j)) ((rowList id r).drop (n - j + 2)) E B K := by
  obtain ⟨E, hE⟩ := exists_isCap (r j.castSucc)
  obtain ⟨K, hK⟩ := exists_beginsWith (E := E) (B := B)
    (by rw [h.source_eq, hE.2.1]; exact (rowList_gapSkip id r j).symm)
  exact ⟨K, E, hE, hK⟩

/-- A ribbon tangle that the diagram draws. That of a diagram with a first slice is a continuation
of that of the rest. -/
noncomputable def ribbonTangle : {n m : ℕ} → {r : Fin n → P × Bool} → {s : Fin m → P × Bool} →
    (T : Diagram r s) → {K : RibbonTangle P // T.DrawsRibbon K}
  | _, _, _, _, nil r => ⟨verticalOn (rowList id r), rfl⟩
  | _, _, _, _, positive _ _ T =>
    have h := exists_beginsWith_positive T.ribbonTangle.2
    ⟨h.choose, h.choose_spec.choose, T.ribbonTangle.1, T.ribbonTangle.2, h.choose_spec.choose_spec⟩
  | _, _, _, _, negative _ _ T =>
    have h := exists_beginsWith_negative T.ribbonTangle.2
    ⟨h.choose, h.choose_spec.choose, T.ribbonTangle.1, T.ribbonTangle.2, h.choose_spec.choose_spec⟩
  | _, _, _, _, cup _ _ h' T =>
    have h := exists_beginsWith_cup h' T.ribbonTangle.2
    ⟨h.choose, h.choose_spec.choose, T.ribbonTangle.1, T.ribbonTangle.2, h.choose_spec.choose_spec⟩
  | _, _, _, _, cap _ _ _ T =>
    have h := exists_beginsWith_cap T.ribbonTangle.2
    ⟨h.choose, h.choose_spec.choose, T.ribbonTangle.1, T.ribbonTangle.2, h.choose_spec.choose_spec⟩

/-- **Every diagram of coloured framed tangles draws a ribbon tangle.** -/
theorem exists_drawsRibbon (T : Diagram r s) : ∃ K, T.DrawsRibbon K :=
  ⟨_, T.ribbonTangle.2⟩

end Diagram

end FoamCat.Webster
