/-
Directions of the strands taken through isotopies of tangle diagrams without directions.
-/
import Canon.Bridge.Proofs.Montesinos.WordLinks

/-!
# Directions taken through isotopies

The proofs call two diagrams without directions isotopic when for all directions of the strands of
one there are directions of the other that give isotopic diagrams
(`Canon.UnorientedWord.Isotopic`).  Here this is shown for the two sides of each of the moves that
generate isotopy, and for diagrams that differ by such a change in one place.

## Main definition

* `LiftsFrom`: the directions of one diagram are carried to another one.

## Main results

* `LiftsFrom.context`: a change in one place.
* `liftsFrom_exchange`, `liftsFrom_curl`, `liftsFrom_second`, `liftsFrom_third`,
  `liftsFrom_zigzagLeft`, `liftsFrom_zigzagRight`, `liftsFrom_turn`: the moves.
-/

namespace Published2.Links.UnorientedLifts

open Canon (TangleEnd UnorientedSlice UnorientedGenerator)
open Canon.SlicedTangle (Generator Slice NoCoupon IsPath PlainIsotopic isPath_append_iff)
open Canon.UnorientedWord

variable {A B C pre post : List UnorientedSlice} {l r m n k : ℕ}

/-- For all directions of the strands of the word `A` with `m` ends below, there are directions of
`B` with the same ends, such that both diagrams are isotopic. -/
def LiftsFrom (m : ℕ) (A B : List UnorientedSlice) : Prop :=
  ∀ (s t : List (TangleEnd Unit)) (v : Oriented), s.length = m → IsPath s v t → forget v = A →
    ∃ v', forget v' = B ∧ PlainIsotopic s t v v'

theorem LiftsFrom.refl (m : ℕ) (A : List UnorientedSlice) : LiftsFrom m A A :=
  fun _ _ v _ hv hA => ⟨v, hA, .refl hv⟩

theorem LiftsFrom.trans (h : LiftsFrom m A B) (h' : LiftsFrom m B C) : LiftsFrom m A C := by
  intro s t v hs hv hA
  obtain ⟨v', hB, e⟩ := h s t v hs hv hA
  obtain ⟨v'', hC, e'⟩ := h' s t v' hs e.2.1 hB
  exact ⟨v'', hC, e.trans e'⟩

theorem lifts_iff : Lifts A B ↔ LiftsFrom 0 A B :=
  ⟨fun h s t v hs hv hA => by
    obtain rfl := List.length_eq_zero_iff.1 hs
    exact h v t hv hA, fun h v t hv hA => h [] t v rfl hv hA⟩

/-- A list of ends cut into three pieces. -/
theorem exists_cut {α : Type*} {s : List α} (hs : s.length = l + (m + r)) :
    ∃ P M Q, s = P ++ (M ++ Q) ∧ P.length = l ∧ M.length = m ∧ Q.length = r :=
  ⟨s.take l, (s.drop l).take m, (s.drop l).drop m, by rw [List.take_append_drop,
    List.take_append_drop], by simp; omega, by simp; omega, by simp; omega⟩

/-- An isotopy may be made inside a word, between vertical strands. -/
theorem LiftsFrom.context (h : LiftsFrom m A B) (hA : Canon.UnorientedSlicedTangle.IsPath m A n)
    (hp : Canon.UnorientedSlicedTangle.IsPath k pre (l + (m + r))) :
    LiftsFrom k (pre ++ (A.map (·.whisker l r) ++ post))
      (pre ++ (B.map (·.whisker l r) ++ post)) := by
  intro s t v hs hv hf
  obtain ⟨v₀, v₁₂, rfl, h₀, h₁₂⟩ := List.map_eq_append_iff.1 hf
  obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 h₁₂
  obtain ⟨u, p₀, hv⟩ := isPath_append_iff.1 hv
  obtain ⟨w, p₁, p₂⟩ := isPath_append_iff.1 hv
  have hu : u.length = l + (m + r) := by
    have := isPath_forget p₀
    rw [show forget v₀ = pre from h₀, hs] at this
    exact Lifts.context.isPath_unique this hp
  obtain ⟨P, M, Q, rfl, rfl, rfl, rfl⟩ := exists_cut hu
  obtain ⟨v', t', rfl, hv', rfl, hp'⟩ := exists_unwhisker hA p₁ h₁
  obtain ⟨v'', hv'', e⟩ := h M t' v' rfl hp' hv'
  refine ⟨v₀ ++ (v''.map (Slice.whisker · P Q) ++ v₂), ?_,
    (PlainIsotopic.refl p₀).append ((e.whisker P Q).append (PlainIsotopic.refl p₂))⟩
  simp only [forget, List.map_append, List.map_map] at *
  rw [h₀, h₂, ← hv'', List.map_map]
  refine congrArg (fun W => pre ++ (W ++ post)) (List.map_congr_left fun x _ => ?_)
  simp [Slice.forgetDirections, Slice.whisker, UnorientedSlice.whisker, Nat.add_comm]

/-- A word on the left and one on the right may be met in either order. -/
theorem liftsFrom_exchange {a a' b b' : ℕ} (hA : Canon.UnorientedSlicedTangle.IsPath a A a')
    (hB : Canon.UnorientedSlicedTangle.IsPath b B b') :
    LiftsFrom (a + b) (A.map (·.whisker 0 b) ++ B.map (·.whisker a' 0))
        (B.map (·.whisker a 0) ++ A.map (·.whisker 0 b')) ∧
      LiftsFrom (a + b) (B.map (·.whisker a 0) ++ A.map (·.whisker 0 b'))
        (A.map (·.whisker 0 b) ++ B.map (·.whisker a' 0)) := by
  have hw : ∀ (v : Oriented) (P Q : List (TangleEnd Unit)),
      forget (v.map (Slice.whisker · P Q)) = (forget v).map (·.whisker P.length Q.length) :=
    fun v P Q => by
      simp [forget, Slice.forgetDirections, Slice.whisker, UnorientedSlice.whisker, Nat.add_comm]
  constructor
  · intro s t v hs hv hf
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hf
    obtain ⟨u, p₁, p₂⟩ := isPath_append_iff.1 hv
    obtain ⟨P, M, Q, rfl, hP, rfl, rfl⟩ := exists_cut (l := 0) (by simpa using hs)
    obtain rfl := List.length_eq_zero_iff.1 hP
    obtain ⟨v₁, t₁, rfl, rfl, rfl, q₁⟩ := exists_unwhisker (P := []) hA p₁ h₁
    have ht₁ := Lifts.context.isPath_unique (isPath_forget q₁) hA
    obtain ⟨v₂, t₂, rfl, rfl, rfl, q₂⟩ :=
      exists_unwhisker (P := t₁) (Q := []) hB (by simpa using p₂) (by simpa [ht₁] using h₂)
    have ht₂ := Lifts.context.isPath_unique (isPath_forget q₂) hB
    refine ⟨v₂.map (Slice.whisker · M []) ++ v₁.map (Slice.whisker · [] t₂), ?_, ?_⟩
    · rw [forget, List.map_append]
      exact congrArg₂ _ (hw v₂ M []) ((hw v₁ [] t₂).trans (by rw [ht₂]; rfl))
    · simpa using (Canon.SlicedTangle.wordIsotopic_comm q₁ q₂ []).plain
  · intro s t v hs hv hf
    obtain ⟨v₂, v₁, rfl, h₂, h₁⟩ := List.map_eq_append_iff.1 hf
    obtain ⟨u, p₂, p₁⟩ := isPath_append_iff.1 hv
    obtain ⟨P, M, Q, rfl, rfl, rfl, hQ⟩ := exists_cut (r := 0) (by simpa using hs)
    obtain rfl := List.length_eq_zero_iff.1 hQ
    obtain ⟨v₂, t₂, rfl, rfl, rfl, q₂⟩ := exists_unwhisker (Q := []) hB p₂ h₂
    have ht₂ := Lifts.context.isPath_unique (isPath_forget q₂) hB
    obtain ⟨v₁, t₁, rfl, rfl, rfl, q₁⟩ :=
      exists_unwhisker (P := []) (Q := t₂) hA (by simpa using p₁) (by simpa [ht₂] using h₁)
    have ht₁ := Lifts.context.isPath_unique (isPath_forget q₁) hA
    refine ⟨v₁.map (Slice.whisker · [] M) ++ v₂.map (Slice.whisker · t₁ []), ?_, ?_⟩
    · rw [forget, List.map_append]
      exact congrArg₂ _ (hw v₁ [] M) ((hw v₂ t₁ []).trans (by rw [ht₁]; rfl))
    · simpa using (Canon.SlicedTangle.wordIsotopic_comm q₁ q₂ []).plain.symm

/-! ### Directions of one piece -/

variable {x : Slice Unit (NoCoupon Unit)} {P Q : List (TangleEnd Unit)} {a b : TangleEnd Unit}

/-- The directions at a crossing are those below it. -/
theorem eq_crossing {o : Bool} (h : x.forgetDirections = ⟨l, .crossing o, r⟩)
    (hs : x.src = P ++ a :: b :: Q) (hP : P.length = l := by rfl) :
    x = ⟨P, .crossing a b o, Q⟩ := by
  obtain ⟨P', g, Q'⟩ := x
  cases g with
  | coupon box => exact box.elim
  | crossing a' b' o' =>
    simp only [Slice.forgetDirections, Generator.forgetDirections, UnorientedSlice.mk.injEq,
      UnorientedGenerator.crossing.injEq] at h
    obtain ⟨rfl, h'⟩ := List.append_inj hs (h.1.trans hP.symm)
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ Q' = Q := by simpa [Generator.src] using h'
    rw [h.2.1]
  | cup a | cap a => simp [Slice.forgetDirections, Generator.forgetDirections] at h

/-- A minimum has one of two directions. -/
theorem eq_cup (h : x.forgetDirections = ⟨l, .cup, r⟩) (hs : x.src = P ++ Q)
    (hP : P.length = l := by rfl) : ∃ a, x = ⟨P, .cup a, Q⟩ := by
  obtain ⟨P', g, Q'⟩ := x
  cases g with
  | coupon box => exact box.elim
  | cup a =>
    simp only [Slice.forgetDirections, Generator.forgetDirections, UnorientedSlice.mk.injEq,
      true_and] at h
    obtain ⟨rfl, rfl⟩ := List.append_inj hs (h.1.trans hP.symm)
    exact ⟨a, rfl⟩
  | crossing a b o | cap a => simp [Slice.forgetDirections, Generator.forgetDirections] at h

/-- A maximum joins strands with opposite directions. -/
theorem eq_cap (h : x.forgetDirections = ⟨l, .cap, r⟩) (hs : x.src = P ++ a :: b :: Q)
    (hP : P.length = l := by rfl) : b = a.flip ∧ x = ⟨P, .cap a, Q⟩ := by
  obtain ⟨P', g, Q'⟩ := x
  cases g with
  | coupon box => exact box.elim
  | cap a' =>
    simp only [Slice.forgetDirections, Generator.forgetDirections, UnorientedSlice.mk.injEq,
      true_and] at h
    obtain ⟨rfl, h⟩ := List.append_inj hs (h.1.trans hP.symm)
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ a'.flip = b ∧ Q' = Q := by simpa [Generator.src] using h
    exact ⟨rfl, rfl⟩
  | crossing a b o | cup a => simp [Slice.forgetDirections, Generator.forgetDirections] at h

/-! ### Directions taken through the moves -/

open Canon.SlicedTangle (WordIsotopic Move IsotopyMove)

theorem exists_two {v : Oriented} {X Y : UnorientedSlice} (h : forget v = [X, Y]) :
    ∃ x y, v = [x, y] ∧ x.forgetDirections = X ∧ y.forgetDirections = Y := by
  obtain ⟨x, v, rfl, hx, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨y, v, rfl, hy, h⟩ := List.map_eq_cons_iff.1 h
  exact ⟨x, y, by rw [List.map_eq_nil_iff.1 h], hx, hy⟩

theorem exists_three {v : Oriented} {X Y Z : UnorientedSlice} (h : forget v = [X, Y, Z]) :
    ∃ x y z, v = [x, y, z] ∧ x.forgetDirections = X ∧ y.forgetDirections = Y ∧
      z.forgetDirections = Z := by
  obtain ⟨x, v, rfl, hx, h⟩ := List.map_eq_cons_iff.1 h
  obtain ⟨y, z, rfl, hy, hz⟩ := exists_two h
  exact ⟨x, y, z, rfl, hx, hy, hz⟩

/-- One of Turaev's moves as an isotopy of words. -/
theorem of_move {s t : List (TangleEnd Unit)} {v v' : Oriented} (h : Move v v')
    (hv : IsPath s v t) (hv' : IsPath s v' t) : PlainIsotopic s t v v' :=
  (WordIsotopic.of_move (Or.inl h) hv hv').plain

/-- The second Reidemeister move. -/
theorem liftsFrom_second (o : Bool) :
    LiftsFrom 2 [⟨0, .crossing o, 0⟩, ⟨0, .crossing (!o), 0⟩] [] ∧
      LiftsFrom 2 [] [⟨0, .crossing o, 0⟩, ⟨0, .crossing (!o), 0⟩] := by
  have key : ∀ a b : TangleEnd Unit, PlainIsotopic [a, b] [a, b]
      [⟨[], .crossing a b o, []⟩, ⟨[], .crossing b a (!o), []⟩] [] := fun a b =>
    of_move (.crossingPair a b o) ⟨rfl, rfl, rfl⟩ rfl
  constructor
  · intro s t v hs hv hf
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hs
    obtain ⟨x, y, rfl, hx, hy⟩ := exists_two hf
    obtain ⟨h₁, h₂, rfl⟩ := hv
    obtain rfl := eq_crossing (P := []) hx h₁
    obtain rfl := eq_crossing (P := []) hy h₂
    exact ⟨[], rfl, key a b⟩
  · intro s t v hs hv hf
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hs
    obtain rfl := List.map_eq_nil_iff.1 hf
    obtain rfl := hv
    exact ⟨_, rfl, (key a b).symm⟩

/-- The third Reidemeister move. -/
theorem liftsFrom_third :
    LiftsFrom 3 [⟨0, .crossing true, 1⟩, ⟨1, .crossing true, 0⟩, ⟨0, .crossing true, 1⟩]
        [⟨1, .crossing true, 0⟩, ⟨0, .crossing true, 1⟩, ⟨1, .crossing true, 0⟩] ∧
      LiftsFrom 3 [⟨1, .crossing true, 0⟩, ⟨0, .crossing true, 1⟩, ⟨1, .crossing true, 0⟩]
        [⟨0, .crossing true, 1⟩, ⟨1, .crossing true, 0⟩, ⟨0, .crossing true, 1⟩] := by
  constructor <;> intro s t v hs hv hf <;> obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hs <;>
    obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := exists_three hf <;> obtain ⟨h₁, h₂, h₃, rfl⟩ := hv
  · obtain rfl := eq_crossing (P := []) hx h₁
    obtain rfl := eq_crossing (P := [b]) hy h₂
    obtain rfl := eq_crossing (P := []) hz h₃
    exact ⟨_, rfl, of_move (.triangle a b c) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩⟩
  · obtain rfl := eq_crossing (P := [a]) hx h₁
    obtain rfl := eq_crossing (P := []) hy h₂
    obtain rfl := eq_crossing (P := [c]) hz h₃
    exact ⟨_, rfl, (of_move (.triangle a b c) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩).symm⟩

/-- A strand with a maximum on its left is straightened. -/
theorem liftsFrom_zigzagLeft :
    LiftsFrom 1 [⟨1, .cup, 0⟩, ⟨0, .cap, 1⟩] [] ∧ LiftsFrom 1 [] [⟨1, .cup, 0⟩, ⟨0, .cap, 1⟩] := by
  have key : ∀ a : TangleEnd Unit, PlainIsotopic [a] [a]
      [⟨[a], .cup a.flip, []⟩, ⟨[], .cap a, [a]⟩] [] := fun a =>
    of_move (.zigzagLeft a) ⟨rfl, by simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt], rfl⟩
      rfl
  constructor <;> intro s t v hs hv hf <;> obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hs
  · obtain ⟨x, y, rfl, hx, hy⟩ := exists_two hf
    obtain ⟨h₁, h₂, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := eq_cup (P := [a]) (Q := []) hx h₁
    obtain ⟨rfl, rfl⟩ := eq_cap (P := []) hy h₂
    exact ⟨[], rfl, by simpa [Slice.tgt, Generator.tgt] using key a⟩
  · obtain rfl := List.map_eq_nil_iff.1 hf
    obtain rfl := hv
    exact ⟨_, rfl, (key a).symm⟩

/-- A strand with a maximum on its right is straightened. -/
theorem liftsFrom_zigzagRight :
    LiftsFrom 1 [⟨0, .cup, 1⟩, ⟨1, .cap, 0⟩] [] ∧ LiftsFrom 1 [] [⟨0, .cup, 1⟩, ⟨1, .cap, 0⟩] := by
  have key : ∀ a : TangleEnd Unit, PlainIsotopic [a] [a]
      [⟨[], .cup a, [a]⟩, ⟨[a], .cap a.flip, []⟩] [] := fun a =>
    of_move (.zigzagRight a)
      ⟨rfl, by simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt], rfl⟩ rfl
  constructor <;> intro s t v hs hv hf <;> obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hs
  · obtain ⟨x, y, rfl, hx, hy⟩ := exists_two hf
    obtain ⟨h₁, h₂, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := eq_cup (P := []) (Q := [a]) hx h₁
    obtain ⟨rfl, rfl⟩ := eq_cap (P := [b]) hy h₂
    exact ⟨[], rfl, by simpa [Slice.tgt, Generator.tgt] using key b⟩
  · obtain rfl := List.map_eq_nil_iff.1 hf
    obtain rfl := hv
    exact ⟨_, rfl, (key a).symm⟩

/-- A crossing passes from one side of a maximum to the other. -/
theorem liftsFrom_turn (o : Bool) :
    LiftsFrom 3 [⟨0, .crossing o, 1⟩, ⟨1, .cap, 0⟩] [⟨1, .crossing (!o), 0⟩, ⟨0, .cap, 1⟩] ∧
      LiftsFrom 3 [⟨1, .crossing (!o), 0⟩, ⟨0, .cap, 1⟩] [⟨0, .crossing o, 1⟩, ⟨1, .cap, 0⟩] := by
  have key : ∀ a b : TangleEnd Unit, PlainIsotopic [a, b, a.flip] [b]
      [⟨[], .crossing a b o, [a.flip]⟩, ⟨[b], .cap a, []⟩]
      [⟨[a], .crossing b a.flip (!o), []⟩, ⟨[], .cap a, [b]⟩] := fun a b =>
    ((PlainIsotopic.refl (s := [a, b, a.flip]) (t := [b, a, a.flip])
        (w := [⟨[], .crossing a b o, [a.flip]⟩]) ⟨rfl, rfl⟩).append
      (of_move (.slideCap b a (!o)) ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩).symm).trans
    (((of_move (.crossingPair a b o) ⟨rfl, rfl, rfl⟩ rfl).whisker [] [a.flip]).append
      (.refl (s := [a, b, a.flip]) (t := [b]) ⟨rfl, rfl, rfl⟩))
  constructor <;> intro s t v hs hv hf <;> obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hs <;>
    obtain ⟨x, y, rfl, hx, hy⟩ := exists_two hf <;> obtain ⟨h₁, h₂, rfl⟩ := hv
  · obtain rfl := eq_crossing (P := []) hx h₁
    obtain ⟨rfl, rfl⟩ := eq_cap (P := [b]) hy h₂
    exact ⟨_, rfl, key a b⟩
  · obtain rfl := eq_crossing (P := [a]) hx h₁
    obtain ⟨rfl, rfl⟩ := eq_cap (P := []) hy h₂
    exact ⟨_, rfl, (key a b).symm⟩

/-- The first Reidemeister move. -/
theorem liftsFrom_curl (o : Bool) :
    LiftsFrom 1 [⟨1, .cup, 0⟩, ⟨0, .crossing o, 1⟩, ⟨1, .cap, 0⟩] [] ∧
      LiftsFrom 1 [] [⟨1, .cup, 0⟩, ⟨0, .crossing o, 1⟩, ⟨1, .cap, 0⟩] := by
  constructor <;> intro s t v hs hv hf <;> obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hs
  · obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := exists_three hf
    obtain ⟨h₁, h₂, h₃, rfl⟩ := hv
    obtain ⟨b, rfl⟩ := eq_cup (P := [a]) (Q := []) hx h₁
    obtain rfl := eq_crossing (P := []) hy h₂
    obtain ⟨h, rfl⟩ := eq_cap (P := [b]) hz h₃
    obtain rfl : b = a := by simpa using congrArg TangleEnd.flip h
    exact ⟨[], rfl, .uncurl b o⟩
  · obtain rfl := List.map_eq_nil_iff.1 hf
    obtain rfl := hv
    exact ⟨_, rfl, (PlainIsotopic.uncurl a o).symm⟩

end Published2.Links.UnorientedLifts
