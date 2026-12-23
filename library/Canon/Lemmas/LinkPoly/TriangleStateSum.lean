import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.StateCircles.Triangle
import Canon.Lemmas.LinkPoly.LocalStateSum
import Canon.Lemmas.LinkPoly.StateSumForm
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.FlipTriangle

/-!
# State sums and the third Reidemeister move

Let three crossings of a diagram `D` be the corners of a triangular face, given by darts `a`,
`b`, `c` as in `Diagram.PD.FlipsTriangle`.  The twelve darts at the three crossings form a block
of `D`, a copy of the standard triangle of `Canon.Lemmas.StateCircles.Triangle`, and the move
across the triangle, `Diagram.PD.flipTriangle`, replaces it by the flipped standard triangle
without touching the rest of the diagram.  So in both diagrams the number of circles of a state
is read off the local state at the three crossings and five numbers that only depend on the
state outside (`LinkPoly.numCircles_eq_triangleCount`,
`LinkPoly.numCircles_conj_eq_triangleCount`), and the state sum identity
`StateSum.stateSum_triangle` gives

* `LinkPoly.stateSum_flipTriangle`, `LinkPoly.stateSum_of_isOmega3`: the sum over the sets of
  crossings of `T ^ (n - 2 |S|) * δ ^ c(S)`, where `c(S)` is the number of circles of the state
  with the `B`-smoothing at the crossings of `S`, is the same for a diagram and for the diagram
  with a strand moved across a triangle.

This file does not use the Kauffman bracket by name, so that its tests can quote it; the named
form is `LinkPoly.kauffmanBracket_flipTriangle` in `Canon.Lemmas.LinkPoly.BracketTriangle`.
-/

namespace LinkPoly

open Diagram StateCircles Equiv

variable (D : PD)

/-- The dart `t + 1` places counterclockwise after the dart `d` at the same crossing. -/
def cornerDart (d : D.Dart) (t : ZMod 4) : D.Dart := (d.1, t + d.2 + 1)

theorem cornerDart_zero (d : D.Dart) : cornerDart D d 0 = D.rot d :=
  Prod.ext rfl (congrArg (· + 1) (zero_add d.2))

theorem cornerDart_one (d : D.Dart) : cornerDart D d 1 = D.opp d := by
  have h : ∀ i : ZMod 4, 1 + i + 1 = i + 2 := by decide
  exact Prod.ext rfl (h d.2)

theorem cornerDart_two (d : D.Dart) : cornerDart D d 2 = D.opp (D.rot d) := by
  have h : ∀ i : ZMod 4, 2 + i + 1 = i + 1 + 2 := by decide
  exact Prod.ext rfl (h d.2)

theorem cornerDart_three (d : D.Dart) : cornerDart D d 3 = d := by
  have h : ∀ i : ZMod 4, 3 + i + 1 = i := by decide
  exact Prod.ext rfl (h d.2)

theorem cornerDart_fst (d : D.Dart) (t : ZMod 4) : (cornerDart D d t).1 = d.1 := rfl

/-- Every dart at the crossing of `d` is a corner dart. -/
theorem exists_cornerDart (d d' : D.Dart) (h : d'.1 = d.1) : ∃ t, cornerDart D d t = d' :=
  ⟨d'.2 - d.2 - 1, Prod.ext h.symm (show d'.2 - d.2 - 1 + d.2 + 1 = d'.2 by ring)⟩

/-- The smoothing at the corner of a triangle whose sides leave the crossing through the darts
`d` and `D.rot d`: it joins these two darts exactly when the state has the value `D.isOver d`
at the crossing. -/
theorem smooth_cornerDart (s : D.State) (d : D.Dart) (t : ZMod 4) :
    D.smooth s (cornerDart D d t) = cornerDart D d (cornerPairing (s d.1 == D.isOver d) t) := by
  have key : ∀ (o sb : Bool) (i t : ZMod 4),
      (if (decide (t + i + 1 = 1 ∨ t + i + 1 = 3) == o) = sb then t + i + 1 + 1
        else t + i + 1 - 1) =
        cornerPairing (sb == (decide (i = 1 ∨ i = 3) == o)) t + i + 1 := by decide
  obtain ⟨x, i⟩ := d
  show D.smooth s (x, t + i + 1) = (x, _)
  rw [PD.smooth_apply, D.isOver_eq, key]

variable (a b c : D.Dart)

/-- The twelve darts at the three corners of a triangle, as a copy of the standard triangle: the
corner darts `a`, `b`, `c` are the darts `3` of the three crossings, the darts after them the
darts `0`. -/
def triDart (z : Fin 3 × ZMod 4) : D.Dart := cornerDart D (![a, b, c] z.1) z.2

variable {D a b c}

theorem triDart_injective (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) :
    Function.Injective (triDart D a b c) := by
  rintro ⟨m, t⟩ ⟨m', t'⟩ h
  have h1 : (triDart D a b c (m, t)).1 = (triDart D a b c (m', t')).1 := congrArg Prod.fst h
  have key : ∀ m m' : Fin 3, (![a, b, c] m).1 = (![a, b, c] m').1 → m = m' := by
    intro m m' h1
    fin_cases m <;> fin_cases m'
    · rfl
    · exact absurd h1 hab
    · exact absurd h1 hac
    · exact absurd h1.symm hab
    · rfl
    · exact absurd h1 hbc
    · exact absurd h1.symm hac
    · exact absurd h1.symm hbc
    · rfl
  obtain rfl := key m m' h1
  have h2 : t + (![a, b, c] m).2 + 1 = t' + (![a, b, c] m).2 + 1 := congrArg Prod.snd h
  rw [add_left_inj, add_left_inj] at h2
  rw [h2]

theorem mem_range_triDart {d : D.Dart} :
    d ∈ Set.range (triDart D a b c) ↔ d.1 = a.1 ∨ d.1 = b.1 ∨ d.1 = c.1 := by
  constructor
  · rintro ⟨⟨m, t⟩, rfl⟩
    fin_cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (h | h | h)
    · obtain ⟨t, ht⟩ := exists_cornerDart D a d h
      exact ⟨(0, t), ht⟩
    · obtain ⟨t, ht⟩ := exists_cornerDart D b d h
      exact ⟨(1, t), ht⟩
    · obtain ⟨t, ht⟩ := exists_cornerDart D c d h
      exact ⟨(2, t), ht⟩

/-- The smoothing preserves the complement of the three crossings. -/
theorem smooth_notMem_range_triDart (s : D.State) (d : D.Dart)
    (h : d ∉ Set.range (triDart D a b c)) : D.smooth s d ∉ Set.range (triDart D a b c) := by
  rw [mem_range_triDart] at h ⊢
  rwa [D.smooth_fst]

/-- On the three crossings, the smoothing of a state is the smoothing of the standard triangle
whose corners are cut off where the state has the value of `D.isOver` at the corner dart. -/
theorem smooth_triDart (s : D.State) (z : Fin 3 × ZMod 4) :
    D.smooth s (triDart D a b c z) = triDart D a b c
      (trianglePairing (s a.1 == D.isOver a) (s b.1 == D.isOver b) (s c.1 == D.isOver c) z) := by
  obtain ⟨m, t⟩ := z
  fin_cases m <;> exact smooth_cornerDart D s _ t

/-- The sides of the triangle are the sides of the standard triangle. -/
theorem edge_triDart (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (z : Fin 3 × ZMod 4) (hz : triEdge z ≠ z) :
    D.edge (triDart D a b c z) = triDart D a b c (triEdge z) := by
  have key : ∀ z : Fin 3 × ZMod 4, triEdge z ≠ z →
      (z = (0, 0) ∧ triEdge z = (1, 3)) ∨ (z = (1, 3) ∧ triEdge z = (0, 0)) ∨
      (z = (1, 0) ∧ triEdge z = (2, 3)) ∨ (z = (2, 3) ∧ triEdge z = (1, 0)) ∨
      (z = (2, 0) ∧ triEdge z = (0, 3)) ∨ (z = (0, 3) ∧ triEdge z = (2, 0)) := by decide
  have e0 : triDart D a b c (0, 0) = D.rot a := cornerDart_zero D a
  have e1 : triDart D a b c (1, 0) = D.rot b := cornerDart_zero D b
  have e2 : triDart D a b c (2, 0) = D.rot c := cornerDart_zero D c
  have f0 : triDart D a b c (0, 3) = a := cornerDart_three D a
  have f1 : triDart D a b c (1, 3) = b := cornerDart_three D b
  have f2 : triDart D a b c (2, 3) = c := cornerDart_three D c
  rcases key z hz with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
  · rw [e0, f1, h₁]
  · rw [e0, f1, ← h₁, D.edge_edge]
  · rw [e1, f2, h₂]
  · rw [e1, f2, ← h₂, D.edge_edge]
  · rw [e2, f0, h₃]
  · rw [e2, f0, ← h₃, D.edge_edge]

/-- The exchange of passages at the triangle, written on the twelve darts of the block. -/
theorem trianglePerm_eq : D.trianglePerm a b c =
    swap (triDart D a b c (0, 0)) (triDart D a b c (1, 1)) *
      swap (triDart D a b c (0, 2)) (triDart D a b c (1, 3)) *
      swap (triDart D a b c (1, 0)) (triDart D a b c (2, 1)) *
      swap (triDart D a b c (1, 2)) (triDart D a b c (2, 3)) *
      swap (triDart D a b c (2, 0)) (triDart D a b c (0, 1)) *
      swap (triDart D a b c (2, 2)) (triDart D a b c (0, 3)) := by
  show _ = swap (cornerDart D a 0) (cornerDart D b 1) * swap (cornerDart D a 2) (cornerDart D b 3) *
    swap (cornerDart D b 0) (cornerDart D c 1) * swap (cornerDart D b 2) (cornerDart D c 3) *
    swap (cornerDart D c 0) (cornerDart D a 1) * swap (cornerDart D c 2) (cornerDart D a 3)
  simp only [cornerDart_zero, cornerDart_one, cornerDart_two, cornerDart_three]
  rfl

/-- The exchange of passages fixes the darts at the other crossings. -/
theorem trianglePerm_of_notMem (d : D.Dart) (h : d ∉ Set.range (triDart D a b c)) :
    D.trianglePerm a b c d = d := by
  have key : ∀ z z', swap (triDart D a b c z) (triDart D a b c z') d = d := fun z z' =>
    swap_apply_of_ne_of_ne (fun h' => h ⟨z, h'.symm⟩) (fun h' => h ⟨z', h'.symm⟩)
  simp only [trianglePerm_eq, Perm.mul_apply, key]

/-- On the block, the exchange of passages is that of the standard triangle. -/
theorem trianglePerm_triDart (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (z : Fin 3 × ZMod 4) :
    D.trianglePerm a b c (triDart D a b c z) = triDart D a b c (triSwap z) := by
  simp only [trianglePerm_eq, triSwap, Perm.mul_apply,
    (triDart_injective hab hbc hac).swap_apply]

variable (D a b c)

/-- The number of circles of the state `S` outside the triangle when the three crossings are
replaced by the matching `μ` of the six strand ends: the classes of the darts at the other
crossings and the six boundary darts, closed up by `μ`, and the components without crossings. -/
noncomputable def outerCount (μ : Fin 6 → Fin 6) (S : Finset D.Crossing) : ℕ :=
  Nat.card (Quotient (closedUpSetoid
    (outsideRel D.edge (D.smooth fun x => decide (x ∈ S)) (triDart D a b c) triBoundary)
    (matchRel μ))) +
    D.loops

variable {D a b c}

/-- The outer count does not depend on the state at the three crossings. -/
theorem outerCount_sdiff (μ : Fin 6 → Fin 6) (S : Finset D.Crossing) :
    outerCount D a b c μ (S \ {a.1, b.1, c.1}) = outerCount D a b c μ S := by
  unfold outerCount
  rw [outsideRel_congr D.edge (τ := D.smooth fun x => decide (x ∈ S \ {a.1, b.1, c.1}))
    (τ' := D.smooth fun x => decide (x ∈ S)) (triDart D a b c) triBoundary ?_]
  intro d hd
  rw [mem_range_triDart] at hd
  have hs : decide (d.1 ∈ S \ {a.1, b.1, c.1}) = decide (d.1 ∈ S) := by
    refine decide_eq_decide.2 ?_
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact and_iff_left hd
  unfold PD.smooth
  simp only [hs]

/-- The table `StateSum.triangleCount` in terms of the matchings of the standard triangle. -/
theorem triangleCount_eq {C : Type*} (P : (Fin 6 → Fin 6) → Finset C → ℕ) (tx ty tz : Bool)
    (S : Finset C) :
    StateSum.triangleCount (P matchC) (P matchS) (P matchX) (P matchY) (P matchZ) tx ty tz S =
      P (triMatch tx ty tz) S + triClosed tx ty tz := by
  cases tx <;> cases ty <;> cases tz <;> rfl

/-- The table `StateSum.triangleCount` with the two outer matchings exchanged, in terms of the
matchings of the flipped standard triangle. -/
theorem triangleCount_flip_eq {C : Type*} (P : (Fin 6 → Fin 6) → Finset C → ℕ) (tx ty tz : Bool)
    (S : Finset C) :
    StateSum.triangleCount (P matchS) (P matchC) (P matchX) (P matchY) (P matchZ) tx ty tz S =
      P (triMatchFlip tx ty tz) S + triClosed tx ty tz := by
  cases tx <;> cases ty <;> cases tz <;> rfl

/-- **The circles of a state at a triangle.**  The number of circles of a state of a diagram
with a triangular face is given by the table `StateSum.triangleCount`: the corner at a crossing
is cut off when the state has there the value of `D.isOver` at the corner dart. -/
theorem numCircles_eq_triangleCount (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (S : Finset D.Crossing) :
    (D.numCircles fun x => decide (x ∈ S)) =
      StateSum.triangleCount (outerCount D a b c matchC) (outerCount D a b c matchS)
        (outerCount D a b c matchX) (outerCount D a b c matchY) (outerCount D a b c matchZ)
        (decide (a.1 ∈ S) == D.isOver a) (decide (b.1 ∈ S) == D.isOver b)
        (decide (c.1 ∈ S) == D.isOver c) (S \ {a.1, b.1, c.1}) := by
  rw [triangleCount_eq (outerCount D a b c), outerCount_sdiff, D.numCircles_eq,
    numCircles_triangle D.edge (D.smooth fun x => decide (x ∈ S)) D.edge_edge (triDart D a b c)
      (triDart_injective hab hbc hac) _ _ _ (edge_triDart h₁ h₂ h₃)
      (smooth_triDart fun x => decide (x ∈ S)) (smooth_notMem_range_triDart _)]
  unfold outerCount
  exact Nat.add_right_comm _ _ _

/-- **The circles of a state after the move.**  When the arcs of the diagram are carried along
the exchange of passages at the triangle, the number of circles of a state is given by the same
table with the two outer matchings exchanged. -/
theorem numCircles_conj_eq_triangleCount (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (S : Finset D.Crossing) :
    numCircles (fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
        (D.smooth fun x => decide (x ∈ S)) + D.loops =
      StateSum.triangleCount (outerCount D a b c matchS) (outerCount D a b c matchC)
        (outerCount D a b c matchX) (outerCount D a b c matchY) (outerCount D a b c matchZ)
        (decide (a.1 ∈ S) == D.isOver a) (decide (b.1 ∈ S) == D.isOver b)
        (decide (c.1 ∈ S) == D.isOver c) (S \ {a.1, b.1, c.1}) := by
  rw [triangleCount_flip_eq (outerCount D a b c), outerCount_sdiff,
    numCircles_triangle_conj D.edge (D.smooth fun x => decide (x ∈ S)) D.edge_edge
      (triDart D a b c) (triDart_injective hab hbc hac) _ _ _ (edge_triDart h₁ h₂ h₃)
      (smooth_triDart fun x => decide (x ∈ S)) (smooth_notMem_range_triDart _)
      (D.trianglePerm a b c) trianglePerm_of_notMem (trianglePerm_triDart hab hbc hac)]
  unfold outerCount
  exact Nat.add_right_comm _ _ _

/-- **The state sum and the third Reidemeister move.**  Moving a strand across a triangular face
whose three strands lie in three layers does not change the sum, over the sets `S` of crossings,
of `T ^ (n - 2 |S|) * δ ^ c(S)`, where `c(S)` is the number of circles of the state that gives
the `B`-smoothing to the crossings of `S`. -/
theorem stateSum_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    (StateSum.stateSum fun S : Finset (D.flipTriangle a b c).Crossing =>
      (D.flipTriangle a b c).numCircles fun x => decide (x ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun x => decide (x ∈ S) := by
  have e : (D.flipTriangle a b c).edge =
      fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) :=
    funext fun d => PD.flipTriangle_edge hab hbc hac h₁ h₂ h₃ d
  have key : ∀ S : Finset D.Crossing,
      ((D.flipTriangle a b c).numCircles fun x => decide (x ∈ S)) =
        numCircles (fun d => D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
          (D.smooth fun x => decide (x ∈ S)) + D.loops := fun S => by
    rw [PD.numCircles_eq, e]
    rfl
  refine (congrArg StateSum.stateSum (funext key)).trans ?_
  exact (StateSum.stateSum_triangle hab hac hbc _ _ _ hov _ _ _ _ _ _ _
    (numCircles_eq_triangleCount hab hbc hac h₁ h₂ h₃)
    (numCircles_conj_eq_triangleCount hab hbc hac h₁ h₂ h₃)).symm

/-- The state sum over the sets of crossings does not depend on the labelling of the diagram. -/
theorem stateSum_of_iso {D D' : PD} (h : D.Iso D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  rw [← bracketSum_eq_stateSum D', ← bracketSum_eq_stateSum D]
  exact (h.sum_state_eq fun m n k =>
    (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) ^ m *
      ((((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit)⁻¹ : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) ^ n *
      (-(((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) ^ 2 -
        ((((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit)⁻¹ : (LaurentPolynomial ℤ)ˣ) :
          LaurentPolynomial ℤ) ^ 2) ^ k).symm

/-- The state sums of a diagram and of the diagram obtained by moving a strand across a triangle
agree. -/
theorem stateSum_of_flipsTriangle {D D' : PD} (h : D.FlipsTriangle D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hov, hiso⟩ := PD.flipsTriangle_iff.1 h
  exact (stateSum_of_iso hiso).trans (stateSum_flipTriangle hab hbc hac h₁ h₂ h₃ hov)

/-- **The state sum is invariant under the third Reidemeister move `Ω₃`.** -/
theorem stateSum_of_isOmega3 {D D' : PD} (h : D.IsOmega3 D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) :=
  h.elim stateSum_of_flipsTriangle fun h' => (stateSum_of_flipsTriangle h').symm

end LinkPoly
