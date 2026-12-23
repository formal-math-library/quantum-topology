/-
A crossing rotated through a cup and a cap.
-/
import Canon.Lemmas.FoamCategories.Comparison.CoordinateExclusion
import Canon.Lemmas.FoamCategories.Comparison.TangleWords

/-!
# Rotated crossings

A crossing between a cup and a cap is a framed isotopy away from the crossing turned through a
quarter, and the homology of the complexes of the factors does not see the rotation.

* `FoamCat.ColouredKR.framedIsotopic_rotate`: the isotopy.
* `FoamCat.ColouredKR.sameTotal_rotate`: the factors.
-/

namespace FoamCat.ColouredKR

open Diagram.Layered

variable {n : ℕ}

/-- The three layers have the words of the crossing. -/
theorem isTanglePath_rotatedLayers {p q : List (Strand n)} {x y : Strand n} {over : Bool}
    {w w' : List (Strand n)}
    (h : IsTanglePath w [((p, .cross x y over, q) : LinkLayer n)] w') :
    IsTanglePath w (rotatedLayers p q x y over) w' := by
  simp only [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [rotatedLayers, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cup,
    Piece.cap, List.append_assoc]

/-- **A crossing is isotopic to its rotation.** -/
theorem framedIsotopic_rotate (B C : List (LinkLayer n)) (p q : List (Strand n)) (x y : Strand n)
    (over : Bool) (D D' : LinkDiagram n) (hD : D.1 = B ++ [(p, .cross x y over, q)] ++ C)
    (hD' : D'.1 = B ++ rotatedLayers p q x y over ++ C) : FramedIsotopic D D' := by
  let L : LinkLayer n := (p, .cross x y over, q)
  let M₁ : List (LinkLayer n) :=
    [L, (p, .cup y, y :: x :: q), (p ++ [y], .cap y, x :: q)]
  let M₂ : List (LinkLayer n) :=
    [(p, .cup y, x :: y :: q), (p ++ [y, y.reverse], .cross x y over, q),
      (p ++ [y], .cap y, x :: q)]
  have h₀ : IsTanglePath [] (B ++ [L] ++ C) [] := hD ▸ D.2
  have h₁ : IsTanglePath [] (B ++ M₁ ++ C) [] := h₀.replace fun w w' h => by
    simp only [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, L] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [M₁, L, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cup,
      Piece.cap, List.append_assoc]
  have h₂ : IsTanglePath [] (B ++ M₂ ++ C) [] := h₀.replace fun w w' h => by
    simp only [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, L] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [M₂, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cup,
      Piece.cap, List.append_assoc]
  refine .trans _ ⟨_, h₁⟩ _ (.symm _ _ (.rel _ _ (.inl ?_)))
    (.trans _ ⟨_, h₂⟩ _ (.symm _ _ (.rel _ _ (.inl ?_))) (.rel _ _ (.inl ?_)))
  · refine ⟨B ++ [L], C, [([], .cup y, [y]), ([y], .cap y, [])], [], p, x :: q,
      .inr (.inl ⟨y, rfl, rfl⟩), ?_, by simpa [L] using hD⟩
    simp [M₁, Layer.whisker]
  · refine ⟨B, (p ++ [y], .cap y, x :: q) :: C,
      [([], .cup y, [] ++ [x, y]), ([y, y.reverse] ++ [], .cross x y over, [])],
      [([] ++ [], .cross x y over, []), ([], .cup y, [] ++ [y, x])], p, q,
      .inl ⟨.cup y, .cross x y over, [], rfl, rfl⟩, ?_, ?_⟩ <;>
      simp [M₁, M₂, L, Layer.whisker]
  · refine ⟨B ++ [(p, .cup y, x :: y :: q)], C,
      [([y.reverse], .cross x y over, []), ([], .cap y, [x])],
      [([], .cross y.reverse x (!over), [y]), ([x], .cap y, [])], p ++ [y], q,
      .inr (.inr (.inr (.inl ⟨x, y, over, rfl, rfl⟩))), ?_, ?_⟩
    · simp [M₂, Layer.whisker]
    · simp [hD', rotatedLayers, Layer.whisker]

/-- A map of coordinates that shifts the boundaries of a sequence of layers shifts its pieces. -/
theorem rawArcs_map (f : ℕ × ℕ → ℕ × ℕ) : ∀ (ls : List (LinkLayer n)) (i i' : ℕ),
    (∀ m ≤ ls.length, ∀ j, f (i + m, j) = (i' + m, j)) →
    (rawArcs i ls).map (Prod.map f f) = rawArcs i' ls ∧
      (rawCrossings i ls).map (fun C => (C.1, C.2.1, C.2.2.1, f ∘ C.2.2.2)) = rawCrossings i' ls
  | [], _, _, _ => ⟨rfl, rfl⟩
  | l :: ls, i, i', h => by
    obtain ⟨h₁, h₂⟩ := rawArcs_map f ls (i + 1) (i' + 1) fun m hm j => by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact h _ (by rw [List.length_cons]; omega) j
    have e₀ : ∀ j, f (i, j) = (i', j) := h 0 (Nat.zero_le _)
    have e₁ : ∀ j, f (i + 1, j) = (i' + 1, j) := h 1 (by simp)
    have hs : ∀ (w : List (Strand n)) (a a' : ℕ),
        (straightArcs i w a a').map (Prod.map f f) = straightArcs i' w a a' := by
      intro w
      induction w with
      | nil => intros; rfl
      | cons z w ih =>
        intro a a'
        cases hz : z.forward <;> simp [straightArcs, coordPair, hz, ih, e₀, e₁]
    obtain ⟨p, pc, q⟩ := l
    simp only [rawArcs, rawCrossings, List.map_append, h₁, h₂]
    refine ⟨congrArg₂ (· ++ ·) ?_ rfl, congrArg₂ (· ++ ·) ?_ rfl⟩
    · simp only [rawLayerArcs, List.map_append, hs]
      refine congrArg₂ (· ++ ·) rfl ?_
      rcases pc with e | z | z | ⟨z, z', o⟩
      · exact e.elim
      · cases hz : z.forward <;> simp [turnArcs, coordPair, hz, e₀]
      · cases hz : z.forward <;> simp [turnArcs, coordPair, hz, e₁]
      · rfl
    · rcases pc with e | z | z | ⟨z, z', o⟩
      · exact e.elim
      · rfl
      · rfl
      · simp only [rawLayerCrossings]
        split_ifs <;> simp only [List.map_cons, List.map_nil] <;>
          refine List.singleton_inj.2 (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) <;>
          funext j <;> fin_cases j <;> simp [*]

/-- Each mark that goes lies on one of the two middle boundaries. -/
theorem goneCoord_excludedArcs (b : ℕ) (p q : List (Strand n)) (x y : Strand n)
    {A : Bool × (ℕ × ℕ) × (ℕ × ℕ)} (hA : A ∈ excludedArcs b p q x y) :
    ((goneCoord A).1 = b + 1 ∨ (goneCoord A).1 = b + 2) ∧ goneCoord A ≠ keptCoord A := by
  simp only [excludedArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with ((rfl | rfl | rfl | rfl | rfl) | hA | hA) | hA | hA
  all_goals first
    | (simp [tag_ends]; done)
    | (obtain ⟨j, -, h₁, h₂⟩ := mem_straightGone _ _ _ _ hA
       simp [h₁, h₂])

/-- The words of the two diagrams. -/
theorem words_rotated {B C : List (LinkLayer n)} {p q : List (Strand n)} {x y : Strand n}
    {over : Bool} (h : IsTanglePath [] (B ++ [(p, .cross x y over, q)] ++ C) []) :
    let w := wordAt [] (B ++ [(p, .cross x y over, q)] ++ C)
    let w' := wordAt [] (B ++ rotatedLayers p q x y over ++ C)
    (∀ i ≤ B.length, w' i = w i) ∧ (∀ i, w' (B.length + 3 + i) = w (B.length + 1 + i)) ∧
      w B.length = p ++ [x, y] ++ q ∧ w (B.length + 1) = p ++ [y, x] ++ q ∧
      w' (B.length + 1) = p ++ [y, y.reverse, x, y] ++ q ∧
      w' (B.length + 2) = p ++ [y, x, y.reverse, y] ++ q := by
  obtain ⟨u, hu, -⟩ := IsTanglePath.exists_of_append h
  obtain ⟨v, hv, hu'⟩ := IsTanglePath.exists_of_append hu
  obtain rfl := hu'.1
  have hB := wordAt_length hv
  simp only
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, wordAt_append_left _ _ _ _ hi,
      wordAt_append_left _ _ _ _ hi]
  · rw [Nat.add_assoc, Nat.add_assoc, List.append_assoc, List.append_assoc, wordAt_append_right,
      wordAt_append_right, hB, Nat.add_comm 3, Nat.add_comm 1]
    simp [rotatedLayers, wordAt, Layer.cod, Piece.cod, Piece.cup, Piece.cap, Piece.cross]
  · rw [List.append_assoc B, wordAt_append_left _ _ _ _ le_rfl, hB]
    simp [Layer.dom, Piece.dom, Piece.cross]
  all_goals
    rw [List.append_assoc B, wordAt_append_right, hB]
    simp [rotatedLayers, wordAt, Layer.cod, Piece.cod, Piece.cup, Piece.cap, Piece.cross,
      List.append_assoc]

/-- The colour of a mark is that of its image. -/
theorem colour_mergedMark {b : ℕ} {p q : List (Strand n)} {x y : Strand n}
    {w w' : ℕ → List (Strand n)} (low : ∀ i ≤ b, w' i = w i)
    (high : ∀ i, w' (b + 3 + i) = w (b + 1 + i)) (w₀ : w b = p ++ [x, y] ++ q)
    (w₁ : w (b + 1) = p ++ [y, x] ++ q) (m₁ : w' (b + 1) = p ++ [y, y.reverse, x, y] ++ q)
    (m₂ : w' (b + 2) = p ++ [y, x, y.reverse, y] ++ q) {i j c : ℕ}
    (hc : ((w' i)[j]?).map Strand.colour = some c) :
    ((w (mergedMark b p.length (i, j)).1)[(mergedMark b p.length (i, j)).2]?).map
      Strand.colour = some c := by
  simp only [mergedMark]
  by_cases h₁ : i ≤ b
  · simpa [h₁, ← low i h₁] using hc
  by_cases h₂ : b + 3 ≤ i
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₂
    rw [high] at hc
    simpa [h₁, h₂, show b + 3 + m - 2 = b + 1 + m by omega] using hc
  have hi : i = b + 1 ∨ i = b + 2 := by omega
  by_cases hj : j < p.length
  · rcases hi with rfl | rfl <;> simpa [hj, m₁, m₂, w₀, List.getElem?_append_left] using hc
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
  have sub : ∀ t, p.length + (t + 3) - 2 = p.length + (t + 1) := fun t => by omega
  rcases hi with rfl | rfl <;> rcases t with _ | _ | _ | t <;>
    simp [m₁, m₂, w₀, w₁, List.getElem?_append_right, Nat.add_assoc, sub] at hc ⊢ <;>
    simpa using hc

variable {k : Type} [Field k] [CharZero k]

/-- **The factors do not see the rotation.** -/
theorem sameTotal_rotate (B C : List (LinkLayer n)) (p q : List (Strand n)) (x y : Strand n)
    (over : Bool) (D D' : LinkDiagram n) (hD : D.1 = B ++ [(p, .cross x y over, q)] ++ C)
    (hD' : D'.1 = B ++ rotatedLayers p q x y over ++ C)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (factors k D' χ)) (listFamily (factors k D χ)) := by
  have h : IsTanglePath [] (B ++ [((p, .cross x y over, q) : LinkLayer n)] ++ C) [] := hD ▸ D.2
  obtain ⟨low, high, w₀, w₁, m₁, m₂⟩ := words_rotated h
  refine sameTotal_factors (L₀ := excludedArcs B.length p q x y)
    (R₀ := rawArcs 0 B ++ remainingArcs B.length p q ++ rawArcs (B.length + 3) C)
    (f := mergedMark B.length p.length) (g := liftedMark B.length) ?_ χ hχ
  have hlen : D.1.length = B.length + 1 + C.length ∧ D'.1.length = B.length + 3 + C.length := by
    rw [hD, hD']
    simp [rotatedLayers]
    omega
  have hB := rawArcs_map (mergedMark B.length p.length) B 0 0 fun m hm j => by
    simp [mergedMark, hm]
  have hC := rawArcs_map (mergedMark B.length p.length) C (B.length + 3) (B.length + 1)
    fun m _ j => by
      simp [mergedMark, show ¬B.length + 3 + m ≤ B.length by omega,
        show B.length + 3 + m - 2 = B.length + 1 + m by omega]
  obtain ⟨hrot, hrot'⟩ := rawArcs_rotated B.length p q x y over
  constructor
  · intro v
    obtain ⟨u, hu, hu'⟩ := exists_markCoord D (i := (mergedMark B.length p.length
        (markCoord D' v)).1) (j := (mergedMark B.length p.length (markCoord D' v)).2)
      (c := pointColour D' v) (by
        have : (markCoord D' v).1 ≤ D'.1.length := Nat.le_of_lt_succ v.1.isLt
        simp only [mergedMark]
        split_ifs <;> (try simp only) <;> omega) (by
        rw [hD]
        exact colour_mergedMark low high w₀ w₁ m₁ m₂ (hD' ▸ colour_markCoord D' v))
    exact ⟨u, hu, hu'⟩
  · intro u
    have hu : (markCoord D u).1 ≤ D.1.length := Nat.le_of_lt_succ u.1.isLt
    have hc := colour_markCoord D u
    simp only [liftedMark]
    by_cases hle : (markCoord D u).1 ≤ B.length
    · rw [if_pos hle]
      obtain ⟨v, hv, -⟩ := exists_markCoord D' (i := (markCoord D u).1) (j := (markCoord D u).2)
        (by omega) (by rw [hD', low _ hle, ← hD]; exact hc)
      exact ⟨v, hv, by simp [mergedMark, hle]⟩
    · rw [if_neg hle]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show B.length + 1 ≤ (markCoord D u).1 by omega)
      obtain ⟨v, hv, -⟩ := exists_markCoord D' (i := (markCoord D u).1 + 2)
        (j := (markCoord D u).2) (by omega) (by
          rw [hD', show (markCoord D u).1 + 2 = B.length + 3 + m by omega, high, ← hm, ← hD]
          exact hc)
      refine ⟨v, hv, ?_⟩
      simp [mergedMark, show ¬(markCoord D u).1 + 2 ≤ B.length by omega,
        show B.length + 3 ≤ (markCoord D u).1 + 2 by omega]
  · rw [hD', (rawArcs_append 0 _ C).1, (rawArcs_append 0 B _).1]
    simp only [List.length_append, rotatedLayers, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd]
    refine ((hrot.append_left _).append_right _).trans ?_
    refine List.perm_iff_count.2 fun t => ?_
    simp only [List.count_append]
    omega
  · rw [List.map_append, List.map_append, hB.1, hC.1, map_remainingArcs, hD,
      (rawArcs_append 0 _ C).1, (rawArcs_append 0 B _).1]
    simp [rawArcs, rawLayerArcs, turnArcs, Piece.cross, Piece.dom, Piece.cod]
  · rw [hD', (rawArcs_append 0 _ C).2, (rawArcs_append 0 B _).2, hD, (rawArcs_append 0 _ C).2,
      (rawArcs_append 0 B _).2]
    simp only [List.length_append, rotatedLayers, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, List.map_append]
    refine List.Perm.of_eq ?_
    rw [hB.2, hC.2]
    refine congrArg (· ++ _) (congrArg (_ ++ ·) ?_)
    exact (congrArg _ hrot').trans ((map_rotatedCrossing B.length p q x y over).trans
      (List.append_nil _).symm)
  · exact fun A hA => mergedMark_excludedArcs B.length p q x y hA
  · exact fun A hA => (goneCoord_excludedArcs B.length p q x y hA).2
  · exact pairwise_excludedArcs B.length p q x y
  · intro v
    have hc := colour_markCoord D' v
    rw [hD'] at hc
    by_cases hmid : (markCoord D' v).1 = B.length + 1 ∨ (markCoord D' v).1 = B.length + 2
    · obtain ⟨A, hA, hA'⟩ := exists_excludedArcs B.length p q x y _ (markCoord D' v).2 hmid (by
        obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hc
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hz
        rcases hmid with e | e <;> simp only [e, m₁, m₂] at hlt <;> simp at hlt <;> omega)
      exact Or.inl (List.mem_map.2 ⟨A, hA, hA'⟩)
    · refine Or.inr ?_
      simp only [liftedMark, mergedMark]
      split_ifs <;> simp only [Prod.ext_iff, and_true] <;> omega
  · intro u hu
    obtain ⟨A, hA, e⟩ := List.mem_map.1 hu
    have hA' := (goneCoord_excludedArcs B.length p q x y hA).1
    rw [e] at hA'
    simp only [liftedMark] at hA'
    split_ifs at hA' with hle
    · omega
    · simp only at hA'
      omega

end FoamCat.ColouredKR
