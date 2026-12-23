/-
The crossing of two seams, as a foam between webs.
-/
import Canon.Lemmas.FoamCategories.Sideways.DistantVertices
import Canon.Lemmas.FoamCategories.SpaceFoam.Cuts
import Canon.Lemmas.FoamCategories.SpaceFoam.SeamTurns

/-!
# The crossing of two seams

Two seams touch when no cut between them is open. Their crossing is then a seam crossing of splits,
of merges, or of a split and a merge. Seams that do not touch pass each other freely: the heights of
two distant vertices are exchanged.

* `FoamCat.SpaceFoam.crossingCell`: the foam at a crossing.
* `FoamCat.SpaceFoam.isSquareMate_crossingCell`: a crossing turned by a quarter is a crossing.
* `FoamCat.SpaceFoam.crossingCell_mul_crossingCell`: two crossings of free seams cancel.
-/

universe u

open PresentedBicategory
open scoped symmDiff

namespace FoamCat.SpaceFoam

/-- No cut in `S` lies strictly between `p` and `q`. -/
def Touch (S : Finset ℕ) (p q : ℕ) : Prop := ∀ x ∈ S, ¬ (p < x ∧ x < q)

instance (S : Finset ℕ) (p q : ℕ) : Decidable (Touch S p q) :=
  inferInstanceAs (Decidable (∀ x ∈ S, ¬ (p < x ∧ x < q)))

section Defs

variable (k : Type u) [CommRing k] (i j : ℕ) (S : Finset ℕ) (p q : ℕ)

/-- The crossing of the seams of two cuts `p < q` that touch, from the web `p q` to the web
`q p`. -/
noncomputable def touchingCell : FoamCell k :=
  (if p ∈ S then if q ∈ S then mergeAssoc k else crossingDown k
    else if q ∈ S then fun L a b c R => squareToN k L c a b R
    else fun L a b c R => pieceCell k L (.assoc a b c) R)
  (beforeCut i S p) (leftOfCut i S p) (q - p) (rightOfCut j S q) (afterCut j S q)

/-- The crossing of the seams of two cuts `p < q` that touch, from the web `q p` to the web
`p q`. -/
noncomputable def touchingCellInv : FoamCell k :=
  (if p ∈ S then if q ∈ S then mergeCoassoc k else crossingUp k
    else if q ∈ S then fun L a b c R => squareToI k L c a b R
    else fun L a b c R => pieceCell k L (.coassoc a b c) R)
  (beforeCut i S p) (leftOfCut i S p) (q - p) (rightOfCut j S q) (afterCut j S q)

/-- The crossing of the seams of two cuts `p < q` with an open cut between, from the web `p q` to
the web `q p`. -/
noncomputable def freeCell : FoamCell k :=
  pieceCell k (beforeCut i S p) (.interchange (seamVertex i j S p) (facets S p q).tail.dropLast
    (seamVertex i j S q)) (afterCut j S q)

/-- The crossing of the seams of two cuts `p < q` with an open cut between, from the web `q p` to
the web `p q`. -/
noncomputable def freeCellInv : FoamCell k :=
  pieceCell k (beforeCut i S p) (.interchangeInv (seamVertex i j S p) (facets S p q).tail.dropLast
    (seamVertex i j S q)) (afterCut j S q)

/-- The crossing of the seams of the cuts `c` and `d`, from the web `c d` to the web `d c`, when the
cuts in `S` are open on its right. -/
noncomputable def crossingCell (c d : ℕ) : FoamCell k :=
  if c < d then if Touch S c d then touchingCell k i j S c d else freeCell k i j S c d
  else if Touch S d c then touchingCellInv k i j S d c else freeCellInv k i j S d c

end Defs

variable {k : Type u} [CommRing k] {i j N n p q a b c d : ℕ} {S T : Finset ℕ} {L M R : List ℕ}

section Touching

/-- The facets around two cuts that touch. -/
theorem touching_cuts (hip : i < p) (hpq : p < q) (hq : q < j) (h₁ : facets T i p = L ++ [a])
    (h₂ : facets T p q = [b]) (h₃ : facets T q j = c :: R) :
    (beforeCut i T p = L ∧ leftOfCut i T p = a ∧ rightOfCut j T p = (if q ∈ T then b else b + c) ∧
      afterCut j T p = if q ∈ T then c :: R else R) ∧
    (beforeCut i T q = (if p ∈ T then L ++ [a] else L) ∧
      leftOfCut i T q = (if p ∈ T then b else a + b) ∧ rightOfCut j T q = c ∧
      afterCut j T q = R) := by
  have e₁ := facets_join hpq.le hq.le (L := []) h₂ h₃
  have e₂ := facets_join hip.le hpq.le h₁ h₂
  simp only [List.nil_append] at e₁
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [beforeCut, h₁]
  · simp [leftOfCut, h₁]
  · split_ifs at e₁ ⊢ <;> simp [rightOfCut, afterCut, e₁]
  · split_ifs at e₂ ⊢ <;> simp [beforeCut, e₂]
  · split_ifs at e₂ ⊢ <;> simp [leftOfCut, e₂]
  · simp [rightOfCut, h₃]
  · simp [afterCut, h₃]

/-- The region around two cuts that touch. -/
theorem region_touching (hip : i < p) (hpq : p < q) (hq : q < j) (h₁ : facets T i p = L ++ [a])
    (h₂ : facets T p q = [b]) (h₃ : facets T q j = c :: R) :
    region i j T = some (eraseZeros (L ++ (if p ∈ T then if q ∈ T then [a, b, c] else [a, b + c]
      else if q ∈ T then [a + b, c] else [a + b + c]) ++ R)) := by
  have e₁ := facets_join hpq.le hq.le (L := []) h₂ h₃
  simp only [List.nil_append] at e₁
  rw [region, ← eraseZeros_eq_self (zero_notMem_facets (S := T) )]
  congr 2
  split_ifs at e₁ ⊢ with h₄ h₅ h₅ <;>
    simp [facets_join hip.le (hpq.le.trans hq.le) h₁ e₁, h₄, Nat.add_assoc]

/-- The facets around two cuts that touch do not change when these are opened or closed. -/
theorem exists_touching (hip : i < p) (hpq : p < q) (hq : q < j) (ht : Touch S p q) :
    ∃ L a c R, ∀ T : Finset ℕ, (∀ x, x ≠ p → x ≠ q → (x ∈ T ↔ x ∈ S)) →
      facets T i p = L ++ [a] ∧ facets T p q = [q - p] ∧ facets T q j = c :: R := by
  obtain ⟨L, a, h₁⟩ := exists_facets_eq_append (S := S) hip
  obtain ⟨c, R, h₃⟩ := exists_facets_eq_cons (S := S) hq
  refine ⟨L, a, c, R, fun T hT => ⟨?_, ?_, ?_⟩⟩
  · rw [← h₁]
    exact facets_congr fun x _ hx => hT x (by omega) (by omega)
  · exact facets_of_forall hpq fun x hx hx' hxT =>
      ht x ((hT x (by omega) (by omega)).1 hxT) ⟨hx, hx'⟩
  · rw [← h₃]
    exact facets_congr fun x hx _ => hT x (by omega) (by omega)

/-- The facets that meet at two cuts that touch are at most `n` together. -/
theorem touching_le (hj : j ≤ N) (hip : i < p) (hpq : p < q) (hq : q < j) (ht : Touch S p q)
    (hT : IsThin N n T) (h : ∀ x ∈ T, x ∈ S ∧ x ≠ p ∧ x ≠ q) (h₁ : facets S i p = L ++ [a])
    (h₃ : facets S q j = c :: R) : a + (q - p) + c ≤ n := by
  obtain ⟨y, -, hyp, -, hy, e₁⟩ := exists_facets_last (S := S) hip
  obtain ⟨z, hqz, hzj, -, hz, e₂⟩ := exists_facets_first (S := S) hq
  have := hT.sub_le (i := y) (hzj.trans hj) fun x hx hx' hxT => by
    obtain ⟨hxS, hxp, hxq⟩ := h x hxT
    rcases lt_trichotomy x p with hxp' | rfl | hxp'
    · exact hy x hx hxp' hxS
    · exact hxp rfl
    rcases lt_trichotomy x q with hxq' | rfl | hxq'
    · exact ht x hxS ⟨hxp', hxq'⟩
    · exact hxq rfl
    · exact hz x hxq' hx' hxS
  rw [e₁] at h₁
  rw [e₂] at h₃
  obtain ⟨-, ha⟩ := List.append_inj' h₁ rfl
  simp only [List.cons.injEq, and_true] at ha h₃
  omega

/-- The crossing of two touching seams turned by a quarter around the right one. -/
theorem isSquareMate_touching_right (hj : j ≤ N) (hip : i < p) (hpq : p < q) (hq : q < j)
    (ht : Touch S p q) (hT : IsThin N n T) (hTS : ∀ x ∈ T, x ∈ S ∧ x ≠ p ∧ x ≠ q) :
    IsSquareMate k n (region i j S) (seamWord i j (S ∆ {q} ∆ {p}) q) (seamWord i j S q)
      (seamWord i j (S ∆ {q}) p) (seamWord i j S p) (capCell i j S q k) (capCell i j (S ∆ {p}) q k)
      (touchingCellInv k i j (S ∆ {q}) p q) (touchingCell k i j S p q) := by
  obtain ⟨L, a, c, R, hU⟩ := exists_touching (S := S) hip hpq hq ht
  obtain ⟨h₁, h₂, h₃⟩ := hU S fun _ _ _ => Iff.rfl
  obtain ⟨i₁, i₂, i₃⟩ := hU (S ∆ {p}) fun x hx hx' => mem_toggle_iff hx
  obtain ⟨j₁, j₂, j₃⟩ := hU (S ∆ {q}) fun x hx hx' => mem_toggle_iff hx'
  obtain ⟨l₁, l₂, l₃⟩ := hU (S ∆ {q} ∆ {p}) fun x hx hx' =>
    (mem_toggle_iff hx).trans (mem_toggle_iff hx')
  have hn := touching_le hj hip hpq hq ht hT hTS h₁ h₃
  have eh := touching_cuts hip hpq hq h₁ h₂ h₃
  have ei := touching_cuts hip hpq hq i₁ i₂ i₃
  have ej := touching_cuts hip hpq hq j₁ j₂ j₃
  have el := touching_cuts hip hpq hq l₁ l₂ l₃
  have hne := hpq.ne
  have hne' := hpq.ne'
  rw [region_touching hip hpq hq h₁ h₂ h₃]
  by_cases hp : p ∈ S <;> by_cases hq' : q ∈ S <;>
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, hp, hq', hne, hne', not_true_eq_false,
      not_false_eq_true, and_true, and_false, or_true, or_false, and_self, if_true, if_false,
      or_self] at eh ei ej el ⊢ <;>
    simp only [seamWord, seamVertex, capCell, touchingCell, touchingCellInv, eh, ei, ej,
      el, Finset.mem_symmDiff, Finset.mem_singleton, hp, hq', hne, hne', not_true_eq_false,
      not_false_eq_true, and_true, and_false, or_true, or_false, and_self, if_true, if_false,
      or_self, Vertex.word]
  · exact isSquareMate_mergeAssoc_crossingUp (k := k) (L := L) (R := R) hn
  · exact isSquareMate_crossingDown_mergeCoassoc (k := k) (L := L) (R := R) hn
  · exact isSquareMate_squareToN_coassoc (k := k) (L := L) (R := R) hn
  · have := isSquareMate_squareToI (k := k) (n := n) (L := L) (a := c) (c := a) (e := q - p)
      (R := R) (by omega)
    rwa [← Nat.add_assoc] at this

/-- The crossing of two touching seams turned by a quarter around the left one. -/
theorem isSquareMate_touching_left (hj : j ≤ N) (hip : i < p) (hpq : p < q) (hq : q < j)
    (ht : Touch S p q) (hT : IsThin N n T) (hTS : ∀ x ∈ T, x ∈ S ∧ x ≠ p ∧ x ≠ q) :
    IsSquareMate k n (region i j S) (seamWord i j (S ∆ {p} ∆ {q}) p) (seamWord i j S p)
      (seamWord i j (S ∆ {p}) q) (seamWord i j S q) (capCell i j S p k) (capCell i j (S ∆ {q}) p k)
      (touchingCell k i j (S ∆ {p}) p q) (touchingCellInv k i j S p q) := by
  obtain ⟨L, a, c, R, hU⟩ := exists_touching (S := S) hip hpq hq ht
  obtain ⟨h₁, h₂, h₃⟩ := hU S fun _ _ _ => Iff.rfl
  obtain ⟨i₁, i₂, i₃⟩ := hU (S ∆ {p}) fun x hx hx' => mem_toggle_iff hx
  obtain ⟨j₁, j₂, j₃⟩ := hU (S ∆ {q}) fun x hx hx' => mem_toggle_iff hx'
  obtain ⟨l₁, l₂, l₃⟩ := hU (S ∆ {p} ∆ {q}) fun x hx hx' =>
    (mem_toggle_iff hx').trans (mem_toggle_iff hx)
  have hn := touching_le hj hip hpq hq ht hT hTS h₁ h₃
  have eh := touching_cuts hip hpq hq h₁ h₂ h₃
  have ei := touching_cuts hip hpq hq i₁ i₂ i₃
  have ej := touching_cuts hip hpq hq j₁ j₂ j₃
  have el := touching_cuts hip hpq hq l₁ l₂ l₃
  have hne := hpq.ne
  have hne' := hpq.ne'
  rw [region_touching hip hpq hq h₁ h₂ h₃]
  by_cases hp : p ∈ S <;> by_cases hq' : q ∈ S <;>
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, hp, hq', hne, hne', not_true_eq_false,
      not_false_eq_true, and_true, and_false, or_true, or_false, and_self, if_true, if_false,
      or_self] at eh ei ej el ⊢ <;>
    simp only [seamWord, seamVertex, capCell, touchingCell, touchingCellInv, eh, ei, ej,
      el, Finset.mem_symmDiff, Finset.mem_singleton, hp, hq', hne, hne', not_true_eq_false,
      not_false_eq_true, and_true, and_false, or_true, or_false, and_self, if_true, if_false,
      or_self, Vertex.word]
  · exact isSquareMate_squareToN (k := k) (n := n) (L := L) (a := c) (c := a) (e := q - p)
      (R := R) (by omega)
  · exact isSquareMate_assoc (k := k) (L := L) (R := R) hn
  · exact isSquareMate_squareToI_mergeAssoc (k := k) (L := L) (R := R) hn
  · exact isSquareMate_coassoc (k := k) (L := L) (R := R) hn

/-- The crossing of two touching seams goes between the two orders of the seams. -/
theorem touchingCell_mem (hj : j ≤ N) (hip : i < p) (hpq : p < q) (hq : q < j)
    (ht : Touch S p q) (hT : IsThin N n T) (hTS : ∀ x ∈ T, x ∈ S ∧ x ≠ p ∧ x ≠ q) :
    touchingCell k i j S p q ∈ foamCells k n (region i j S)
      (seamWord i j (S ∆ {q}) p ++ seamWord i j S q)
      (seamWord i j (S ∆ {p}) q ++ seamWord i j S p) ∧
    touchingCellInv k i j S p q ∈ foamCells k n (region i j S)
      (seamWord i j (S ∆ {p}) q ++ seamWord i j S p)
      (seamWord i j (S ∆ {q}) p ++ seamWord i j S q) := by
  obtain ⟨L, a, c, R, hU⟩ := exists_touching (S := S) hip hpq hq ht
  obtain ⟨h₁, h₂, h₃⟩ := hU S fun _ _ _ => Iff.rfl
  obtain ⟨i₁, i₂, i₃⟩ := hU (S ∆ {p}) fun x hx hx' => mem_toggle_iff hx
  obtain ⟨j₁, j₂, j₃⟩ := hU (S ∆ {q}) fun x hx hx' => mem_toggle_iff hx'
  have hn := touching_le hj hip hpq hq ht hT hTS h₁ h₃
  have eh := touching_cuts hip hpq hq h₁ h₂ h₃
  have ei := touching_cuts hip hpq hq i₁ i₂ i₃
  have ej := touching_cuts hip hpq hq j₁ j₂ j₃
  have hne := hpq.ne
  have hne' := hpq.ne'
  have m₁ := pieceCell_assoc_mem (k := k) (n := n) L a (q - p) c R
  have m₂ := pieceCell_coassoc_mem (k := k) (n := n) L a (q - p) c R
  have m₃ := mergeAssoc_mem (k := k) (n := n) L a (q - p) c R hn
  have m₄ := mergeCoassoc_mem (k := k) (n := n) L a (q - p) c R hn
  have m₅ := squareToN_mem (k := k) (n := n) L c a (q - p) R (by omega)
  have m₆ := squareToI_mem (k := k) (n := n) L c a (q - p) R (by omega)
  have m₇ := crossingUp_mem (k := k) (L := L) (R := R) hn
  have m₈ := crossingDown_mem (k := k) (L := L) (R := R) hn
  simp only [splitLeft, splitRight, mergeLeft, mergeRight, squareI, squareN,
    Nat.add_comm c (q - p)] at m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈
  rw [region_touching hip hpq hq h₁ h₂ h₃]
  by_cases hp : p ∈ S <;> by_cases hq' : q ∈ S <;>
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, hp, hq', hne, hne', not_true_eq_false,
      not_false_eq_true, and_true, and_false, or_true, or_false, and_self, if_true, if_false,
      or_self] at eh ei ej ⊢ <;>
    simp only [seamWord, seamVertex, touchingCell, touchingCellInv, eh, ei, ej,
      Finset.mem_symmDiff, Finset.mem_singleton, hp, hq', hne, hne', not_true_eq_false,
      not_false_eq_true, and_true, or_false, and_self, if_true, if_false, or_self, Vertex.word]
  · exact ⟨m₃, m₄⟩
  · exact ⟨m₈, m₇⟩
  · exact ⟨m₅, m₆⟩
  · exact ⟨m₁, m₂⟩

end Touching

section Free

/-- Two cuts that do not touch have two facets or more between them. -/
theorem exists_facets_of_not_touch (ht : ¬ Touch S p q) :
    ∃ b M d, facets S p q = b :: (M ++ [d]) := by
  obtain ⟨x, hx, hpx, hxq⟩ : ∃ x ∈ S, p < x ∧ x < q := by simpa [Touch] using ht
  obtain ⟨A, a, h₁⟩ := exists_facets_eq_append (S := S) hpx
  obtain ⟨A', a', h₂⟩ := exists_facets_eq_append (S := S) hxq
  rw [facets_append hpx.le hxq.le hx, h₁, h₂]
  cases A with
  | nil => exact ⟨a, A', a', by simp⟩
  | cons y A => exact ⟨y, A ++ a :: A', a', by simp⟩

/-- The facets around two cuts that do not touch do not change when these are opened or closed. -/
theorem exists_free (hip : i < p) (hpq : p < q) (hq : q < j) (ht : ¬ Touch S p q) :
    ∃ L a b M d c R, ∀ T : Finset ℕ, (∀ x, x ≠ p → x ≠ q → (x ∈ T ↔ x ∈ S)) →
      facets T i p = L ++ [a] ∧ facets T p q = b :: (M ++ [d]) ∧ facets T q j = c :: R := by
  obtain ⟨L, a, h₁⟩ := exists_facets_eq_append (S := S) hip
  obtain ⟨c, R, h₃⟩ := exists_facets_eq_cons (S := S) hq
  obtain ⟨b, M, d, h₂⟩ := exists_facets_of_not_touch ht
  refine ⟨L, a, b, M, d, c, R, fun T hT => ⟨?_, ?_, ?_⟩⟩
  · rw [← h₁]
    exact facets_congr fun x _ hx => hT x (by omega) (by omega)
  · rw [← h₂]
    exact facets_congr fun x hx hx' => hT x (by omega) (by omega)
  · rw [← h₃]
    exact facets_congr fun x hx _ => hT x (by omega) (by omega)

/-- The vertex at a cut between given facets. -/
def vertexOf (T : Finset ℕ) (p a b : ℕ) : Vertex := if p ∈ T then .merge a b else .split a b

/-- The edges that come in at a vertex. -/
theorem vertexOf_input : (vertexOf T p a b).input = if p ∈ T then [a, b] else [a + b] := by
  unfold vertexOf
  split_ifs <;> rfl

/-- The edges that go out at a vertex. -/
theorem vertexOf_output : (vertexOf T p a b).output = if p ∈ T then [a + b] else [a, b] := by
  unfold vertexOf
  split_ifs <;> rfl

/-- The outgoing edges of a vertex come in on the other side of the seam. -/
theorem vertexOf_output_eq (h : p ∈ S ↔ p ∉ T) :
    (vertexOf T p a b).output = (vertexOf S p a b).input := by
  rw [vertexOf_output, vertexOf_input]
  by_cases hp : p ∈ T <;> simp [hp, h]

theorem vertexOf_congr (h : p ∈ S ↔ p ∈ T) : vertexOf S p a b = vertexOf T p a b := by
  simp only [vertexOf, h]

theorem vertexOf_weakFits (h : a + b ≤ n) : (vertexOf T p a b).WeakFits n := by
  unfold vertexOf
  split_ifs
  · exact h
  · trivial

/-- The foam at a maximum of a seam closes the two vertices of the seam. -/
theorem isClosingPiece_vertexOf (h : p ∈ S ↔ p ∉ T) :
    IsClosingPiece (if p ∈ T then .unzip a b else .cap a b) (vertexOf S p a b)
      (vertexOf T p a b) := by
  by_cases hp : p ∈ T
  · simpa [vertexOf, hp, h] using isClosingPiece_unzip a b
  · simpa [vertexOf, hp, h] using isClosingPiece_cap a b

/-- The facets around two cuts that do not touch. -/
theorem free_cuts (hip : i < p) (hpq : p < q) (hq : q < j) (h₁ : facets T i p = L ++ [a])
    (h₂ : facets T p q = b :: (M ++ [d])) (h₃ : facets T q j = c :: R) :
    (beforeCut i T p = L ∧ leftOfCut i T p = a ∧ rightOfCut j T p = b ∧
      afterCut j T p = M ++ (vertexOf T q d c).input ++ R) ∧
    (beforeCut i T q = L ++ (vertexOf T p a b).input ++ M ∧ leftOfCut i T q = d ∧
      rightOfCut j T q = c ∧ afterCut j T q = R) ∧
    region i j T = some (eraseZeros (L ++ (vertexOf T p a b).input ++ M ++
      (vertexOf T q d c).input ++ R)) := by
  have e₁ := facets_join hpq.le hq.le (L := b :: M) h₂ h₃
  have e₂ := facets_join hip.le hpq.le h₁ h₂
  have e₃ : facets T p j = b :: (M ++ (vertexOf T q d c).input ++ R) := by
    rw [e₁, vertexOf_input]
    split_ifs <;> simp
  have e₄ := facets_join hip.le (hpq.le.trans hq.le) h₁ e₃
  have e₅ : facets T i q = L ++ (vertexOf T p a b).input ++ M ++ [d] := by
    rw [e₂, vertexOf_input]
    split_ifs <;> simp
  have e₆ : facets T i j = L ++ (vertexOf T p a b).input ++ M ++ (vertexOf T q d c).input ++ R := by
    rw [e₄, vertexOf_input (p := p)]
    split_ifs <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [beforeCut, h₁]
  · simp [leftOfCut, h₁]
  · simp [rightOfCut, e₃]
  · simp [afterCut, e₃]
  · simp [beforeCut, e₅]
  · simp [leftOfCut, e₅]
  · simp [rightOfCut, h₃]
  · simp [afterCut, h₃]
  · rw [region, ← e₆, eraseZeros_eq_self zero_notMem_facets]

/-- The crossing of two free seams turned by a quarter around the right one. -/
theorem isSquareMate_free_right (hip : i < p) (hpq : p < q) (hq : q < j) (ht : ¬ Touch S p q)
    (hp' : leftOfCut i S p + rightOfCut j S p ≤ n) (hq' : leftOfCut i S q + rightOfCut j S q ≤ n) :
    IsSquareMate k n (region i j S) (seamWord i j (S ∆ {q} ∆ {p}) q) (seamWord i j S q)
      (seamWord i j (S ∆ {q}) p) (seamWord i j S p) (capCell i j S q k) (capCell i j (S ∆ {p}) q k)
      (freeCellInv k i j (S ∆ {q}) p q) (freeCell k i j S p q) := by
  obtain ⟨L, a, b, M, d, c, R, hT⟩ := exists_free (S := S) hip hpq hq ht
  have hne := hpq.ne
  have hne' := hpq.ne'
  obtain ⟨h₁, h₂, h₃⟩ := hT S fun _ _ _ => Iff.rfl
  obtain ⟨i₁, i₂, i₃⟩ := hT (S ∆ {p}) fun x hx hx' => mem_toggle_iff hx
  obtain ⟨j₁, j₂, j₃⟩ := hT (S ∆ {q}) fun x hx hx' => mem_toggle_iff hx'
  obtain ⟨l₁, l₂, l₃⟩ := hT (S ∆ {q} ∆ {p}) fun x hx hx' =>
    (mem_toggle_iff hx).trans (mem_toggle_iff hx')
  have eh := free_cuts hip hpq hq h₁ h₂ h₃
  have ei := free_cuts hip hpq hq i₁ i₂ i₃
  have ej := free_cuts hip hpq hq j₁ j₂ j₃
  have el := free_cuts hip hpq hq l₁ l₂ l₃
  have hv : ∀ T x, seamVertex i j T x = vertexOf T x (leftOfCut i T x) (rightOfCut j T x) :=
    fun _ _ => rfl
  have hM : eraseZeros M = M := eraseZeros_eq_self fun h => zero_notMem_facets (S := S) (i := p)
    (j := q) (by simp [h₂, h])
  have key := isSquareMate_interchange_left (k := k) (n := n)
    (isClosingPiece_vertexOf (S := S ∆ {q}) (T := S) (p := q) (a := d) (b := c)
      mem_toggle_self) L M R (u := vertexOf S p a b)
    (vertexOf_weakFits (by simpa [eh] using hp')) (vertexOf_weakFits (by simpa [eh] using hq'))
    (vertexOf_weakFits (by simpa [eh] using hq'))
  have w₁ : (vertexOf (S ∆ {q} ∆ {p}) p a b).input = (vertexOf S p a b).output :=
    (vertexOf_output_eq (by simp [Finset.mem_symmDiff, hne])).symm
  have w₂ : (vertexOf (S ∆ {p}) p a b).input = (vertexOf S p a b).output :=
    (vertexOf_output_eq mem_toggle_self).symm
  have w₃ : vertexOf (S ∆ {q} ∆ {p}) q d c = vertexOf (S ∆ {q}) q d c :=
    vertexOf_congr (mem_toggle_iff hne')
  have w₄ : vertexOf (S ∆ {q}) p a b = vertexOf S p a b := vertexOf_congr (mem_toggle_iff hne)
  have w₅ : (q ∈ S ∆ {p}) = (q ∈ S) := propext (mem_toggle_iff hne')
  simp only [seamWord, hv, capCell, freeCell, freeCellInv, eh, ei, ej, el, h₂, j₂]
  rw [hM] at key
  simpa [w₁, w₂, w₃, w₄, w₅] using key

/-- The crossing of two free seams turned by a quarter around the left one. -/
theorem isSquareMate_free_left (hip : i < p) (hpq : p < q) (hq : q < j) (ht : ¬ Touch S p q)
    (hp' : leftOfCut i S p + rightOfCut j S p ≤ n) (hq' : leftOfCut i S q + rightOfCut j S q ≤ n) :
    IsSquareMate k n (region i j S) (seamWord i j (S ∆ {p} ∆ {q}) p) (seamWord i j S p)
      (seamWord i j (S ∆ {p}) q) (seamWord i j S q) (capCell i j S p k) (capCell i j (S ∆ {q}) p k)
      (freeCell k i j (S ∆ {p}) p q) (freeCellInv k i j S p q) := by
  obtain ⟨L, a, b, M, d, c, R, hT⟩ := exists_free (S := S) hip hpq hq ht
  have hne := hpq.ne
  have hne' := hpq.ne'
  obtain ⟨h₁, h₂, h₃⟩ := hT S fun _ _ _ => Iff.rfl
  obtain ⟨i₁, i₂, i₃⟩ := hT (S ∆ {p}) fun x hx hx' => mem_toggle_iff hx
  obtain ⟨j₁, j₂, j₃⟩ := hT (S ∆ {q}) fun x hx hx' => mem_toggle_iff hx'
  obtain ⟨l₁, l₂, l₃⟩ := hT (S ∆ {p} ∆ {q}) fun x hx hx' =>
    (mem_toggle_iff hx').trans (mem_toggle_iff hx)
  have eh := free_cuts hip hpq hq h₁ h₂ h₃
  have ei := free_cuts hip hpq hq i₁ i₂ i₃
  have ej := free_cuts hip hpq hq j₁ j₂ j₃
  have el := free_cuts hip hpq hq l₁ l₂ l₃
  have hv : ∀ T x, seamVertex i j T x = vertexOf T x (leftOfCut i T x) (rightOfCut j T x) :=
    fun _ _ => rfl
  have hM : eraseZeros M = M := eraseZeros_eq_self fun h => zero_notMem_facets (S := S) (i := p)
    (j := q) (by simp [h₂, h])
  have key := isSquareMate_interchange_right (k := k) (n := n)
    (isClosingPiece_vertexOf (S := S ∆ {p}) (T := S) (p := p) (a := a) (b := b)
      mem_toggle_self) L M R (u := vertexOf S q d c)
    (vertexOf_weakFits (by simpa [eh] using hq')) (vertexOf_weakFits (by simpa [eh] using hp'))
    (vertexOf_weakFits (by simpa [eh] using hp'))
  have w₁ : (vertexOf (S ∆ {p} ∆ {q}) q d c).input = (vertexOf S q d c).output :=
    (vertexOf_output_eq (by simp [Finset.mem_symmDiff, hne'])).symm
  have w₂ : (vertexOf (S ∆ {q}) q d c).input = (vertexOf S q d c).output :=
    (vertexOf_output_eq mem_toggle_self).symm
  have w₃ : vertexOf (S ∆ {p} ∆ {q}) p a b = vertexOf (S ∆ {p}) p a b :=
    vertexOf_congr (mem_toggle_iff hne)
  have w₄ : vertexOf (S ∆ {p}) q d c = vertexOf S q d c := vertexOf_congr (mem_toggle_iff hne')
  have w₅ : (p ∈ S ∆ {q}) = (p ∈ S) := propext (mem_toggle_iff hne)
  have w₆ : (vertexOf (S ∆ {p}) p a b).input = (vertexOf S p a b).output :=
    (vertexOf_output_eq mem_toggle_self).symm
  simp only [seamWord, hv, capCell, freeCell, freeCellInv, eh, ei, ej, el, h₂, i₂]
  rw [hM] at key
  simpa [w₁, w₂, w₃, w₄, w₅, w₆] using key

/-- The crossing of two free seams goes between the two orders of the seams. -/
theorem freeCell_mem (hip : i < p) (hpq : p < q) (hq : q < j) (ht : ¬ Touch S p q)
    (hp' : leftOfCut i S p + rightOfCut j S p ≤ n) (hq' : leftOfCut i S q + rightOfCut j S q ≤ n) :
    (freeCell k i j S p q ∈ foamCells k n (region i j S)
      (seamWord i j (S ∆ {q}) p ++ seamWord i j S q)
      (seamWord i j (S ∆ {p}) q ++ seamWord i j S p) ∧
    freeCellInv k i j S p q ∈ foamCells k n (region i j S)
      (seamWord i j (S ∆ {p}) q ++ seamWord i j S p)
      (seamWord i j (S ∆ {q}) p ++ seamWord i j S q)) ∧
    FoamEq k n (region i j S) (seamWord i j (S ∆ {q}) p ++ seamWord i j S q)
      (seamWord i j (S ∆ {q}) p ++ seamWord i j S q)
      (freeCell k i j S p q * freeCellInv k i j S p q) 1 ∧
    FoamEq k n (region i j S) (seamWord i j (S ∆ {p}) q ++ seamWord i j S p)
      (seamWord i j (S ∆ {p}) q ++ seamWord i j S p)
      (freeCellInv k i j S p q * freeCell k i j S p q) 1 := by
  obtain ⟨L, a, b, M, d, c, R, hT⟩ := exists_free (S := S) hip hpq hq ht
  obtain ⟨h₁, h₂, h₃⟩ := hT S fun _ _ _ => Iff.rfl
  obtain ⟨i₁, i₂, i₃⟩ := hT (S ∆ {p}) fun x hx hx' => mem_toggle_iff hx
  obtain ⟨j₁, j₂, j₃⟩ := hT (S ∆ {q}) fun x hx hx' => mem_toggle_iff hx'
  have eh := free_cuts hip hpq hq h₁ h₂ h₃
  have ei := free_cuts hip hpq hq i₁ i₂ i₃
  have ej := free_cuts hip hpq hq j₁ j₂ j₃
  have hv : ∀ T x, seamVertex i j T x = vertexOf T x (leftOfCut i T x) (rightOfCut j T x) :=
    fun _ _ => rfl
  have hM : eraseZeros M = M := eraseZeros_eq_self fun h => zero_notMem_facets (S := S) (i := p)
    (j := q) (by simp [h₂, h])
  have hu : (vertexOf S p a b).WeakFits n := vertexOf_weakFits (by simpa [eh] using hp')
  have hw : (vertexOf S q d c).WeakFits n := vertexOf_weakFits (by simpa [eh] using hq')
  have m₁ := pieceCell_interchange_mem (k := k) (n := n) L (vertexOf S p a b) M (vertexOf S q d c) R
    hu hw
  have m₂ := pieceCell_interchange_mul (k := k) (n := n) L (vertexOf S p a b) M (vertexOf S q d c) R
    hu hw
  have w₁ : (vertexOf (S ∆ {p}) p a b).input = (vertexOf S p a b).output :=
    (vertexOf_output_eq mem_toggle_self).symm
  have w₂ : vertexOf (S ∆ {q}) p a b = vertexOf S p a b :=
    vertexOf_congr (mem_toggle_iff hpq.ne)
  have w₃ : vertexOf (S ∆ {p}) q d c = vertexOf S q d c := vertexOf_congr (mem_toggle_iff hpq.ne')
  rw [hM] at m₁ m₂
  simp only [seamWord, hv, freeCell, freeCellInv, eh, ei, ej, h₂, w₁, w₂, w₃, List.tail_cons,
    List.dropLast_concat]
  exact ⟨m₁, m₂⟩

end Free

/-- Whether two cuts touch does not depend on the cuts themselves. -/
theorem touch_congr (h : ∀ x, p < x → x < q → (x ∈ S ↔ x ∈ T)) : Touch S p q ↔ Touch T p q :=
  ⟨fun hS x hx hx' => hS x ((h x hx'.1 hx'.2).2 hx) hx',
    fun hT x hx hx' => hT x ((h x hx'.1 hx'.2).1 hx) hx'⟩

section Crossing

variable (hj : j ≤ N) (hc : i < c ∧ c < j) (hd : i < d ∧ d < j) (hcd : c ≠ d)
  (hn : IsThin N n (S \ {c, d}))

include hj hc hd hcd hn

/-- A crossing goes between the two orders of the seams. -/
theorem crossingCell_mem :
    crossingCell k i j S c d ∈ foamCells k n (region i j S)
      (seamWord i j (S ∆ {d}) c ++ seamWord i j S d)
      (seamWord i j (S ∆ {c}) d ++ seamWord i j S c) := by
  have hT : ∀ x ∈ S \ {c, d}, x ∈ S ∧ x ≠ c ∧ x ≠ d := by simp
  have h₁ := leftOfCut_add_rightOfCut_le (S := S) hj hc.1 hc.2 hn (by simp) fun x hx => (hT x hx).1
  have h₂ := leftOfCut_add_rightOfCut_le (S := S) hj hd.1 hd.2 hn (by simp) fun x hx => (hT x hx).1
  rw [crossingCell]
  split_ifs with hlt ht ht
  · exact (touchingCell_mem hj hc.1 hlt hd.2 ht hn hT).1
  · exact (freeCell_mem hc.1 hlt hd.2 ht h₁ h₂).1.1
  · exact (touchingCell_mem hj hd.1 (by omega) hc.2 ht hn fun x hx => by
      simpa [and_comm] using hT x hx).2
  · exact (freeCell_mem hd.1 (by omega) hc.2 ht h₂ h₁).1.2

/-- **A crossing turned by a quarter is a crossing.** -/
theorem isSquareMate_crossingCell :
    IsSquareMate k n (region i j S) (seamWord i j (S ∆ {c} ∆ {d}) c) (seamWord i j S c)
      (seamWord i j (S ∆ {c}) d) (seamWord i j S d) (capCell i j S c k) (capCell i j (S ∆ {d}) c k)
      (crossingCell k i j (S ∆ {c}) c d) (crossingCell k i j S d c) := by
  have hT : ∀ x ∈ S \ {c, d}, x ∈ S ∧ x ≠ c ∧ x ≠ d := by simp
  have h₁ := leftOfCut_add_rightOfCut_le (S := S) hj hc.1 hc.2 hn (by simp) fun x hx => (hT x hx).1
  have h₂ := leftOfCut_add_rightOfCut_le (S := S) hj hd.1 hd.2 hn (by simp) fun x hx => (hT x hx).1
  have ht : Touch (S ∆ {c}) c d ↔ Touch S c d := touch_congr fun x hx _ => mem_toggle_iff hx.ne'
  have ht' : Touch (S ∆ {c}) d c ↔ Touch S d c := touch_congr fun x _ hx => mem_toggle_iff hx.ne
  rcases hcd.lt_or_gt with hlt | hlt
  · simp only [crossingCell, hlt, if_true, hlt.not_gt, if_false, ht]
    split_ifs with ht
    · exact isSquareMate_touching_left hj hc.1 hlt hd.2 ht hn hT
    · exact isSquareMate_free_left hc.1 hlt hd.2 ht h₁ h₂
  · simp only [crossingCell, hlt, if_true, hlt.not_gt, if_false, ht']
    split_ifs with ht
    · exact isSquareMate_touching_right hj hd.1 hlt hc.2 ht hn fun x hx => by
        simpa [and_comm] using hT x hx
    · exact isSquareMate_free_right hd.1 hlt hc.2 ht h₂ h₁

/-- **Two crossings of free seams cancel.** -/
theorem crossingCell_mul_crossingCell {m : ℕ} (hm : m ∈ S)
    (h : c < m ∧ m < d ∨ d < m ∧ m < c) :
    FoamEq k n (region i j S) (seamWord i j (S ∆ {d}) c ++ seamWord i j S d)
      (seamWord i j (S ∆ {d}) c ++ seamWord i j S d)
      (crossingCell k i j S c d * crossingCell k i j S d c) 1 := by
  have hT : ∀ x ∈ S \ {c, d}, x ∈ S ∧ x ≠ c ∧ x ≠ d := by simp
  have h₁ := leftOfCut_add_rightOfCut_le (S := S) hj hc.1 hc.2 hn (by simp) fun x hx => (hT x hx).1
  have h₂ := leftOfCut_add_rightOfCut_le (S := S) hj hd.1 hd.2 hn (by simp) fun x hx => (hT x hx).1
  rcases hcd.lt_or_gt with hlt | hlt
  · have ht : ¬ Touch S c d := fun ht => ht m hm (by omega)
    simp only [crossingCell, hlt, if_true, hlt.not_gt, if_false, ht]
    exact (freeCell_mem hc.1 hlt hd.2 ht h₁ h₂).2.1
  · have ht : ¬ Touch S d c := fun ht => ht m hm (by omega)
    simp only [crossingCell, hlt, if_true, hlt.not_gt, if_false, ht]
    exact (freeCell_mem hd.1 hlt hc.2 ht h₂ h₁).2.2

end Crossing

end FoamCat.SpaceFoam
