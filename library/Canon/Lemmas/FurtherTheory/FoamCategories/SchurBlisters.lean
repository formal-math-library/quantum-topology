/-
Blisters with Schur functions on their edges.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Decorations
import Canon.Lemmas.FoamCategories.Foamation.BubbleFoams

/-!
# Blisters with Schur functions on their edges

The Schur function of a partition with the rows `α 0 ≥ … ≥ α (r - 1)` is described by its exponents
`α i + r - 1 - i`, a strictly decreasing list. Over every commutative ring a blister with Schur
functions on its two edges is zero when they share an exponent, and otherwise, up to a sign, the
Schur function with the exponents of both.

* `FurtherTheory.schurSheet`: a facet with the Schur function of given exponents.
* `FurtherTheory.schurSheet_cons`: the blister relation removes the largest exponent.
* `FurtherTheory.dotBlister_insert`: an edge of label `1` with dots inserts an exponent.
* `FurtherTheory.schurBlister_merge`: the blister of two Schur functions.
-/

universe u

open PresentedBicategory

namespace FurtherTheory

open FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A column of length `0` at the end does not change a Schur function. -/
theorem columnSchur_castSucc (a : ℕ) {w : ℕ} (c : Fin (w + 1) → ℕ) (h : c (Fin.last w) = 0) :
    columnSchur k a c = columnSchur k a fun i => c i.castSucc := by
  rw [columnSchur, Matrix.det_succ_row _ (Fin.last w), Finset.sum_eq_single (Fin.last w)]
  · simp [h, elemSymm, columnSchur, Matrix.submatrix, ← two_mul]
  · intro j _ hj
    have : (j : ℕ) < w := Fin.val_lt_last hj
    simp only [Matrix.of_apply, h, elemSymm]
    rw [if_neg (by simp; omega), dif_neg (by simp; omega)]
    simp
  · simp

/-- A Schur function may be written with more columns than the partition has. -/
theorem columnSchur_colLengths (a : ℕ) {r v w : ℕ} (α : Fin r → ℕ) (hvw : v ≤ w)
    (h : ∀ i, α i ≤ v) :
    columnSchur k a (colLengths α w) = columnSchur k a (colLengths α v) := by
  induction w, hvw using Nat.le_induction with
  | base => rfl
  | succ w hw ih =>
    rw [columnSchur_castSucc, ← ih]
    · rfl
    · simp only [colLengths, Fin.val_last, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => not_lt.2 ((h i).trans hw)

/-- The number of columns of a Schur function is arbitrary, if it is large enough. -/
theorem columnSchur_colLengths_congr (a : ℕ) {r v w : ℕ} {α : Fin r → ℕ} (hv : ∀ i, α i ≤ v)
    (hw : ∀ i, α i ≤ w) :
    columnSchur k a (colLengths α v) = columnSchur k a (colLengths α w) :=
  (columnSchur_colLengths a α (le_max_left v w) hv).symm.trans
    (columnSchur_colLengths a α (le_max_right v w) hw)

/-- The entries of a strictly decreasing list fall by at least `1` at each step. -/
theorem getElem_add_le_of_pairwise {l : List ℕ} (h : l.Pairwise (· > ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : l[j] + (j - i) ≤ l[i] := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := List.pairwise_iff_getElem.1 h j (j + 1) (by omega) hj (by omega)
    omega

/-- The first entry of a strictly decreasing list is at least the number of the others. -/
theorem length_le_of_pairwise {m : ℕ} {l : List ℕ} (h : (m :: l).Pairwise (· > ·)) :
    l.length ≤ m := by
  have := getElem_add_le_of_pairwise h (Nat.zero_le l.length) (by simp)
  simp only [List.getElem_cons_zero] at this
  omega

/-- The partition with the exponents `l`, a strictly decreasing list. -/
def expPart (l : List ℕ) (i : Fin l.length) : ℕ := l[i] - (l.length - 1 - i)

/-- A strictly decreasing list has the exponents of a partition. -/
theorem expPart_antitone {l : List ℕ} (h : l.Pairwise (· > ·)) : Antitone (expPart l) := by
  intro i j hij
  have := getElem_add_le_of_pairwise h hij j.2
  simp only [expPart, Fin.getElem_fin]
  omega

/-- The parts are bounded by the first exponent. -/
theorem expPart_le {l : List ℕ} (h : l.Pairwise (· > ·)) (i : Fin l.length) :
    expPart l i ≤ l.headD 0 := by
  cases l with
  | nil => exact i.elim0
  | cons m l =>
    refine (expPart_antitone h (Fin.zero_le i)).trans ?_
    simp [expPart]

/-- A facet decorated by the Schur function with the exponents `l`. -/
noncomputable def schurSheet (k : Type u) [CommRing k] (L l R : List ℕ) : FoamCell k :=
  facetDecor k L l.length R (columnSchur k l.length (colLengths (expPart l) (l.headD 0)))

/-- A facet decorated by a Schur function is a foam. -/
theorem schurSheet_mem (L l R : List ℕ) :
    schurSheet k L l R ∈ foamCells k n (some (eraseZeros (L ++ [l.length] ++ R))) [] [] :=
  facetDecor_mem L l.length R _

/-- **The blister relation** removes the largest exponent. -/
theorem schurSheet_cons {m : ℕ} {l : List ℕ} (h : (m :: l).Pairwise (· > ·)) (L R : List ℕ)
    (hn : l.length + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [l.length + 1] ++ R))) [] [] (schurSheet k L (m :: l) R)
      (blisterFoam L l.length 1 R
        (pieceCell k (L ++ [l.length]) (.dot 1 0) R ^ m * schurSheet k L l (1 :: R))) := by
  refine FoamEq.of_rel_sub ?_ (schurSheet_mem L (m :: l) R) (blisterFoam_mem hn (mul_mem_cells
    (pow_mem_cells (by simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [l.length]) 1 0 R) _)
    (by simpa using schurSheet_mem (k := k) (n := n) L l (1 :: R))))
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inr (.inl (.inr (.inl
    ⟨L, l.length, R, expPart (m :: l), expPart_antitone h, rfl, rfl, rfl, ?_⟩)))))
  have h0 : expPart (m :: l) 0 = m - l.length := by simp [expPart]
  have hm := length_le_of_pairwise h
  have ht : Fin.tail (expPart (m :: l)) = expPart l := by
    funext i
    simp only [Fin.tail, expPart, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
      List.length_cons]
    omega
  have e₁ : columnSchur k (l.length + 1) (colLengths (expPart (m :: l)) (expPart (m :: l) 0)) =
      columnSchur k (l.length + 1) (colLengths (expPart (m :: l)) m) :=
    columnSchur_colLengths_congr _ (fun i => expPart_antitone h (Fin.zero_le i)) (expPart_le h)
  have e₂ : columnSchur k l.length (colLengths (Fin.tail (expPart (m :: l)))
      (expPart (m :: l) 0)) = columnSchur k l.length (colLengths (expPart l) (l.headD 0)) := by
    rw [ht]
    exact columnSchur_colLengths_congr _ (fun i => ht ▸ expPart_antitone h (Fin.zero_le i.succ))
      (expPart_le h.of_cons)
  rw [e₁, e₂, show l.length + expPart (m :: l) 0 = m by omega]
  simp [blisterFoam, placed, facetDecor_X_pow, schurSheet]

/-- Stacks of dots pass a split to their right. -/
theorem dotStack_past_split_right (L : List ℕ) (c a b : ℕ) (R : List ℕ) (l : List (Fin c))
    (d : Fin c → ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [c] ++ [a + b] ++ R))) (splitWord (L ++ [c]) a b)
      (splitWord (L ++ [c]) a b)
      (whisk k (splitWord (L ++ [c]) a b) []
        (l.map fun j => pieceCell k L (.dot c j) ((a + b) :: R) ^ d j).prod)
      (whisk k [] (splitWord (L ++ [c]) a b)
        (l.map fun j => pieceCell k L (.dot c j) (a :: b :: R) ^ d j).prod) := by
  have hd : ∀ j, pieceCell k L (.dot c j) ((a + b) :: R) ∈
      foamCells k n (some (eraseZeros ((L ++ [c]) ++ [a + b] ++ R))) [] [] := fun j => by
    simpa using pieceCell_dot_mem (k := k) (n := n) L c j ((a + b) :: R)
  induction l with
  | nil => simpa using FoamEq.refl (1 : FoamCell k)
  | cons j l ih =>
    have hl : (l.map fun j => pieceCell k L (.dot c j) ((a + b) :: R) ^ d j).prod ∈
        foamCells k n (some (eraseZeros ((L ++ [c]) ++ [a + b] ++ R))) [] [] := by
      simpa using dotStack_mem (k := k) (n := n) L c ((a + b) :: R) l d
    simp only [List.map_cons, List.prod_cons, map_mul]
    exact FoamEq.mul (pow_past_split (hd j)
      (by simpa using dot_past_splitWord_right (k := k) (n := n) L a b [] c j R) _)
      (whisk_mem _ _ (pow_mem_cells (hd j) _) rfl (by simp) (by simp)) ih
      (whisk_mem _ _ hl rfl (by simp) (by simp))

/-- A decoration passes a split to its right. -/
theorem facetDecor_past_split_right (L : List ℕ) (c a b : ℕ) (R : List ℕ)
    (P : MvPolynomial (Fin c) k) :
    FoamEq k n (some (eraseZeros (L ++ [c] ++ [a + b] ++ R))) (splitWord (L ++ [c]) a b)
      (splitWord (L ++ [c]) a b)
      (whisk k (splitWord (L ++ [c]) a b) [] (facetDecor k L c ((a + b) :: R) P))
      (whisk k [] (splitWord (L ++ [c]) a b) (facetDecor k L c (a :: b :: R) P)) := by
  simp only [facetDecor, map_sum, map_smul]
  exact FoamEq.sum _ fun d _ => (dotStack_past_split_right L c a b R _ d).smul _

/-- Two thin edges are split off a facet one after the other: they form a blister on a `2`-facet
beside the rest. -/
theorem blister_blister (L : List ℕ) (q : ℕ) (R : List ℕ) (P : MvPolynomial (Fin q) k)
    (h : q + 2 ≤ n) (i j : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [q + 2] ++ R))) [] []
      (blisterFoam L (q + 1) 1 R
        (blisterFoam L q 1 (1 :: R)
          (pieceCell k (L ++ [q]) (.dot 1 0) (1 :: R) ^ i * facetDecor k L q (1 :: 1 :: R) P) *
            pieceCell k (L ++ [q + 1]) (.dot 1 0) R ^ j))
      (blisterFoam L q 2 R (blisterFoam (L ++ [q]) 1 1 R (thinPair (L ++ [q]) R k i j) *
        facetDecor k L q (2 :: R) P)) := by
  let back : FoamCell k := pieceCell k (L ++ [q]) (.dot 1 0) (1 :: R)
  let front : FoamCell k := pieceCell k (L ++ [q, 1]) (.dot 1 0) R
  let thin : FoamCell k := pieceCell k (L ++ [q + 1]) (.dot 1 0) R
  let X : FoamCell k := facetDecor k L q (1 :: 1 :: R) P
  have hb : back ∈ foamCells k n (some (eraseZeros (L ++ [q, 1] ++ 1 :: R))) [] [] := by
    simpa [back] using pieceCell_dot_mem (k := k) (n := n) (L ++ [q]) 1 0 (1 :: R)
  have hf : front ∈ foamCells k n (some (eraseZeros (L ++ [q, 1] ++ 1 :: R))) [] [] := by
    simpa [front] using pieceCell_dot_mem (k := k) (n := n) (L ++ [q, 1]) 1 0 R
  have hX : X ∈ foamCells k n (some (eraseZeros (L ++ [q, 1] ++ 1 :: R))) [] [] := by
    simpa [X] using facetDecor_mem (k := k) (n := n) L q (1 :: 1 :: R) P
  have ht : thin ∈ foamCells k n (some (eraseZeros (L ++ [q + 1] ++ 1 :: R))) [] [] := by
    simpa [thin] using pieceCell_dot_mem (k := k) (n := n) (L ++ [q + 1]) 1 0 R
  have hX₂ : facetDecor k L q (2 :: R) P ∈
      foamCells k n (some (eraseZeros (L ++ [q] ++ [1 + 1] ++ R))) [] [] := by
    simpa using facetDecor_mem (k := k) (n := n) L q (2 :: R) P
  have hbX := mul_mem_cells (pow_mem_cells hb i) hX
  -- the outer dots join the inner decoration
  have e₁ := (blisterFoam_mul_out (by omega) hbX (pow_mem_cells ht j)
    (pow_past_split ht (dot_front_past_split L q 1 1 0 R) j)).symm
  have e₂ : FoamEq k n (some (eraseZeros (L ++ [q, 1] ++ 1 :: R))) [] []
      (back ^ i * X * front ^ j) (back ^ i * front ^ j * X) := by
    rw [mul_assoc, mul_assoc]
    exact FoamEq.mul_left (pow_mem_cells hb i) (FoamEq.comm_of_endo hX (pow_mem_cells hf j))
  have e₃ := FoamEq.blisterFoam (L := L) (R := R) (a := q + 1) (b := 1) h
    (by simpa using e₁.trans (FoamEq.blisterFoam (by omega) e₂))
  -- the two thin edges are regrouped
  have e₄ := blisterFoam_reassoc (L := L) (a := q) (b := 1) (c := 1) (R := R) (n := n)
    (by omega) (X := back ^ i * front ^ j * X)
    (by simpa using mul_mem_cells (mul_mem_cells (pow_mem_cells hb i) (pow_mem_cells hf j)) hX)
  -- the decoration of the rest leaves the inner blister
  have e₅ := blisterFoam_mul_out (L := L ++ [q]) (R := R) (a := 1) (b := 1) (n := n) (by omega)
    (thinPair_mem (L ++ [q]) R i j) hX₂ (facetDecor_past_split_right L q 1 1 R P)
  have e₆ := FoamEq.blisterFoam (L := L) (R := R) (a := q) (b := 1 + 1) (by omega)
    (by simpa using e₅)
  refine e₃.trans (e₄.trans ?_)
  simpa [thinPair, back, front, X] using e₆

/-- The blister with the dotted front edge `1` and a Schur function at the back. -/
noncomputable def dotBlister (k : Type u) [CommRing k] (L l R : List ℕ) (m : ℕ) : FoamCell k :=
  blisterFoam L l.length 1 R
    (pieceCell k (L ++ [l.length]) (.dot 1 0) R ^ m * schurSheet k L l (1 :: R))

/-- Nested blisters with the exponents `i`, `j`. -/
noncomputable def nestedBlister (k : Type u) [CommRing k] (L l R : List ℕ) (i j : ℕ) :
    FoamCell k :=
  blisterFoam L (l.length + 1) 1 R
    (dotBlister k L l (1 :: R) i * pieceCell k (L ++ [l.length + 1]) (.dot 1 0) R ^ j)

/-- Exchanging two exponents of a nested blister changes its sign, and equal ones give zero. -/
theorem nestedBlister_swap (L l R : List ℕ) (hn : l.length + 2 ≤ n) (i j : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [l.length + 2] ++ R))) [] [] (nestedBlister k L l R i j)
      (-nestedBlister k L l R j i) ∧
    FoamEq k n (some (eraseZeros (L ++ [l.length + 2] ++ R))) [] [] (nestedBlister k L l R i i)
      0 := by
  have key := blister_blister (k := k) L l.length R
    (columnSchur k l.length (colLengths (expPart l) (l.headD 0))) hn
  have hX : schurSheet k L l (2 :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [l.length] ++ [1 + 1] ++ R))) [] [] := by
    simpa using schurSheet_mem (k := k) (n := n) L l (2 :: R)
  constructor
  · refine (key i j).trans (FoamEq.trans ?_ ((key j i).symm.smul (-1 : k) |>.trans
      (.of_eq (by simp [nestedBlister, dotBlister, schurSheet]))))
    rw [← blisterFoam_smul]
    refine FoamEq.blisterFoam (by omega) ?_
    have e := (thinPair_swap (k := k) (L ++ [l.length]) R (n := n) (by omega) i j).mul_right hX
    simpa [schurSheet] using e
  · refine (key i i).trans ?_
    have e := (thinPair_diagonal (k := k) (L ++ [l.length]) R (n := n) (by omega) i).mul_right hX
    have e' := FoamEq.blisterFoam (L := L) (R := R) (a := l.length) (b := 2) hn (by simpa using e)
    simpa [blisterFoam_zero, schurSheet] using e'

/-- A blister over a Schur function is a nested blister. -/
theorem dotBlister_cons {M : ℕ} {l : List ℕ} (h : (M :: l).Pairwise (· > ·)) (L R : List ℕ)
    (hn : l.length + 2 ≤ n) (m : ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [l.length + 2] ++ R))) [] [] (dotBlister k L (M :: l) R m)
      (nestedBlister k L l R M m) := by
  have ht : pieceCell k (L ++ [l.length + 1]) (.dot 1 0) R ∈
      foamCells k n (some (eraseZeros (L ++ [l.length + 1, 1] ++ R))) [] [] := by
    simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [l.length + 1]) 1 0 R
  have hs : schurSheet k L (M :: l) (1 :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [l.length + 1, 1] ++ R))) [] [] := by
    simpa using schurSheet_mem (k := k) (n := n) L (M :: l) (1 :: R)
  have e : FoamEq k n (some (eraseZeros (L ++ [l.length + 1, 1] ++ R))) [] []
      (schurSheet k L (M :: l) (1 :: R)) (dotBlister k L l (1 :: R) M) := by
    simpa [dotBlister] using schurSheet_cons (k := k) (n := n) h L (1 :: R) (by omega)
  have e' := FoamEq.blisterFoam (L := L) (R := R) (a := l.length + 1) (b := 1) hn
    ((FoamEq.comm_of_endo (pow_mem_cells ht m) hs).trans (e.mul_right (pow_mem_cells ht m)))
  rw [dotBlister, nestedBlister]
  exact e'

/-- **A blister with `m` dots inserts the exponent `m`**, up to a sign, and is zero when it is
there already. -/
theorem dotBlister_insert (L : List ℕ) (m : ℕ) : ∀ {l : List ℕ}, l.Pairwise (· > ·) →
    ∀ R, l.length + 1 ≤ n →
    (m ∈ l → FoamEq k n (some (eraseZeros (L ++ [l.length + 1] ++ R))) [] []
      (dotBlister k L l R m) 0) ∧
    (m ∉ l → ∃ l' : List ℕ, l'.Pairwise (· > ·) ∧ l'.length = l.length + 1 ∧
      (∀ x, x ∈ l' ↔ x = m ∨ x ∈ l) ∧ ∃ ε : k, ε * ε = 1 ∧
        FoamEq k n (some (eraseZeros (L ++ [l.length + 1] ++ R))) [] []
          (dotBlister k L l R m) (ε • schurSheet k L l' R))
  | [], _, R, hn => ⟨by simp, fun _ => ⟨[m], by simp, rfl, by simp, 1, one_mul 1, by
      simpa [dotBlister] using (schurSheet_cons (k := k) (l := []) (by simp) L R hn).symm⟩⟩
  | M :: l, h, R, hn => by
    have hn' : l.length + 2 ≤ n := hn
    have hlt : ∀ x ∈ l, x < M := (List.pairwise_cons.1 h).1
    have e := dotBlister_cons (k := k) h L R hn' m
    obtain ⟨s, s₀⟩ := nestedBlister_swap (k := k) L l R hn' M m
    obtain ⟨ih₀, ih₁⟩ := dotBlister_insert L m h.of_cons (1 :: R) (by omega)
    have ht : pieceCell k (L ++ [l.length + 1]) (.dot 1 0) R ^ M ∈
        foamCells k n (some (eraseZeros (L ++ [l.length + 1, 1] ++ R))) [] [] :=
      pow_mem_cells (by
        simpa using pieceCell_dot_mem (k := k) (n := n) (L ++ [l.length + 1]) 1 0 R) M
    have nested {X : FoamCell k} (hX : FoamEq k n
        (some (eraseZeros (L ++ [l.length + 1] ++ 1 :: R))) [] [] (dotBlister k L l (1 :: R) m) X) :
        FoamEq k n (some (eraseZeros (L ++ [l.length + 2] ++ R))) [] [] (nestedBlister k L l R m M)
          (blisterFoam L (l.length + 1) 1 R
            (X * pieceCell k (L ++ [l.length + 1]) (.dot 1 0) R ^ M)) :=
      FoamEq.blisterFoam (L := L) (R := R) (a := l.length + 1) (b := 1) hn'
        ((by simpa using hX : FoamEq k n (some (eraseZeros (L ++ [l.length + 1, 1] ++ R))) [] [] _
          _).mul_right ht)
    rcases lt_trichotomy m M with hm | rfl | hm
    · refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have e₀ := nested (ih₀ ((List.mem_cons.1 h').resolve_left hm.ne))
        rw [zero_mul, blisterFoam_zero] at e₀
        exact e.trans (s.trans (by simpa using e₀.smul (-1 : k)))
      · obtain ⟨l', h₁, h₂, h₃, ε, hε, e₁⟩ := ih₁ fun h₀ => h' (List.mem_cons_of_mem _ h₀)
        have hp : (M :: l').Pairwise (· > ·) := List.pairwise_cons.2 ⟨fun x hx => by
          rcases (h₃ x).1 hx with rfl | hx
          exacts [hm, hlt x hx], h₁⟩
        refine ⟨M :: l', hp, by simp [h₂], fun x => ?_, -ε, by simp [hε],
          e.trans (s.trans ?_)⟩
        · rw [List.mem_cons, h₃, List.mem_cons]
          tauto
        · have hs : schurSheet k L l' (1 :: R) ∈
              foamCells k n (some (eraseZeros (L ++ [l.length + 1, 1] ++ R))) [] [] := by
            simpa [h₂] using schurSheet_mem (k := k) (n := n) L l' (1 :: R)
          have e₂ := schurSheet_cons (k := k) (n := n) hp L R (by omega)
          rw [h₂] at e₂
          have e₃ := FoamEq.blisterFoam (L := L) (R := R) (a := l.length + 1) (b := 1) hn'
            (FoamEq.comm_of_endo ht hs)
          have e₄ := (nested e₁).trans (.of_eq (by rw [smul_mul_assoc, blisterFoam_smul]))
          simpa using (e₄.trans ((e₂.trans e₃).symm.smul ε)).smul (-1 : k)
    · exact ⟨fun _ => e.trans s₀, fun h' => absurd (List.mem_cons_self ..) h'⟩
    · have hp : (m :: M :: l).Pairwise (· > ·) := List.pairwise_cons.2 ⟨fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [hm, (hlt x hx).trans hm], h⟩
      refine ⟨fun h' => absurd (List.mem_cons.1 h') ?_, fun _ => ⟨m :: M :: l, hp, rfl, by simp, 1,
        one_mul 1, ?_⟩⟩
      · exact not_or.2 ⟨hm.ne', fun h' => (hlt m h').not_gt hm⟩
      · rw [one_smul]
        exact (schurSheet_cons (k := k) hp L R hn).symm

/-- The blister with Schur functions on its two edges. -/
noncomputable def schurBlister (k : Type u) [CommRing k] (L l l' R : List ℕ) : FoamCell k :=
  blisterFoam L l.length l'.length R
    (schurSheet k L l (l'.length :: R) * schurSheet k (L ++ [l.length]) l' R)

/-- A sheet only sees its neighbours that are not `0`. -/
theorem schurSheet_congr {L L' R R' : List ℕ} (l : List ℕ) (hL : eraseZeros L = eraseZeros L')
    (hR : eraseZeros R = eraseZeros R') : schurSheet k L l R = schurSheet k L' l R' := by
  simp only [schurSheet, facetDecor, fun j => pieceCell_congr (k := k) (.dot l.length j) hL hR]

/-- An edge labelled `0` is no edge. -/
theorem schurBlister_nil (L l R : List ℕ) : schurBlister k L l [] R = schurSheet k L l R := by
  have h : schurSheet k (L ++ [l.length]) [] R = 1 :=
    (congrArg _ (columnSchur_of_isEmpty ..)).trans (facetDecor_one ..)
  rw [schurBlister, h, mul_one, schurSheet_congr (k := k) (L' := L) (R' := R) l rfl (by simp),
    blisterFoam, List.length_nil, pieceCell_eq_one L R (by simp [FoamPiece.labels]),
    pieceCell_eq_one L R (by simp [FoamPiece.labels]), mergeWord_eq_nil L _ _ (.inr rfl),
    splitWord_eq_nil L _ _ (.inr rfl)]
  simp

/-- A blister with a Schur function in front, unfolded once. -/
theorem schurBlister_cons {M : ℕ} {l' : List ℕ} (h : (M :: l').Pairwise (· > ·)) (L l R : List ℕ)
    (hn : l.length + l'.length + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [l.length + l'.length + 1] ++ R))) [] []
      (schurBlister k L l (M :: l') R)
      (blisterFoam L (l.length + l'.length) 1 R (schurBlister k L l l' (1 :: R) *
        pieceCell k (L ++ [l.length + l'.length]) (.dot 1 0) R ^ M)) := by
  let a := l.length
  let b := l'.length
  let S : FoamCell k := schurSheet k L l (b :: 1 :: R)
  let T : FoamCell k := schurSheet k (L ++ [a]) l' (1 :: R)
  let D : FoamCell k := pieceCell k (L ++ [a, b]) (.dot 1 0) R ^ M
  let E : FoamCell k := pieceCell k (L ++ [a + b]) (.dot 1 0) R
  have hS : S ∈ foamCells k n (some (eraseZeros (L ++ [a, b, 1] ++ R))) [] [] := by
    simpa [S, a] using schurSheet_mem (k := k) (n := n) L l (b :: 1 :: R)
  have hS' : schurSheet k L l ((b + 1) :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [a] ++ [b + 1] ++ R))) [] [] := by
    simpa [a] using schurSheet_mem (k := k) (n := n) L l ((b + 1) :: R)
  have hT : T ∈ foamCells k n (some (eraseZeros (L ++ [a, b, 1] ++ R))) [] [] := by
    simpa [T, b] using schurSheet_mem (k := k) (n := n) (L ++ [a]) l' (1 :: R)
  have hD : D ∈ foamCells k n (some (eraseZeros (L ++ [a, b, 1] ++ R))) [] [] := by
    simpa [D] using pow_mem_cells (pieceCell_dot_mem (k := k) (n := n) (L ++ [a, b]) 1 0 R) M
  have hE : E ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ 1 :: R))) [] [] := by
    simpa [E] using pieceCell_dot_mem (k := k) (n := n) (L ++ [a + b]) 1 0 R
  -- the front facet is unfolded
  have e₁ : FoamEq k n (some (eraseZeros (L ++ [a] ++ [b + 1] ++ R))) [] []
      (schurSheet k (L ++ [a]) (M :: l') R) (blisterFoam (L ++ [a]) b 1 R (D * T)) := by
    simpa [D] using schurSheet_cons h (L ++ [a]) R (by omega)
  -- the back decoration joins the inner blister
  have e₂ : FoamEq k n (some (eraseZeros (L ++ [a] ++ [b + 1] ++ R))) [] []
      (blisterFoam (L ++ [a]) b 1 R (D * T * S))
      (blisterFoam (L ++ [a]) b 1 R (D * T) * schurSheet k L l ((b + 1) :: R)) :=
    blisterFoam_mul_out (by omega) (by simpa using mul_mem_cells hD hT) hS'
      (facetDecor_past_split_right L a b 1 R _)
  have e₃ := (FoamEq.comm_of_endo hS' (schurSheet_mem (L ++ [a]) (M :: l') R)).trans
    ((e₁.mul_right hS').trans e₂.symm)
  have e₃' := FoamEq.blisterFoam (L := L) (R := R) (a := a) (b := b + 1) (n := n) (by omega)
    (by simpa using e₃)
  -- the edges are regrouped
  have e₄ := blisterFoam_reassoc (L := L) (a := a) (b := b) (c := 1) (R := R) (n := n) hn
    (mul_mem_cells (mul_mem_cells hD hT) hS)
  -- the dots leave the inner blister
  have e₅ : FoamEq k n (some (eraseZeros (L ++ [a, b, 1] ++ R))) [] [] (D * T * S) (S * T * D) := by
    rw [mul_assoc]
    exact (FoamEq.comm_of_endo hD (mul_mem_cells hT hS)).trans
      ((FoamEq.comm_of_endo hT hS).mul_right hD)
  have e₆ := blisterFoam_mul_out (L := L) (R := 1 :: R) (a := a) (b := b) (n := n) (by omega)
    (by simpa using mul_mem_cells hS hT) (pow_mem_cells hE M)
    (pow_past_split hE (dot_front_past_split L a b 1 0 R) M)
  have e₇ := (FoamEq.blisterFoam (L := L) (R := 1 :: R) (a := a) (b := b) (by omega)
    (by simpa using e₅)).trans e₆
  have e₈ := FoamEq.blisterFoam (L := L) (R := R) (a := a + b) (b := 1) hn (by simpa using e₇)
  exact e₃'.trans (e₄.symm.trans e₈)

/-- **A blister of Schur functions** is zero when they share an exponent, and otherwise up to a sign
the Schur function with the exponents of both. -/
theorem schurBlister_merge (L : List ℕ) {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    ∀ {l' : List ℕ}, l'.Pairwise (· > ·) → ∀ R, l.length + l'.length ≤ n →
    (¬l.Disjoint l' → FoamEq k n (some (eraseZeros (L ++ [l.length + l'.length] ++ R))) [] []
      (schurBlister k L l l' R) 0) ∧
    (l.Disjoint l' → ∃ m : List ℕ, m.Pairwise (· > ·) ∧ m.length = l.length + l'.length ∧
      (∀ x, x ∈ m ↔ x ∈ l ∨ x ∈ l') ∧ ∃ ε : k, ε * ε = 1 ∧
        FoamEq k n (some (eraseZeros (L ++ [l.length + l'.length] ++ R))) [] []
          (schurBlister k L l l' R) (ε • schurSheet k L m R))
  | [], _, R, _ => ⟨by simp, fun _ => ⟨l, hl, rfl, by simp, 1, one_mul 1, by
      rw [schurBlister_nil, one_smul]⟩⟩
  | M :: l', h, R, hn => by
    have hn' : l.length + l'.length + 1 ≤ n := hn
    obtain ⟨ih₀, ih₁⟩ := schurBlister_merge L hl h.of_cons (1 :: R) (by omega)
    have hD : pieceCell k (L ++ [l.length + l'.length]) (.dot 1 0) R ^ M ∈
        foamCells k n (some (eraseZeros (L ++ [l.length + l'.length, 1] ++ R))) [] [] := by
      simpa using pow_mem_cells
        (pieceCell_dot_mem (k := k) (n := n) (L ++ [l.length + l'.length]) 1 0 R) M
    have e {X : FoamCell k} (hX : FoamEq k n
        (some (eraseZeros (L ++ [l.length + l'.length] ++ 1 :: R))) [] []
        (schurBlister k L l l' (1 :: R)) X) :=
      (schurBlister_cons (k := k) h L l R hn').trans (FoamEq.blisterFoam (L := L) (R := R)
        (a := l.length + l'.length) (b := 1) hn'
        ((by simpa using hX : FoamEq k n
          (some (eraseZeros (L ++ [l.length + l'.length, 1] ++ R))) [] [] _ _).mul_right hD))
    by_cases hd : l.Disjoint l'
    · obtain ⟨m, h₁, h₂, h₃, ε, hε, e₁⟩ := ih₁ hd
      have hs : schurSheet k L m (1 :: R) ∈
          foamCells k n (some (eraseZeros (L ++ [l.length + l'.length, 1] ++ R))) [] [] := by
        simpa [h₂] using schurSheet_mem (k := k) (n := n) L m (1 :: R)
      have e₂ := FoamEq.blisterFoam (L := L) (R := R) (a := l.length + l'.length) (b := 1) hn'
        (FoamEq.comm_of_endo hs hD)
      have e₃ := (e e₁).trans (.of_eq (by rw [smul_mul_assoc, blisterFoam_smul]))
      have e₄ := e₃.trans (e₂.smul ε)
      obtain ⟨i₀, i₁⟩ := dotBlister_insert (k := k) (n := n) L M h₁ R (by omega)
      simp only [dotBlister, h₂] at i₀ i₁
      have hM : M ∈ m ↔ M ∈ l := by
        rw [h₃, or_iff_left fun hM => lt_irrefl M ((List.pairwise_cons.1 h).1 M hM)]
      rw [List.disjoint_cons_right]
      by_cases hm : M ∈ m
      · refine ⟨fun _ => ?_, fun h' => absurd (hM.1 hm) h'.1⟩
        simpa [add_assoc] using e₄.trans ((i₀ hm).smul ε)
      · refine ⟨fun h' => absurd ⟨fun h₀ => hm (hM.2 h₀), hd⟩ h', fun _ => ?_⟩
        obtain ⟨m', h₁', h₂', h₃', ε', hε', e'⟩ := i₁ hm
        refine ⟨m', h₁', h₂', fun x => ?_, ε * ε', by rw [mul_mul_mul_comm, hε, hε', one_mul], ?_⟩
        · rw [h₃', h₃, List.mem_cons]
          tauto
        · simpa [add_assoc, mul_smul] using e₄.trans (e'.smul ε)
    · refine ⟨fun _ => ?_, fun h' => absurd (List.disjoint_of_disjoint_cons_right h') hd⟩
      have e₀ := e (ih₀ hd)
      rwa [zero_mul, blisterFoam_zero] at e₀

end FurtherTheory
