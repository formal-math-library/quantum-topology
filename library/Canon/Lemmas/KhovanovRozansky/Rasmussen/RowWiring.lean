/-
The normal form of the level wiring of a closed braid.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.InnerRegular
import Canon.Lemmas.KhovanovRozansky.Moves.Contract
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingSwap
import Canon.Lemmas.KhovanovRozansky.Moves.RenameWiring

/-!
# The normal form of the level wiring of a closed braid

The level wiring of the closed braid of a word `w` has a crossing for every letter, an arc at
every other position of every letter and the closing arcs.  The complex of a crossing is the
tensor product of a complex of two Koszul factorizations of rank one with the Koszul
factorization of the first Koszul pair of the crossing, and the factorization of an arc is the
Koszul factorization of its Koszul pair.  Hence the tensor product of the level wiring is
equivalent to the tensor product of the complexes of two terms of the letters and of the Koszul
factorizations of the Koszul pairs at all marks that are not second marks.

## Main results

* `KhovanovRozansky.complex.Piece.tensorList_map_tensor`: a tensor product of tensor products
  of two factors, regrouped.
* `KhovanovRozansky.Rasmussen.perm_plainMarks`: the marks that are not second marks are the
  marks below the letters at the positions other than the right one, and the marks at level `0`.
* `KhovanovRozansky.Rasmussen.equiv_wiringPiece_levelCodes`: the normal form of the level
  wiring.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace complex.Piece

variable {ι : Type} {n : ℕ}

/-- A Koszul factorization of rank one placed in degree `0` depends only on its two entries and
on its shift. -/
theorem ofFactorization_koszul_congr {a a' b b' : MvPolynomial ι ℚ} {k k' : ℤ}
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) (ea : a = a') (eb : b = b') (ek : k = k') :
    ofFactorization (koszul n a b k ha hb) = ofFactorization (koszul n a' b' k' ha' hb') := by
  subst ea eb ek
  rfl

/-- The tensor product of a list of tensor products of two factors is isomorphic to the tensor
product of the first factors followed by the second factors. -/
theorem tensorList_map_tensor (l : List (Piece ι n × Piece ι n)) :
    Iso (tensorList (l.map fun p => p.1.tensor p.2))
      (tensorList (l.map Prod.fst ++ l.map Prod.snd)) := by
  induction l with
  | nil => exact Iso.refl _
  | cons p l ih =>
    have h0 : Iso (tensorList ([p.1.tensor p.2] ++ l.map fun p => p.1.tensor p.2))
        ((tensorList [p.1.tensor p.2]).tensor (tensorList (l.map fun p => p.1.tensor p.2))) :=
      tensorList_append' _ _
    have h1 : Iso (tensorList ((p :: l).map fun p => p.1.tensor p.2))
        ((p.1.tensor p.2).tensor (tensorList (l.map Prod.fst ++ l.map Prod.snd))) :=
      h0.trans ((Iso.refl (p.1.tensor p.2)).tensor ih)
    have h3 : Iso (tensorList ([p.1] ++ p.2 :: (l.map Prod.fst ++ l.map Prod.snd)))
        ((tensorList [p.1]).tensor (tensorList (p.2 :: (l.map Prod.fst ++ l.map Prod.snd)))) :=
      tensorList_append' _ _
    have h4 : Iso (tensorList ([p.2] ++ (l.map Prod.fst ++ l.map Prod.snd)))
        ((tensorList [p.2]).tensor (tensorList (l.map Prod.fst ++ l.map Prod.snd))) :=
      tensorList_append' _ _
    have h5 : ((p :: l).map Prod.fst ++ (p :: l).map Prod.snd).Perm
        (p.1 :: p.2 :: (l.map Prod.fst ++ l.map Prod.snd)) :=
      List.Perm.cons p.1 List.perm_middle
    have h2 : Iso (tensorList ((p :: l).map Prod.fst ++ (p :: l).map Prod.snd))
        (p.1.tensor (p.2.tensor (tensorList (l.map Prod.fst ++ l.map Prod.snd)))) :=
      (tensorList_perm h5).trans (h3.trans ((Iso.refl p.1).tensor h4))
    exact h1.trans ((tensor_assoc _ _ _).trans h2.symm)

end complex.Piece

/-- Two lists indexed by the same list are related term by term when the lists of every index
are. -/
theorem forall₂_flatMap {α β γ : Type*} {R : β → γ → Prop} (l : List α) {f : α → List β}
    {g : α → List γ} (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The complex of the crossing of the `j`-th letter in the level wiring is the tensor product
of the complex of two Koszul factorizations of rank one of the letter with the Koszul
factorization of the Koszul pair at the mark below the letter on the left. -/
theorem equiv_piece_crossing_rowPiece (j : Fin w.length) :
    ((PieceCode.crossing (!(w.get j).2)
        (below w j (rightPos (w.get j).1)) (below w j (leftPos (w.get j).1))
        (above w j (leftPos (w.get j).1)) (above w j (rightPos (w.get j).1))).piece n).Equiv
      ((rowPiece n w j).tensor (complex.Piece.ofFactorization
        (rowFactor n w (fun _ => false) (below w j (leftPos (w.get j).1))).2)) := by
  have hk : wideShift w (fun _ => false) (below w j (leftPos (w.get j).1)) = 0 :=
    wideShift_of_forall_ne w _ _
      (secondMark_ne_of_ne_rightPos w j _ (leftPos_ne_rightPos (w.get j).1))
  have hp : rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) (fun _ => false)
      (below w j (leftPos (w.get j).1)) =
      firstRow n (MvPolynomial.X (below w j (leftPos (w.get j).1)))
        (MvPolynomial.X (below w j (rightPos (w.get j).1)))
        (MvPolynomial.X (above w j (rightPos (w.get j).1)))
        (MvPolynomial.X (above w j (leftPos (w.get j).1))) := by
    rw [rowPair_below, if_pos rfl]
  have ha : HasDegree (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)
      (fun _ => false) (below w j (leftPos (w.get j).1))).1 (2 * n) :=
    (hasDegree_rowPair_fst n w _ _).congr (by rw [hk, sub_zero])
  have hb : HasDegree (rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ)
      (fun _ => false) (below w j (leftPos (w.get j).1))).2 (2 * (n + 1) - 2 * n) :=
    (hasDegree_rowPair_snd n w _ _).congr (by rw [hk]; ring)
  have key := PieceCode.equiv_piece_crossing (n := n)
    (i₁ := below w j (rightPos (w.get j).1)) (i₂ := below w j (leftPos (w.get j).1))
    (i₃ := above w j (leftPos (w.get j).1)) (i₄ := above w j (rightPos (w.get j).1))
    (ε := 1) (!(w.get j).2) ha hb (Or.inl rfl)
    (by rw [hp, firstRow, one_mul, wideEdgeU₁_swap, wideEdgeU₂_swap])
    (by rw [hp, firstRow, one_mul]; ring)
  rw [rowFactor, complex.Piece.ofFactorization_koszul_congr _ _ ha hb rfl rfl
    (by rw [hk, sub_zero])]
  exact key

/-- The factorization of the arc of the level wiring that ends at the mark below the `j`-th
letter, at a position that the letter does not cross, is the Koszul factorization of the Koszul
pair at this mark. -/
theorem equiv_piece_arc_below (j : Fin w.length) (s : Fin m) (h₁ : s ≠ leftPos (w.get j).1)
    (h₂ : s ≠ rightPos (w.get j).1) :
    ((PieceCode.arc (above w j s) (below w j s)).piece n).Equiv
      (complex.Piece.ofFactorization (rowFactor n w (fun _ => false) (below w j s)).2) := by
  have hk : wideShift w (fun _ => false) (below w j s) = 0 :=
    wideShift_of_forall_ne w _ _ (secondMark_ne_of_ne_rightPos w j s h₂)
  have hp : rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) (fun _ => false)
      (below w j s) =
      arcRow n (MvPolynomial.X (below w j s)) (MvPolynomial.X (above w j s)) := by
    rw [rowPair_below, if_neg h₁, if_neg h₂]
  rw [rowFactor, complex.Piece.ofFactorization_koszul_congr _ _
    (hasDegree_arcPoly n (HasDegree.X (below w j s)) (HasDegree.X (above w j s)))
    (((HasDegree.X (below w j s)).sub (HasDegree.X (above w j s))).congr (by ring))
    (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hk, sub_zero])]
  exact PieceCode.equiv_piece_arc (below w j s) (above w j s) rfl _

/-- The factorization of the closing arc of the level wiring at the position `s` is the Koszul
factorization of the Koszul pair at the mark of level `0`. -/
theorem equiv_piece_arc_zero (s : Fin m) :
    ((PieceCode.arc (toLex (Fin.last w.length, s)) (toLex (0, s)) :
        PieceCode (Mark w)).piece n).Equiv
      (complex.Piece.ofFactorization (rowFactor n w (fun _ => false) (toLex (0, s))).2) := by
  have hk : wideShift w (fun _ => false) (toLex (0, s)) = 0 :=
    wideShift_of_forall_ne w _ _ (secondMark_ne_zero w s)
  have hp : rowPair n w (MvPolynomial.X : Mark w → MvPolynomial (Mark w) ℚ) (fun _ => false)
      (toLex (0, s)) =
      arcRow n (MvPolynomial.X (toLex (0, s))) (MvPolynomial.X (toLex (Fin.last w.length, s))) :=
    rowPair_zero n w _ _ s
  rw [rowFactor, complex.Piece.ofFactorization_koszul_congr _ _
    (hasDegree_arcPoly n (HasDegree.X (toLex (0, s) : Mark w))
      (HasDegree.X (toLex (Fin.last w.length, s) : Mark w)))
    (((HasDegree.X (toLex (0, s) : Mark w)).sub
      (HasDegree.X (toLex (Fin.last w.length, s) : Mark w))).congr (by ring))
    (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hk, sub_zero])]
  exact PieceCode.equiv_piece_arc (toLex (0, s) : Mark w) (toLex (Fin.last w.length, s)) rfl _

/-- The marks that are not second marks are, up to their order, the marks below the letters on
the left, the marks below the letters at the positions that they do not cross, and the marks at
level `0`. -/
theorem perm_plainMarks :
    ((List.ofFn fun j : Fin w.length => below w j (leftPos (w.get j).1)) ++
      (((List.finRange w.length).flatMap fun j =>
          ((List.finRange m).filter fun s =>
            s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s => below w j s) ++
        (List.finRange m).map fun s => (toLex (0, s) : Mark w))).Perm (plainMarks w) := by
  have hb : ∀ (j : Fin w.length) (s : Fin m), below w j s = toLex (j.succ, s) := fun _ _ => rfl
  have m₁ : ∀ r : Mark w, r ∈ (List.ofFn fun j : Fin w.length =>
      below w j (leftPos (w.get j).1)) ↔ ∃ j, r = toLex (j.succ, leftPos (w.get j).1) := by
    intro r
    rw [List.mem_ofFn']
    exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  have m₂ : ∀ r : Mark w, r ∈ ((List.finRange w.length).flatMap fun j =>
      ((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s => below w j s) ↔
      ∃ j s, s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1 ∧ r = toLex (j.succ, s) := by
    intro r
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, hb]
    exact ⟨fun ⟨j, s, ⟨h1, h2⟩, h⟩ => ⟨j, s, h1, h2, h.symm⟩,
      fun ⟨j, s, h1, h2, h⟩ => ⟨j, s, ⟨h1, h2⟩, h.symm⟩⟩
  have m₃ : ∀ r : Mark w, r ∈ ((List.finRange m).map fun s => (toLex (0, s) : Mark w)) ↔
      ∃ s, r = toLex (0, s) := by
    intro r
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, h⟩ => ⟨s, h.symm⟩, fun ⟨s, h⟩ => ⟨s, h.symm⟩⟩
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).mpr fun r => ?_
  · refine List.Nodup.append ?_ (List.Nodup.append ?_ ?_ ?_) ?_
    · rw [List.nodup_ofFn]
      intro j j' h
      exact Fin.succ_injective _ (congrArg (fun r : Mark w => (ofLex r).1) h)
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => ((List.nodup_finRange m).filter _).map fun s s' h =>
        congrArg (fun r : Mark w => (ofLex r).2) h,
        (List.nodup_finRange _).pairwise_of_forall_ne fun j _ j' _ hne => ?_⟩
      rw [Function.onFun, List.disjoint_left]
      intro r hr hr'
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hr
      obtain ⟨s', -, h⟩ := List.mem_map.1 hr'
      exact hne (Fin.succ_injective _ (congrArg (fun r : Mark w => (ofLex r).1) h)).symm
    · exact (List.nodup_finRange m).map fun s s' h =>
        congrArg (fun r : Mark w => (ofLex r).2) h
    · rw [List.disjoint_left]
      intro r hr hr'
      obtain ⟨j, s, -, -, rfl⟩ := (m₂ r).1 hr
      obtain ⟨s', h⟩ := (m₃ _).1 hr'
      exact Fin.succ_ne_zero j (congrArg (fun r : Mark w => (ofLex r).1) h)
    · rw [List.disjoint_left]
      intro r hr hr'
      obtain ⟨j, rfl⟩ := (m₁ r).1 hr
      rcases List.mem_append.1 hr' with h | h
      · obtain ⟨j', s, h1, -, h⟩ := (m₂ _).1 h
        have e1 : j = j' := Fin.succ_injective _ (congrArg (fun r : Mark w => (ofLex r).1) h)
        subst e1
        exact h1 (congrArg (fun r : Mark w => (ofLex r).2) h).symm
      · obtain ⟨s', h⟩ := (m₃ _).1 h
        exact Fin.succ_ne_zero j (congrArg (fun r : Mark w => (ofLex r).1) h)
  · rw [Finset.mem_sort, Finset.mem_filter, List.mem_append, List.mem_append, m₁, m₂, m₃]
    simp only [Finset.mem_univ, true_and]
    obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
    induction l using Fin.cases with
    | zero =>
      exact ⟨fun _ j => (secondMark_ne_zero w s j).symm, fun _ => Or.inr (Or.inr ⟨s, rfl⟩)⟩
    | succ j =>
      constructor
      · rintro (⟨j', h⟩ | ⟨j', s', h1, h2, h⟩ | ⟨s', h⟩)
        · have e1 : j = j' := Fin.succ_injective _ (congrArg (fun r : Mark w => (ofLex r).1) h)
          subst e1
          have e2 : s = leftPos (w.get j).1 := congrArg (fun r : Mark w => (ofLex r).2) h
          subst e2
          exact fun j' => (secondMark_ne_of_ne_rightPos w j _
            (leftPos_ne_rightPos (w.get j).1) j').symm
        · have e1 : j = j' := Fin.succ_injective _ (congrArg (fun r : Mark w => (ofLex r).1) h)
          subst e1
          have e2 : s = s' := congrArg (fun r : Mark w => (ofLex r).2) h
          subst e2
          exact fun j' => (secondMark_ne_of_ne_rightPos w j _ h2 j').symm
        · exact absurd (congrArg (fun r : Mark w => (ofLex r).1) h) (Fin.succ_ne_zero j)
      · intro h
        have hs : s ≠ rightPos (w.get j).1 := fun e => h j (by rw [e]; rfl)
        by_cases h1 : s = leftPos (w.get j).1
        · exact Or.inl ⟨j, by rw [h1]⟩
        · exact Or.inr (Or.inl ⟨j, s, h1, hs, rfl⟩)

/-- **The normal form of the level wiring.**  The tensor product of the level wiring of the
closed braid of `w` is equivalent to the tensor product of the complexes of two Koszul
factorizations of rank one of the letters and of the Koszul factorizations of rank one of the
marks that are not second marks. -/
theorem equiv_wiringPiece_levelCodes :
    (wiringPiece n (levelCodes w)).Equiv (complex.Piece.tensorList (rowPieces n w)) := by
  -- the Koszul factorization of a mark, placed in degree `0`
  obtain ⟨K, hK⟩ : ∃ K : Mark w → complex.Piece (Mark w) n, K = fun r =>
      complex.Piece.ofFactorization (rowFactor n w (fun _ => false) r).2 := ⟨_, rfl⟩
  -- the two factors of the normal form of every crossing
  obtain ⟨PQ, hPQ⟩ : ∃ PQ : List (complex.Piece (Mark w) n × complex.Piece (Mark w) n),
      PQ = List.ofFn fun j : Fin w.length =>
        (rowPiece n w j, K (below w j (leftPos (w.get j).1))) := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : List (Mark w), M₂ = (List.finRange w.length).flatMap fun j =>
      ((List.finRange m).filter fun s =>
        s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1).map fun s => below w j s :=
    ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M₃ : List (Mark w),
      M₃ = (List.finRange m).map fun s => (toLex (0, s) : Mark w) := ⟨_, rfl⟩
  -- factor by factor
  have h₁ : (wiringPiece n (levelCodes w)).Equiv (complex.Piece.tensorList
      ((PQ.map fun p => p.1.tensor p.2) ++ (M₂.map K ++ M₃.map K))) := by
    refine complex.Piece.Equiv.tensorList ?_
    rw [levelCodes, List.append_assoc, List.map_append, List.map_append, hPQ, hM₂, hM₃]
    refine List.rel_append ?_ (List.rel_append ?_ ?_)
    · rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, List.map_map,
        List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j _
      rw [hK]
      exact equiv_piece_crossing_rowPiece n w j
    · rw [List.map_flatMap, List.map_flatMap]
      refine forall₂_flatMap _ fun j _ => ?_
      rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      intro s hs
      rw [List.mem_filter, decide_eq_true_eq] at hs
      rw [hK]
      exact equiv_piece_arc_below n w j s hs.2.1 hs.2.2
    · rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same]
      intro s _
      rw [hK]
      exact equiv_piece_arc_zero n w s
  -- regrouping and reordering
  have h₂ : complex.Piece.Iso (complex.Piece.tensorList
      ((PQ.map fun p => p.1.tensor p.2) ++ (M₂.map K ++ M₃.map K)))
      (complex.Piece.tensorList ((PQ.map Prod.fst ++ PQ.map Prod.snd) ++
        (M₂.map K ++ M₃.map K))) :=
    (complex.Piece.tensorList_append' _ _).trans
      (((complex.Piece.tensorList_map_tensor PQ).tensor (complex.Piece.Iso.refl _)).trans
        (complex.Piece.tensorList_append' _ _).symm)
  have h₃ : ((PQ.map Prod.fst ++ PQ.map Prod.snd) ++ (M₂.map K ++ M₃.map K)).Perm
      (rowPieces n w) := by
    have e₁ : PQ.map Prod.fst = List.ofFn (rowPiece n w) := by
      rw [hPQ, List.map_ofFn]
      rfl
    have e₂ : PQ.map Prod.snd =
        (List.ofFn fun j : Fin w.length => below w j (leftPos (w.get j).1)).map K := by
      rw [hPQ, List.map_ofFn, List.map_ofFn]
      rfl
    rw [e₁, e₂, List.append_assoc, ← List.map_append, ← List.map_append, hM₂, hM₃]
    unfold rowPieces
    rw [← hK]
    exact List.Perm.append_left _ ((perm_plainMarks w).map K)
  exact h₁.trans (h₂.trans (complex.Piece.tensorList_perm h₃)).equiv

end Rasmussen

end KhovanovRozansky
