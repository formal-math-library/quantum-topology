import Canon.Lemmas.Cluster.MutationClass.DerksenOwen.Closed
import Canon.Lemmas.Cluster.MutationClass.EllipticE6.Closed
import Canon.Lemmas.Cluster.MutationClass.EllipticE7.Closed
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Closed
import Canon.Lemmas.Cluster.MutationFinite.ExceptionalOrientation
import Canon.Published3.Cluster.ArrowMatrix
import Canon.Published3.Cluster.MutationClass

/-!
# The mutation classes of four exceptional quivers

The proof of mutation-finiteness stores quivers of the types `X₇`, `E₆^(1,1)`, `E₇^(1,1)` and
`E₈^(1,1)` in binary tries.  With their opposites they are all the quivers of the mutation class up
to isomorphism.
-/

namespace Published3.Links.ExceptionalClass

open Cluster Cluster.MutationClass

/-- The matrix of a list of arcs is the skew-symmetric matrix of the directed graph with these
arcs. -/
theorem toMatrix_eq_arrowMatrix (n : ℕ) (l : List Arc) :
    toMatrix n l = arrowMatrix fun i j : Fin n => count l i j :=
  rfl

/-! ### The exchange type -/

/-- The opposite quivers of two quivers of one exchange type have one exchange type. -/
private theorem neg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (h : SameExchangeType A B) :
    SameExchangeType (-A) (-B) := by
  obtain ⟨e, h⟩ := h
  refine ⟨e, ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨k, rfl⟩ := h
    exact ih.tail ⟨k, (matrixMutation_neg_id k).symm⟩

/-- A relabelled quiver has the exchange type of the quiver. -/
private theorem submatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (f : Equiv.Perm (Fin n)) :
    SameExchangeType A (A.submatrix f f) := by
  simpa using sameExchangeType_reindex f.symm A

/-- The classes in `mutationQuivers B` are those of the quivers with the exchange type of `B`. -/
private theorem mk_mem_iff {n : ℕ} (B B' : Matrix (Fin n) (Fin n) ℤ) :
    Quotient.mk (quiverIso (Fin n)) B' ∈ mutationQuivers B ↔ SameExchangeType B B' := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨e, rfl⟩ := Quotient.exact h
    exact SameExchangeType.trans ⟨Equiv.refl _, hC⟩ (sameExchangeType_reindex e C)
  · intro h
    obtain ⟨e, he⟩ := h.symm
    refine ⟨_, reflTransGen_matrixMutation_symm he, Quotient.sound ⟨e.symm, ?_⟩⟩
    ext i j
    simp

/-! ### The check that a trie is connected by mutations -/

/-- Some vertex below `k` has a digit in the certificate `cert` of the quiver `P` that names a
quiver with an index below `i`, and the last of these digits passes its check. -/
private noncomputable def checkDown (n : ℕ) (T : Trie) (P : List Arc) (i cert k : ℕ) : Bool :=
  Nat.rec false (fun v r =>
    force ((cert.shiftRight (Nat.mul 56 v)).mod 72057594037927936) fun d =>
      bif Nat.ble (d.mod 8192).succ i then
        checkDigit n T P (weight n P) (weight n (rev P)) v d
      else r) k

/-- Every quiver of the part `S` of the trie `T`, except the first of `T`, has a mutation that is an
earlier quiver of `T`.  The indices of the entries of `S` in `T` are `i`, `i + p`, `i + 2 * p`, … -/
private noncomputable def checkAll (n : ℕ) (T S : Trie) : Trie → ℕ → ℕ → Bool :=
  Trie.rec
    (fun c S' i _ => Trie.rec (fun cert => i.beq 0 || checkDown n T (arcs 32 c) i cert n)
      (fun _ _ _ _ => false) S')
    (fun _ _ f g S' i p => Trie.rec (fun _ => false)
      (fun l r _ _ => f l i (p.mul 2) && g r (i.add p) (p.mul 2)) S') S

/-- Up to reversal of all arrows the quivers with the indices `i` and `j` have one exchange type. -/
private def SameType (n : ℕ) (T : Trie) (i j : ℕ) : Prop :=
  SameExchangeType (entryMatrix n T i) (entryMatrix n T j) ∨
    SameExchangeType (entryMatrix n T i) (-entryMatrix n T j)

/-- A certificate digit that passes its check names a quiver of the same type. -/
private theorem sameType_of_checkDigit {n : ℕ} {T : Trie} (hT : Certified n T T) {i v d : ℕ}
    (hv : v < n) (h : checkDigit n T (arcs 32 (T.get i)) (weight n (arcs 32 (T.get i)))
      (weight n (rev (arcs 32 (T.get i)))) v d = true) : SameType n T i (d.mod 8192) := by
  have hval : ∀ m, validArcs n (arcs 32 (T.get m)) = true := fun m => by
    obtain ⟨cert, hc⟩ := hT m
    rw [checkQuiver, Bool.and_eq_true] at hc
    exact hc.1
  obtain ⟨hE, hL, hO, hTot⟩ := validArcs_sound (hval i)
  obtain ⟨hE', -, -, hTot'⟩ := validArcs_sound (hval (d.mod 8192))
  have hDel : total (delta v (arcs 32 (T.get i)) (arcs 32 (T.get i))) ≤ 24 * 26 :=
    (total_delta_le _ _ _).trans (Nat.mul_le_mul hTot (by omega))
  simp only [checkDigit, force_eq] at h
  obtain ⟨f, hf⟩ := checkImage_sound hE (ends_delta hv hE hE) hE' (by omega) h
  rw [toMatrix_append_delta hL hO ⟨v, hv⟩] at hf
  have hmut : SameExchangeType (entryMatrix n T i)
      (matrixMutation id (toMatrix n (arcs 32 (T.get i))) ⟨v, hv⟩) :=
    ⟨Equiv.refl _, .single ⟨⟨v, hv⟩, rfl⟩⟩
  rcases hf with hf | hf <;> rw [hf] at hmut
  · exact .inl (hmut.trans (submatrix _ f).symm)
  · exact .inr (hmut.trans (neg (submatrix _ f)).symm)

/-- A successful test exhibits a quiver of the same type with an index below `i`. -/
private theorem exists_sameType_of_checkDown {n : ℕ} {T : Trie} (hT : Certified n T T)
    {i a cert k : ℕ} (hk : k ≤ n) (h : checkDown n T (arcs 32 (T.get a)) i cert k = true) :
    ∃ j < i, SameType n T a j := by
  induction k with
  | zero => exact absurd (show false = true from h) (by simp)
  | succ v ih =>
    have h : (force ((cert.shiftRight (Nat.mul 56 v)).mod 72057594037927936) fun d =>
      bif Nat.ble (d.mod 8192).succ i then
        checkDigit n T (arcs 32 (T.get a)) (weight n (arcs 32 (T.get a)))
          (weight n (rev (arcs 32 (T.get a)))) v d
      else checkDown n T (arcs 32 (T.get a)) i cert v) = true := h
    rw [force_eq] at h
    cases hd : Nat.ble
        (((cert.shiftRight (Nat.mul 56 v)).mod 72057594037927936).mod 8192).succ i with
    | true =>
      rw [hd, cond_true] at h
      exact ⟨_, Nat.le_of_ble_eq_true hd, sameType_of_checkDigit hT hk h⟩
    | false =>
      rw [hd, cond_false] at h
      exact ih (Nat.le_of_succ_le hk) h

/-- After a successful test every quiver of the part `S` is the first of the trie or has the type of
an earlier one. -/
private theorem exists_sameType_of_checkAll {n : ℕ} {T : Trie} (hT : Certified n T T) {S S' : Trie}
    {i p : ℕ} (hS : ∀ j, T.get (i + p * j) = S.get j) (h : checkAll n T S S' i p = true) (j : ℕ) :
    T.get (i + p * j) = T.get 0 ∨ ∃ m < i + p * j, SameType n T (i + p * j) m := by
  induction S generalizing S' i p j with
  | leaf c =>
    cases S' with
    | node l r => exact absurd (show false = true from h) (by simp)
    | leaf cert =>
      have h : (i.beq 0 || checkDown n T (arcs 32 c) i cert n) = true := h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain rfl := Nat.eq_of_beq_eq_true h
        exact .inl ((hS j).trans (hS 0).symm)
      · rw [← show T.get (i + p * j) = c from hS j] at h
        obtain ⟨m, hm, hadj⟩ := exists_sameType_of_checkDown hT le_rfl h
        exact .inr ⟨m, by omega, hadj⟩
  | node l r ihl ihr =>
    cases S' with
    | leaf cert => exact absurd (show false = true from h) (by simp)
    | node l' r' =>
      have h : (checkAll n T l l' i (p.mul 2) && checkAll n T r r' (i.add p) (p.mul 2)) = true := h
      rw [Bool.and_eq_true] at h
      obtain ⟨b, rfl | rfl⟩ := j.even_or_odd'
      · have := ihl (i := i) (p := p * 2) (fun j => ?_) h.1 b
        · rwa [mul_assoc] at this
        · have h1 : (2 * j).mod 2 = 0 := Nat.mul_mod_right 2 j
          have h2 : (2 * j).div 2 = j := Nat.mul_div_cancel_left j two_pos
          rw [mul_assoc, hS, get_node, h1, h2]
          rfl
      · have := ihr (i := i + p) (p := p * 2) (fun j => ?_) h.2 b
        · rwa [show i + p + p * 2 * b = i + p * (2 * b + 1) by ring] at this
        · have h1 : (2 * j + 1).mod 2 = 1 := Nat.mul_add_mod 2 j 1
          have h2 : (2 * j + 1).div 2 = j := Nat.mul_add_div two_pos j 1
          rw [show i + p + p * 2 * j = i + p * (2 * j + 1) by ring, hS, get_node, h1, h2]
          rfl

/-- If every quiver of a trie closed under mutation has an earlier mutation and the first is a
standard exceptional quiver, then the trie gives the mutation class of this type. -/
private theorem mutationQuivers_eq {n : ℕ} {T C : Trie} {t : ExceptionalType}
    (hT : Certified n T T) (hC : checkAll n T T C 0 1 = true)
    (h0 : IsExceptionalQuiver t (entryMatrix n T 0)) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsExceptionalQuiver t B) :
    mutationQuivers B = Quotient.mk (quiverIso (Fin n)) '' orbitSet n T := by
  have h0' : IsExceptionalQuiver t (-entryMatrix n T 0) := by
    obtain ⟨e, h1, h2⟩ := h0
    refine ⟨e, fun i j => ⟨?_, ?_⟩, fun i j k => ?_⟩
    · simp [(h1 i j).1]
    · simp [(h1 i j).2]
    · have h := h2 k j i
      rw [(h1 i j).1, (h1 j k).1, (h1 i k).1] at h
      exact fun a b => h b a
  have hneg := Quiv.sameExchangeType_of_isExceptionalQuiver h0' h0
  have hall : ∀ m, SameExchangeType (entryMatrix n T m) (entryMatrix n T 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h := exists_sameType_of_checkAll hT (i := 0) (p := 1) (fun j => by simp) hC m
      rw [zero_add, one_mul] at h
      rcases h with h | ⟨j, hj, h | h⟩
      · rw [entryMatrix, h]
        exact .refl _
      · exact h.trans (ih j hj)
      · exact h.trans ((neg (ih j hj)).trans hneg)
  have hBT : ∀ B', B' ∈ orbitSet n T → SameExchangeType B' (entryMatrix n T 0) := by
    rintro _ ⟨m, f, rfl | rfl⟩
    · exact (submatrix _ f).symm.trans (hall m)
    · exact (neg (submatrix _ f)).symm.trans ((neg (hall m)).trans hneg)
  have hB0 := Quiv.sameExchangeType_of_isExceptionalQuiver hB h0
  refine Set.Subset.antisymm ?_ ?_
  · intro q hq
    obtain ⟨B', rfl⟩ := Quotient.exists_rep q
    obtain ⟨e, he⟩ := hB0.symm.trans ((mk_mem_iff B B').1 hq)
    refine ⟨B', ?_, rfl⟩
    clear hq
    induction he with
    | refl => exact ⟨0, e.symm, .inl rfl⟩
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      exact matrixMutation_mem_orbitSet hT ih k
  · rintro _ ⟨B', hB', rfl⟩
    exact (mk_mem_iff B B').2 (hB0.trans (hBT B' hB').symm)

/-- The class of a standard quiver of type `X₇` consists of the quivers of the trie and of
their opposites. -/
theorem mutationQuivers_X₇ {B : Matrix (Fin 7) (Fin 7) ℤ} (hB : IsExceptionalQuiver .X₇ B) :
    mutationQuivers B = Quotient.mk (quiverIso (Fin 7)) '' orbitSet 7 DerksenOwen.quivers := by
  let e : Equiv.Perm (Fin 7) :=
    ⟨![1, 3, 5, 0, 2, 4, 6], ![3, 0, 4, 1, 5, 2, 6], by decide, by decide⟩
  refine mutationQuivers_eq (t := .X₇) DerksenOwen.certified
    (C := DerksenOwen.certificates0)
    (by decide +kernel) ⟨e, by decide +kernel, ?_⟩ hB
  simp only [← Prod.forall']
  decide +kernel

/-- The class of a standard quiver of type `E₆^(1,1)` consists of the quivers of the trie and of
their opposites. -/
theorem mutationQuivers_ellipticE₆ {B : Matrix (Fin 8) (Fin 8) ℤ}
    (hB : IsExceptionalQuiver .ellipticE₆ B) :
    mutationQuivers B =
      Quotient.mk (quiverIso (Fin 8)) '' orbitSet 8 EllipticE6.quivers := by
  let e : Equiv.Perm (Fin 8) :=
    ⟨![0, 1, 2, 4, 6, 3, 5, 7], ![0, 1, 2, 5, 3, 6, 4, 7], by decide, by decide⟩
  refine mutationQuivers_eq (t := .ellipticE₆) EllipticE6.certified
    (C := EllipticE6.certificates0)
    (by decide +kernel) ⟨e, by decide +kernel, ?_⟩ hB
  simp only [← Prod.forall']
  decide +kernel

/-- The class of a standard quiver of type `E₇^(1,1)` consists of the quivers of the trie and of
their opposites. -/
theorem mutationQuivers_ellipticE₇ {B : Matrix (Fin 9) (Fin 9) ℤ}
    (hB : IsExceptionalQuiver .ellipticE₇ B) :
    mutationQuivers B =
      Quotient.mk (quiverIso (Fin 9)) '' orbitSet 9 EllipticE7.quivers := by
  let e : Equiv.Perm (Fin 9) :=
    ⟨![0, 1, 3, 6, 2, 4, 7, 5, 8], ![0, 1, 4, 2, 5, 7, 3, 6, 8], by decide, by decide⟩
  refine mutationQuivers_eq (t := .ellipticE₇) EllipticE7.certified
    (C := .node EllipticE7.certificates0 EllipticE7.certificates1)
    (by decide +kernel) ⟨e, by decide +kernel, ?_⟩ hB
  simp only [← Prod.forall']
  decide +kernel

/-- The class of a standard quiver of type `E₈^(1,1)` consists of the quivers of the trie and of
their opposites. -/
theorem mutationQuivers_ellipticE₈ {B : Matrix (Fin 10) (Fin 10) ℤ}
    (hB : IsExceptionalQuiver .ellipticE₈ B) :
    mutationQuivers B =
      Quotient.mk (quiverIso (Fin 10)) '' orbitSet 10 EllipticE8.quivers := by
  let e : Equiv.Perm (Fin 10) :=
    ⟨![0, 1, 5, 3, 2, 6, 7, 8, 4, 9], ![0, 1, 4, 3, 8, 2, 5, 6, 7, 9], by decide, by decide⟩
  refine mutationQuivers_eq (t := .ellipticE₈) EllipticE8.certified
    (C := .node
      (.node (.node EllipticE8.certificates0 EllipticE8.certificates1)
        (.node EllipticE8.certificates2 EllipticE8.certificates3))
      (.node (.node EllipticE8.certificates4 EllipticE8.certificates5)
        (.node EllipticE8.certificates6 EllipticE8.certificates7)))
    (by decide +kernel) ⟨e, by decide +kernel, ?_⟩ hB
  simp only [← Prod.forall']
  decide +kernel

end Published3.Links.ExceptionalClass
