/-
Exchanges of neighbours in a list, the words of exchanges which Kuperberg's rule for a Hopf
object uses, and the coherence of the symmetry on tensor powers.
-/
import Canon.Kuperberg.HopfObject
import Canon.Lemmas.BraidRep.Basic

/-!
# Words of exchanges of neighbours

* `Kuperberg.swapAt l i`: the list `l` with its entries at the places `i` and `i + 1` exchanged.
* `Kuperberg.applyWord w l`: the list obtained from `l` by the exchanges listed in `w`.
* `Kuperberg.applyWord_sortWord`: the word `Kuperberg.sortWord L U j` rearranges `L` into `U`.
* `Kuperberg.blockWord a b`: a word which moves a block of `b` entries in front of the block of
  `a` entries before it.
* `Kuperberg.wordPerm n w`: the permutation of `n` places which the word `w` performs.
* `Kuperberg.swapWord_eq_of_applyWord_eq`: in a symmetric monoidal category, two words which
  rearrange a list without repetitions in the same way give the same morphism of the tensor
  power.

## Proof of the coherence

The symmetries `Kuperberg.swap H n i` on neighbouring factors are involutions, commute when
they have no factor in common and satisfy the braid relation, so they extend to an action of
the symmetric group on the tensor power (`Equiv.Perm.exists_lift_of_coxeter_relations`). The
morphism of a word is the action of the inverse of its permutation
(`Kuperberg.swapWord_eq_hom`), and a word rearranges a list without repetitions as its
permutation says (`Kuperberg.applyWord_map_finRange`).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Kuperberg

section Lists

variable {X : Type w}

/-- The list `l` with its entries at the places `i` and `i + 1` exchanged, the places being
counted from `0`; the list itself when it has no entry at the place `i + 1`. -/
def swapAt : List X → ℕ → List X
  | x :: y :: l, 0 => y :: x :: l
  | x :: l, i + 1 => x :: swapAt l i
  | l, _ => l

/-- The list obtained from `l` by the exchanges of neighbours at the places listed in `w`, the
first entry of `w` acting first. -/
def applyWord (w : List ℕ) (l : List X) : List X :=
  w.foldl swapAt l

/-- A word which moves a block of `b` entries in front of the block of `a` entries before it:
the first entry of the second block passes the first block by the exchanges at
`a - 1, …, 1, 0`, and then the rest of the second block does the same one place to the
right. -/
def blockWord (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | b + 1 => (List.range a).reverse ++ (blockWord a b).map (· + 1)

/-- An exchange behind the first entry leaves the first entry alone. -/
theorem swapAt_cons_succ (x : X) (l : List X) (i : ℕ) :
    swapAt (x :: l) (i + 1) = x :: swapAt l i := by
  cases l <;> rfl

/-- An exchange at a place shifted by the length of a list `pre` acts behind `pre`. -/
theorem swapAt_append_add (pre l : List X) (i : ℕ) :
    swapAt (pre ++ l) (i + pre.length) = pre ++ swapAt l i := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    rw [List.cons_append, List.length_cons, ← Nat.add_assoc, swapAt_cons_succ, ih,
      List.cons_append]

/-- A word acts by its first exchange and then by the rest. -/
theorem applyWord_cons (i : ℕ) (w : List ℕ) (l : List X) :
    applyWord (i :: w) l = applyWord w (swapAt l i) := rfl

/-- A word followed by another word acts by the first and then by the second. -/
theorem applyWord_append (w w' : List ℕ) (l : List X) :
    applyWord (w ++ w') l = applyWord w' (applyWord w l) :=
  List.foldl_append

/-- A word shifted by the length of a list `pre` acts behind `pre`. -/
theorem applyWord_map_add (w : List ℕ) (pre l : List X) :
    applyWord (w.map (· + pre.length)) (pre ++ l) = pre ++ applyWord w l := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih => rw [List.map_cons, applyWord_cons, swapAt_append_add, ih, applyWord_cons]

/-- The exchanges at `a - 1, …, 1, 0` bring the entry behind a block of `a` entries to the
front. -/
theorem applyWord_range_reverse (l₁ : List X) (y : X) (s : List X) :
    applyWord (List.range l₁.length).reverse (l₁ ++ y :: s) = y :: (l₁ ++ s) := by
  induction l₁ using List.reverseRecOn generalizing s with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, applyWord_cons, List.append_assoc,
      List.singleton_append]
    have h := swapAt_append_add l (x :: y :: s) 0
    rw [Nat.zero_add] at h
    rw [h]
    change applyWord _ (l ++ y :: x :: s) = _
    rw [ih, List.append_assoc, List.singleton_append]

/-- The word `Kuperberg.sortWord L U j` rearranges the list `L`, standing behind `j` other
entries, into the list `U`. -/
theorem applyWord_sortWord [DecidableEq X] {L U : List X} (h : L.Perm U) (pre : List X) :
    applyWord (sortWord L U pre.length) (pre ++ L) = pre ++ U := by
  induction U generalizing L pre with
  | nil =>
    rw [List.perm_nil.mp h]
    rfl
  | cons y U ih =>
    obtain ⟨l₁, s, rfl, hl₁⟩ :=
      List.eq_append_cons_of_mem (h.symm.subset List.mem_cons_self)
    have herase : (l₁ ++ y :: s).erase y = l₁ ++ s := by
      rw [List.erase_append_right _ hl₁, List.erase_cons_head]
    have hperm : (l₁ ++ s).Perm U := by
      have h' := h.erase y
      rwa [herase, List.erase_cons_head] at h'
    have hih := ih hperm (pre ++ [y])
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append] at hih
    rw [sortWord, List.idxOf_append_of_notMem hl₁, List.idxOf_cons_self, Nat.add_zero,
      applyWord_append, applyWord_map_add, applyWord_range_reverse, herase, hih]

/-- The word `Kuperberg.blockWord` exchanges two blocks which follow each other. -/
theorem applyWord_blockWord (l₁ l₂ r : List X) :
    applyWord (blockWord l₁.length l₂.length) (l₁ ++ (l₂ ++ r)) = l₂ ++ (l₁ ++ r) := by
  induction l₂ generalizing r with
  | nil => rfl
  | cons y l₂ ih =>
    rw [List.length_cons, blockWord, applyWord_append, List.cons_append,
      applyWord_range_reverse]
    have h := applyWord_map_add (blockWord l₁.length l₂.length) [y] (l₁ ++ (l₂ ++ r))
    rw [ih] at h
    exact h

end Lists

section Places

variable {X : Type w} {Y : Type*}

/-- Exchanging two neighbours commutes with applying a function to every entry. -/
theorem swapAt_map (f : X → Y) :
    ∀ (l : List X) (i : ℕ), swapAt (l.map f) i = (swapAt l i).map f
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | x :: l, i + 1 => by
    rw [List.map_cons, swapAt_cons_succ, swapAt_cons_succ, swapAt_map f l i, List.map_cons]

/-- A word of exchanges commutes with applying a function to every entry. -/
theorem applyWord_map (f : X → Y) (w : List ℕ) (l : List X) :
    applyWord w (l.map f) = (applyWord w l).map f := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih => rw [applyWord_cons, swapAt_map, ih, applyWord_cons]

/-- The exchange of the places `i` and `i + 1` among `n` places; the identity when there is no
place `i + 1`. -/
def adjSwap (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i + 1 < n then Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ else 1

/-- The permutation of the `n` places which a word of exchanges of neighbours performs: the
entry which the word brings to the place `k` comes from the place `wordPerm n w k`. -/
def wordPerm (n : ℕ) : List ℕ → Equiv.Perm (Fin n)
  | [] => 1
  | i :: w => adjSwap n i * wordPerm n w

/-- An exchange of two neighbouring places is its own inverse. -/
theorem adjSwap_inv (n i : ℕ) : (adjSwap n i)⁻¹ = adjSwap n i := by
  unfold adjSwap
  split_ifs
  · exact Equiv.swap_inv _ _
  · exact inv_one

/-- An exchange behind the first place fixes the first place. -/
theorem adjSwap_succ_zero (n i : ℕ) : adjSwap (n + 1) (i + 1) 0 = 0 := by
  unfold adjSwap
  split_ifs with h
  · exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  · rfl

/-- An exchange behind the first place acts on the later places as the exchange one place to
the left does. -/
theorem adjSwap_succ_succ (n i : ℕ) (k : Fin n) :
    adjSwap (n + 1) (i + 1) k.succ = (adjSwap n i k).succ := by
  unfold adjSwap
  by_cases h : i + 1 < n
  · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  · rw [dif_neg h, dif_neg (fun h' => h (Nat.lt_of_succ_lt_succ h'))]
    rfl

/-- Exchanging the places `i` and `i + 1` of the list of all places. -/
theorem swapAt_finRange : ∀ n i : ℕ,
    swapAt (List.finRange n) i = (List.finRange n).map (adjSwap n i)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | 1, 0 => rfl
  | n + 2, 0 => by
    have h : ∀ k ∈ List.finRange n, adjSwap (n + 2) 0 k.succ.succ = k.succ.succ := by
      intro k _
      unfold adjSwap
      rw [dif_pos (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have h0 : adjSwap (n + 2) 0 0 = 1 := by
      unfold adjSwap
      rw [dif_pos (by omega)]
      exact Equiv.swap_apply_left _ _
    have h1 : adjSwap (n + 2) 0 1 = 0 := by
      unfold adjSwap
      rw [dif_pos (by omega)]
      exact Equiv.swap_apply_right _ _
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map, List.map_cons,
      List.map_cons, List.map_map]
    change Fin.succ 0 :: 0 :: _ = _
    rw [h0, show (adjSwap (n + 2) 0) (Fin.succ 0) = 0 from h1]
    exact congrArg (fun l => (1 : Fin (n + 2)) :: 0 :: l)
      (List.map_congr_left (fun k hk => (h k hk).symm))
  | n + 1, i + 1 => by
    rw [List.finRange_succ, swapAt_cons_succ, swapAt_map, swapAt_finRange n i, List.map_cons,
      adjSwap_succ_zero, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun k _ => (adjSwap_succ_succ n i k).symm)

/-- The list which a word of exchanges makes of the list of all places, rearranged by a
permutation `σ`: its entry at the place `k` is `σ (wordPerm n w k)`. -/
theorem applyWord_map_finRange (n : ℕ) (w : List ℕ) (σ : Equiv.Perm (Fin n)) :
    applyWord w ((List.finRange n).map σ) = (List.finRange n).map (σ * wordPerm n w) := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih =>
    rw [applyWord_cons, swapAt_map, swapAt_finRange, List.map_map]
    exact (ih (σ * adjSwap n i)).trans (by rw [wordPerm, mul_assoc])

/-- Two words which rearrange a list without repetitions in the same way perform the same
permutation of the places. -/
theorem wordPerm_eq_of_applyWord_eq {L : List X} (hL : L.Nodup) {w w' : List ℕ}
    (h : applyWord w L = applyWord w' L) : wordPerm L.length w = wordPerm L.length w' := by
  have key : ∀ v : List ℕ,
      applyWord v L = ((List.finRange L.length).map (wordPerm L.length v)).map L.get := by
    intro v
    have h1 := applyWord_map_finRange L.length v 1
    rw [one_mul, show ⇑(1 : Equiv.Perm (Fin L.length)) = id from rfl, List.map_id] at h1
    conv_lhs => rw [← List.map_get_finRange L]
    rw [applyWord_map, h1]
  rw [key w, key w'] at h
  have h2 := List.map_injective_iff.mpr (List.nodup_iff_injective_get.mp hL) h
  exact Equiv.ext fun k => List.map_inj_left.mp h2 k (List.mem_finRange k)

end Places

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The morphism of a word is the symmetry of its first exchange followed by the morphism of
the rest. -/
theorem swapWord_cons (H : C) (n i : ℕ) (w : List ℕ) :
    swapWord H n (i :: w) = swap H n i ≫ swapWord H n w := rfl

/-- A word followed by another word gives the composite of the two morphisms. -/
theorem swapWord_append (H : C) (n : ℕ) (w w' : List ℕ) :
    swapWord H n (w ++ w') = swapWord H n w ≫ swapWord H n w' := by
  induction w with
  | nil => exact (Category.id_comp _).symm
  | cons i w ih => rw [List.cons_append, swapWord_cons, swapWord_cons, ih, Category.assoc]

/-- The symmetry on two factors behind the first factor is the symmetry of the tensor power
with the first factor removed, tensored on the left with the identity of `H`. -/
theorem swap_succ (H : C) (n i : ℕ) : swap H (n + 1) (i + 1) = H ◁ swap H n i := by
  cases n <;> rfl

/-- The symmetry on the factors `i` and `i + 1` is the identity when there is no factor
`i + 1`. -/
theorem swap_of_le (H : C) : ∀ n i : ℕ, n ≤ i + 1 → swap H n i = 𝟙 _
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | 1, 0, _ => rfl
  | n + 2, 0, h => absurd h (by omega)
  | n + 1, i + 1, h => by
    rw [swap_succ, swap_of_le H n i (by omega)]
    exact MonoidalCategory.whiskerLeft_id _ _

/-- The symmetry on two neighbouring factors is an involution. -/
theorem swap_comp_self (H : C) : ∀ n i : ℕ, swap H n i ≫ swap H n i = 𝟙 _
  | 0, 0 => Category.id_comp _
  | 0, _ + 1 => Category.id_comp _
  | 1, 0 => Category.id_comp _
  | n + 2, 0 => BraidRep.braidFirst_hom_comp_self H (tensorPow H n)
  | n + 1, i + 1 => by
    rw [swap_succ]
    change H ◁ swap H n i ≫ H ◁ swap H n i = 𝟙 (H ⊗ tensorPow H n)
    rw [← MonoidalCategory.whiskerLeft_comp, swap_comp_self H n i,
      MonoidalCategory.whiskerLeft_id]

/-- The symmetries on two pairs of neighbouring factors with no factor in common commute. -/
theorem swap_comm (H : C) : ∀ n i j : ℕ, i + 2 ≤ j →
    swap H n i ≫ swap H n j = swap H n j ≫ swap H n i
  | 0, i, j, _ => by rw [swap_of_le H 0 i (by omega), swap_of_le H 0 j (by omega)]
  | 1, i, j, _ => by rw [swap_of_le H 1 i (by omega), swap_of_le H 1 j (by omega)]
  | n + 2, 0, j + 2, _ => by
    rw [swap_succ, swap_succ]
    exact BraidRep.braidFirst_comm H (swap H n j)
  | n + 2, i + 1, j + 1, h => by
    rw [swap_succ, swap_succ]
    change H ◁ swap H (n + 1) i ≫ H ◁ swap H (n + 1) j =
      H ◁ swap H (n + 1) j ≫ H ◁ swap H (n + 1) i
    rw [← MonoidalCategory.whiskerLeft_comp, swap_comm H (n + 1) i j (by omega),
      MonoidalCategory.whiskerLeft_comp]

/-- The braid relation for the symmetries on the factors `i`, `i + 1` and `i + 1`, `i + 2`. -/
theorem swap_braid (H : C) : ∀ n i : ℕ, i + 2 < n →
    swap H n i ≫ swap H n (i + 1) ≫ swap H n i =
      swap H n (i + 1) ≫ swap H n i ≫ swap H n (i + 1)
  | n + 3, 0, _ => by
    rw [swap_succ]
    exact BraidRep.braidFirst_yang_baxter H (tensorPow H n)
  | n + 1, i + 1, h => by
    rw [swap_succ, swap_succ]
    change H ◁ swap H n i ≫ H ◁ swap H n (i + 1) ≫ H ◁ swap H n i =
      H ◁ swap H n (i + 1) ≫ H ◁ swap H n i ≫ H ◁ swap H n (i + 1)
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [swap_braid H n i (by omega)]

/-- The symmetry on two neighbouring factors of a tensor power, as an automorphism. -/
def swapAut (H : C) (n i : ℕ) : Aut (tensorPow H n) where
  hom := swap H n i
  inv := swap H n i
  hom_inv_id := swap_comp_self H n i
  inv_hom_id := swap_comp_self H n i

/-- The symmetries on neighbouring factors extend to an action of the symmetric group on the
tensor power. -/
theorem exists_permHom (H : C) (m : ℕ) :
    ∃ φ : Equiv.Perm (Fin (m + 1)) →* Aut (tensorPow H (m + 1)),
      ∀ i : ℕ, φ (adjSwap (m + 1) i) = swapAut H (m + 1) i := by
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations
    (fun i : Fin m => swapAut H (m + 1) i)
    (fun i => Aut.ext (swap_comp_self H (m + 1) i))
    (fun i j h => Aut.ext (swap_comm H (m + 1) i j (by omega)).symm)
    (fun i j h => Aut.ext (by
      rw [← h]
      exact swap_braid H (m + 1) i (by omega)))
  refine ⟨φ, fun i => ?_⟩
  by_cases hi : i < m
  · rw [← hφ ⟨i, hi⟩, adjSwap, dif_pos (by omega)]
    rfl
  · rw [adjSwap, dif_neg (by omega), map_one]
    exact Aut.ext (swap_of_le H (m + 1) i (by omega)).symm

/-- The morphism of a word of exchanges is the action of the inverse of its permutation. -/
theorem swapWord_eq_hom (H : C) (m : ℕ)
    (φ : Equiv.Perm (Fin (m + 1)) →* Aut (tensorPow H (m + 1)))
    (hφ : ∀ i : ℕ, φ (adjSwap (m + 1) i) = swapAut H (m + 1) i) (w : List ℕ) :
    swapWord H (m + 1) w = (φ (wordPerm (m + 1) w)⁻¹).hom := by
  induction w with
  | nil =>
    rw [wordPerm, inv_one, map_one]
    rfl
  | cons i w ih =>
    rw [swapWord_cons, ih, wordPerm, mul_inv_rev, adjSwap_inv, map_mul, hφ]
    rfl

/-- Two words of exchanges which perform the same permutation of the places give the same
morphism of the tensor power. -/
theorem swapWord_eq_of_wordPerm_eq (H : C) : ∀ (n : ℕ) {w w' : List ℕ},
    wordPerm n w = wordPerm n w' → swapWord H n w = swapWord H n w'
  | 0, w, w', _ => by
    have h0 : ∀ v : List ℕ, swapWord H 0 v = 𝟙 _ := by
      intro v
      induction v with
      | nil => rfl
      | cons i v ih => rw [swapWord_cons, ih, swap_of_le H 0 i (by omega), Category.id_comp]
    rw [h0, h0]
  | m + 1, w, w', h => by
    obtain ⟨φ, hφ⟩ := exists_permHom H m
    rw [swapWord_eq_hom H m φ hφ, swapWord_eq_hom H m φ hφ, h]

/-- Coherence of the symmetry: two words of exchanges of neighbours which rearrange a list
without repetitions in the same way give the same morphism of the tensor power of `H`. -/
theorem swapWord_eq_of_applyWord_eq {X : Type w} (H : C) {L : List X} (hL : L.Nodup)
    {w w' : List ℕ} (h : applyWord w L = applyWord w' L) :
    swapWord H L.length w = swapWord H L.length w' :=
  swapWord_eq_of_wordPerm_eq H L.length (wordPerm_eq_of_applyWord_eq hL h)

end Coherence

end Kuperberg
