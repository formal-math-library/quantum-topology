import Canon.Lemmas.Links2.Proofs.GluingPattern.Patch
import Canon.Lemmas.Topology.TetrahedralGluing.EdgeCycle
import Canon.Lemmas.Topology.TetrahedralGluing.Transport
import Canon.Published2.GluingPattern.EdgeRing

/-!
# Rings of tetrahedra around an edge

In the proofs about moves of triangulations the tetrahedra around an edge are labelled so that
neighbours are mirror images of each other.  So their number is even.  The official rings have any
number of tetrahedra, all labelled in the same direction.  For an even number they are the same
after exchanging two labels in every other tetrahedron, and so are the patterns after the stellar
move on the edge.

## Main results

* `Published2.Links.GluingPattern.exists_isCarriedTo`: the rings and the stars agree.
* `Published2.Links.GluingPattern.exists_edgeCycle`: every even number of tetrahedra occurs.
-/

open Equiv TetrahedralGluing

namespace Published2.Links.GluingPattern

variable {O : Type} (R : EdgeCycle O)

/-- The neighbour of a tetrahedron at an even or odd place of the walk around the edge. -/
def step (k : ℕ) : O → O :=
  if Even k then R.left else R.right

/-- The step back. -/
theorem step_step (k : ℕ) (o : O) : step R k (step R k o) = o := by
  unfold step
  split_ifs
  exacts [R.left_left o, R.right_right o]

/-- No tetrahedron is its own neighbour. -/
theorem step_ne (k : ℕ) (o : O) : step R k o ≠ o := by
  unfold step
  split_ifs
  exacts [R.left_ne o, R.right_ne o]

/-- The walk around the edge from the tetrahedron `o`. -/
def walk (o : O) : ℕ → O
  | 0 => o
  | k + 1 => step R k (walk o k)

/-- The neighbour depends only on the parity of the place. -/
theorem step_congr {i j : ℕ} (h : Even i ↔ Even j) : step R i = step R j := by
  simp only [step, h]

/-- Places of the walk with different parity have different tetrahedra. -/
theorem walk_add_odd_ne (o : O) (d : ℕ) : ∀ i, walk R o (i + 2 * d + 1) ≠ walk R o i := by
  induction d with
  | zero => exact fun i => step_ne R i _
  | succ d ih =>
    intro i h
    refine ih (i + 1) ?_
    rw [show i + 1 + 2 * d + 1 = i + 2 * (d + 1) by ring, walk, ← h, walk,
      step_congr R (i := i + 2 * (d + 1)) (j := i) (by simp [Nat.even_add]), step_step]

/-- A tetrahedron that is met again is met again at the start. -/
theorem walk_eq_of_add {o : O} {d : ℕ} (hd : Even d) : ∀ i, walk R o (i + d) = walk R o i →
    walk R o d = o := by
  intro i
  induction i with
  | zero => exact fun h => by simpa [walk] using h
  | succ i ih =>
    intro h
    refine ih ?_
    rw [show i + 1 + d = i + d + 1 by ring, walk, walk,
      step_congr R (i := i + d) (j := i) (by simp [Nat.even_add, hd])] at h
    rw [← step_step R i (walk R o (i + d)), h, step_step]

/-- The tetrahedra around an edge can be numbered in the order of a walk, and their number is
even. -/
theorem exists_numbering [Finite O] [Nonempty O] : ∃ (n : ℕ) (_ : NeZero n) (p : Fin n ≃ O),
    Even n ∧ ∀ j, p (j + 1) = step R j (p j) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty O›
  -- the number of the tetrahedra
  have hex : ∃ n, 0 < n ∧ Even n ∧ walk R o n = o := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (walk R o)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm h.symm (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · exact (walk_add_odd_ne R o k i h.symm).elim
    · have he : Even (2 * k + 1 + 1) := by simp [Nat.even_add]
      exact ⟨2 * k + 1 + 1, by omega, he, walk_eq_of_add R he i h.symm⟩
  let n := Nat.find hex
  obtain ⟨hn0, hne, hn⟩ : 0 < n ∧ Even n ∧ walk R o n = o := Nat.find_spec hex
  have : NeZero n := ⟨hn0.ne'⟩
  let p : Fin n → O := fun j => walk R o j
  have hp : ∀ j, p (j + 1) = step R j (p j) := by
    intro j
    rcases (Nat.succ_le_of_lt j.2).lt_or_eq with h | h
    · exact congrArg (walk R o) (Fin.val_add_one_of_lt' h)
    · have h0 : j + 1 = 0 := by
        rw [← Fin.val_inj, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← Nat.succ_eq_add_one, h,
          Nat.mod_self, Fin.val_zero]
      rw [h0]
      exact hn.symm.trans (congrArg (walk R o) h.symm)
  have hi : Function.Injective p := by
    intro i j h
    wlog hij : i < j generalizing i j
    · exact (not_lt.1 hij).eq_or_lt.elim Eq.symm fun h' => (this h.symm h').symm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    change walk R o i = walk R o j at h
    rw [hd] at h
    rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
    · exact (walk_add_odd_ne R o k i h.symm).elim
    · have he : Even (2 * k + 1 + 1) := by simp [Nat.even_add]
      exact (Nat.find_min hex (by omega) ⟨by omega, he, walk_eq_of_add R he i h.symm⟩).elim
  have hs : Function.Surjective p := by
    refine Set.range_eq_univ.1 (R.connected _ ⟨_, 0, rfl⟩ ?_)
    rintro _ ⟨j, rfl⟩
    have h1 : step R j (p j) ∈ Set.range p := ⟨j + 1, hp j⟩
    have h2 : step R (j + 1) (p j) ∈ Set.range p := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero =>
        refine ⟨⟨m, by omega⟩, ?_⟩
        change walk R o m = step R (0 + 1) o
        rw [hm, Nat.succ_eq_add_one, Nat.even_add_one] at hne
        rw [step_congr R (i := 0 + 1) (j := m) (by simp [hne])]
        exact (step_step R m _).symm.trans (congrArg _ ((congrArg (walk R o) hm.symm).trans hn))
      | succ k =>
        refine ⟨⟨k, by omega⟩, ?_⟩
        change walk R o k = step R (k + 1 + 1) (step R k (walk R o k))
        rw [step_congr R (i := k + 1 + 1) (j := k) (by simp [Nat.even_add]), step_step]
    unfold step at h1 h2
    simp only [Nat.even_add_one] at h2
    split_ifs at h1 h2 <;> simp_all
  exact ⟨n, this, Equiv.ofBijective p ⟨hi, hs⟩, hne, hp⟩

variable {n : ℕ} [NeZero n]

/-- Neighbouring places have different parity if their number is even. -/
theorem even_val_add_one (hn : Even n) (j : Fin n) :
    Even ((j + 1 : Fin n) : ℕ) ↔ ¬Even (j : ℕ) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.even_iff, Nat.mod_mod_of_dvd _ hn.two_dvd,
    ← Nat.even_iff, Nat.even_add_one]

/-- Neighbouring places have different parity if their number is even. -/
theorem even_val_sub_one (hn : Even n) (j : Fin n) :
    Even ((j - 1 : Fin n) : ℕ) ↔ ¬Even (j : ℕ) := by
  have h := even_val_add_one hn (j - 1)
  rw [sub_add_cancel] at h
  rw [h, not_not]

open Fin.NatCast in
/-- Every even number of tetrahedra occurs. -/
theorem exists_edgeCycle (hn : Even n) :
    ∃ R : EdgeCycle (Fin n), ∀ j : Fin n, j + 1 = step R j j := by
  have hne (j : Fin n) : j + 1 ≠ j := fun h =>
    iff_not_self ((iff_of_eq (congrArg (fun i : Fin n => Even (i : ℕ)) h)).symm.trans
      (even_val_add_one hn j))
  have hne' (j : Fin n) : j - 1 ≠ j := fun h => hne (j - 1) (by rw [sub_add_cancel, h])
  refine ⟨{ left := fun j => if Even (j : ℕ) then j + 1 else j - 1
            right := fun j => if Even (j : ℕ) then j - 1 else j + 1
            left_left := fun j => ?_
            right_right := fun j => ?_
            left_ne := fun j => ?_
            right_ne := fun j => ?_
            connected := fun S hS h => ?_ }, fun j => ?_⟩
  · by_cases h : Even (j : ℕ) <;> simp [h, even_val_add_one hn, even_val_sub_one hn]
  · by_cases h : Even (j : ℕ) <;> simp [h, even_val_add_one hn, even_val_sub_one hn]
  · by_cases h : Even (j : ℕ) <;> simp [h, hne, hne']
  · by_cases h : Even (j : ℕ) <;> simp [h, hne, hne']
  · have hsucc (j : Fin n) (hj : j ∈ S) : j + 1 ∈ S := by
      have := h j hj
      by_cases h : Even (j : ℕ) <;> simp only [h, if_true, if_false] at this
      exacts [this.1, this.2]
    obtain ⟨i, hi⟩ := hS
    have hadd (k : ℕ) : i + (k : Fin n) ∈ S := by
      induction k with
      | zero => simpa using hi
      | succ k ih => simpa [add_assoc] using hsucc _ ih
    refine Set.eq_univ_of_forall fun j => ?_
    simpa using hadd (j - i : Fin n)
  · by_cases h : Even (j : ℕ) <;> simp [h, step]

/-- The relabelling of the tetrahedra of a ring: the labels `2` and `3` are exchanged in every other
one. -/
def mirror (j : Fin n) : Perm (Fin 4) :=
  if Even (j : ℕ) then 1 else swap 2 3

/-- The same relabelling for the boundary triangles of a ring. -/
def portMirror (b : Fin n × Fin 2) : Perm (Fin 4) :=
  swap (endLabel b.2) 3 * mirror b.1 * swap (endLabel b.2) 3

/-- Neighbouring tetrahedra are relabelled differently. -/
theorem mirror_add_one (hn : Even n) (j : Fin n) : mirror (j + 1) = swap 2 3 * mirror j := by
  by_cases h : Even (j : ℕ) <;> simp [mirror, even_val_add_one hn, h]

/-- Neighbouring tetrahedra are relabelled differently. -/
theorem mirror_sub_one (hn : Even n) (j : Fin n) : mirror (j - 1) = swap 2 3 * mirror j := by
  by_cases h : Even (j : ℕ) <;> simp [mirror, even_val_sub_one hn, h]

variable {R} {p : Fin n ≃ O}

/-- The neighbour before a tetrahedron. -/
theorem step_add_one (hn : Even n) (hp : ∀ j, p (j + 1) = step R j (p j)) (j : Fin n) :
    step R (j + 1) (p j) = p (j - 1) := by
  have h := hp (j - 1)
  rw [sub_add_cancel] at h
  rw [h, step_congr R (i := j + 1) (j := (j - 1 : Fin n))
    (by rw [Nat.even_add_one, even_val_sub_one hn]), step_step]

/-- The neighbour across the face opposite the label `2`. -/
theorem left_eq (hn : Even n) (hp : ∀ j, p (j + 1) = step R j (p j)) (j : Fin n) :
    R.left (p j) = if Even (j : ℕ) then p (j + 1) else p (j - 1) := by
  split_ifs with h
  · rw [hp, step, if_pos h]
  · rw [← step_add_one hn hp, step, if_pos (by rwa [Nat.even_add_one])]

/-- The neighbour across the face opposite the label `3`. -/
theorem right_eq (hn : Even n) (hp : ∀ j, p (j + 1) = step R j (p j)) (j : Fin n) :
    R.right (p j) = if Even (j : ℕ) then p (j - 1) else p (j + 1) := by
  split_ifs with h
  · rw [← step_add_one hn hp, step, if_neg (by rwa [Nat.even_add_one, not_not])]
  · rw [hp, step, if_neg h]

private theorem swap_zero : swap (2 : Fin 4) 3 0 = 0 := by decide

private theorem swap_one : swap (2 : Fin 4) 3 1 = 1 := by decide

/-- The relabelling carries the official ring to that of the proofs. -/
theorem ring_isCarriedTo (hn : Even n) (hp : ∀ j, p (j + 1) = step R j (p j)) :
    (patchEquiv.symm ⟨Published2.GluingPattern.ring n, fun _ => rfl⟩).IsCarriedTo (Patch.ring R) p
      mirror (p.prodCongr (Equiv.refl _)) portMirror := by
  rintro (⟨j, c⟩ | ⟨j, a⟩)
  · have h2 := left_eq hn hp j
    have h3 := right_eq hn hp j
    by_cases h : Even (j : ℕ)
    · have h1 : mirror j = 1 := if_pos h
      fin_cases c <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.ring,
          Published2.GluingPattern.ring, h, h1, h2, h3, mirror_add_one hn, mirror_sub_one hn,
          portMirror, endLabel]
    · have h1 : mirror j = swap 2 3 := if_neg h
      fin_cases c <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.ring, swap_zero, swap_one,
          Published2.GluingPattern.ring, h, h1, h2, h3, mirror_add_one hn, mirror_sub_one hn,
          portMirror, endLabel]
  · by_cases h : Even (j : ℕ)
    · have h1 : mirror j = 1 := if_pos h
      fin_cases a <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.ring,
          Published2.GluingPattern.ring, h1, portMirror, endLabel]
    · have h1 : mirror j = swap 2 3 := if_neg h
      fin_cases a <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.ring, swap_zero, swap_one,
          Published2.GluingPattern.ring, h1, portMirror, endLabel]
      all_goals decide

/-- The relabelling carries the official star of an edge to that of the proofs. -/
theorem edgeStar_isCarriedTo (hn : Even n) (hp : ∀ j, p (j + 1) = step R j (p j)) :
    (patchEquiv.symm ⟨Published2.GluingPattern.edgeStar n, fun _ => rfl⟩).IsCarriedTo
      (Patch.edgeStar R) (p.prodCongr (Equiv.refl _)) (fun t => mirror t.1)
      (p.prodCongr (Equiv.refl _)) portMirror := by
  rintro (⟨⟨j, a⟩, c⟩ | ⟨j, a⟩)
  · have h2 := left_eq hn hp j
    have h3 := right_eq hn hp j
    by_cases h : Even (j : ℕ)
    · have h1 : mirror j = 1 := if_pos h
      fin_cases a <;> fin_cases c <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.edgeStar,
          Published2.GluingPattern.edgeStar, h, h1, h2, h3, mirror_add_one hn, mirror_sub_one hn,
          portMirror, endLabel]
    · have h1 : mirror j = swap 2 3 := if_neg h
      fin_cases a <;> fin_cases c <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.edgeStar, swap_zero, swap_one,
          Published2.GluingPattern.edgeStar, h, h1, h2, h3, mirror_add_one hn, mirror_sub_one hn,
          portMirror, endLabel]
      all_goals decide
  · by_cases h : Even (j : ℕ)
    · have h1 : mirror j = 1 := if_pos h
      fin_cases a <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.edgeStar,
          Published2.GluingPattern.edgeStar, h1, portMirror, endLabel]
    · have h1 : mirror j = swap 2 3 := if_neg h
      fin_cases a <;> constructor <;>
        simp [faceEquiv, faceFrame, patchEquiv, contextEquiv, Patch.edgeStar, swap_zero, swap_one,
          Published2.GluingPattern.edgeStar, h1, portMirror, endLabel]
      all_goals decide

/-- **Rings of tetrahedra and stars of edges agree.** For every cycle `R` of finitely many
tetrahedra around an edge the number `n` of the tetrahedra is even.  A numbering of them and the
exchange of two labels in every other one carry the official ring and the official star of an edge
to those of the proofs, and the boundary triangles of both are relabelled in the same way. -/
theorem exists_isCarriedTo [Finite O] [Nonempty O] (R : EdgeCycle O) :
    ∃ (n : ℕ) (_ : NeZero n) (p : Fin n ≃ O), Even n ∧
      (patchEquiv.symm ⟨Published2.GluingPattern.ring n, fun _ => rfl⟩).IsCarriedTo (Patch.ring R) p
        mirror (p.prodCongr (Equiv.refl _)) portMirror ∧
      (patchEquiv.symm ⟨Published2.GluingPattern.edgeStar n, fun _ => rfl⟩).IsCarriedTo
        (Patch.edgeStar R) (p.prodCongr (Equiv.refl _)) (fun t => mirror t.1)
        (p.prodCongr (Equiv.refl _)) portMirror :=
  let ⟨n, h, p, hn, hp⟩ := exists_numbering R
  ⟨n, h, p, hn, ring_isCarriedTo hn hp, edgeStar_isCarriedTo hn hp⟩

end Published2.Links.GluingPattern
