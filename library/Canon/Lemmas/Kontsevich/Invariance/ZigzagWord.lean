/-
The Gauss word of a word of chords on a closed curve in which an edge is replaced by a zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.CircleWord

/-!
# The Gauss word of a word with a zigzag

At a birth of two critical points an edge `e₀` of a closed curve with `c` edges is replaced by a
zigzag of three edges `e₀`, `e₀ + 1`, `e₀ + 2`, the middle one running against the other two.
A word of chords on the new curve that consists of chords above the zigzag, chords among the
three edges of the zigzag and chords below it has a Gauss word in which the feet of the chords
of the zigzag form one block.

* `Kontsevich.Invariance.zigCollapse`, `Kontsevich.Invariance.zigPlace`,
  `Kontsevich.Invariance.zigUp`, `Kontsevich.Invariance.InZig`: the edges of the curve with a
  zigzag.
* `Kontsevich.Invariance.feet`, `Kontsevich.Invariance.circleWord_map`: the Gauss word of a
  list of chords as a list of natural numbers.
* `Kontsevich.Invariance.circleWord_zigzag`: the block of the zigzag in the Gauss word.
-/

open ChordDiagram

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

/-- The indices, counted from `off`, of the chords of a list with a foot on the edge `e`. -/
def feet {α : Type*} [DecidableEq α] (e : α) : List (α × α) → ℕ → List ℕ
  | [], _ => []
  | q :: l, off => if q.1 = e ∨ q.2 = e then off :: feet e l (off + 1) else feet e l (off + 1)

section feet

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The feet of a concatenation. -/
theorem feet_append (e : α) (l₁ l₂ : List (α × α)) (off : ℕ) :
    feet e (l₁ ++ l₂) off = feet e l₁ off ++ feet e l₂ (off + l₁.length) := by
  induction l₁ generalizing off with
  | nil => simp [feet]
  | cons q l ih =>
    simp only [List.cons_append, feet, ih, List.length_cons]
    have h : off + 1 + l.length = off + (l.length + 1) := by omega
    split_ifs <;> simp [h]

/-- A list none of whose chords has a foot on `e` has no feet on `e`. -/
theorem feet_eq_nil (e : α) (l : List (α × α)) (off : ℕ)
    (h : ∀ q ∈ l, ¬(q.1 = e ∨ q.2 = e)) : feet e l off = [] := by
  induction l generalizing off with
  | nil => rfl
  | cons q l ih =>
    rw [feet, if_neg (h q (List.mem_cons_self ..))]
    exact ih _ fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- The feet on `e'` of the image of a list under a map of the edges, when the map takes the
chords with a foot on `e` and no others to chords with a foot on `e'`. -/
theorem feet_map (g : α → β) (e : α) (e' : β) (l : List (α × α)) (off : ℕ)
    (h : ∀ q ∈ l, (g q.1 = e' ∨ g q.2 = e') ↔ (q.1 = e ∨ q.2 = e)) :
    feet e' (l.map (Prod.map g g)) off = feet e l off := by
  induction l generalizing off with
  | nil => rfl
  | cons q l ih =>
    have hq := h q (List.mem_cons_self ..)
    have ih' := ih (off + 1) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [List.map_cons, feet, Prod.map_fst, Prod.map_snd, ih']
    by_cases hc : q.1 = e ∨ q.2 = e
    · rw [if_pos hc, if_pos (hq.2 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (hq.1 h'))]

/-- Shifting the offset shifts the feet. -/
theorem feet_add (e : α) (l : List (α × α)) (off s : ℕ) :
    feet e l (off + s) = (feet e l off).map (· + s) := by
  induction l generalizing off with
  | nil => rfl
  | cons q l ih =>
    have h : off + s + 1 = off + 1 + s := by omega
    simp only [feet, h, ih]
    split_ifs <;> simp

/-- The feet lie between the offset and the offset plus the length. -/
theorem mem_feet_lt (e : α) (l : List (α × α)) (off : ℕ) {j : ℕ} (hj : j ∈ feet e l off) :
    off ≤ j ∧ j < off + l.length := by
  induction l generalizing off with
  | nil => simp [feet] at hj
  | cons q l ih =>
    rw [feet] at hj
    split_ifs at hj
    · rcases List.mem_cons.1 hj with rfl | hj
      · simp
      · have := ih _ hj
        simp only [List.length_cons]
        omega
    · have := ih _ hj
      simp only [List.length_cons]
      omega

/-- The chords of a word with a foot on an edge, counted from `off`. -/
theorem filter_finRange_map (e : α) (l : List (α × α)) (off : ℕ) :
    ((List.finRange l.length).filter fun j => (l.get j).1 = e ∨ (l.get j).2 = e).map
      (fun j => j.val + off) = feet e l off := by
  induction l generalizing off with
  | nil => simp [feet]
  | cons q l ih =>
    simp only [List.length_cons, List.finRange_succ, List.filter_cons, List.filter_map, feet]
    have key : (List.map Fin.succ (List.filter
        ((fun j : Fin (l.length + 1) => decide (((q :: l).get j).1 = e ∨ ((q :: l).get j).2 = e))
          ∘ Fin.succ) (List.finRange l.length))).map (fun j => j.val + off) =
        feet e l (off + 1) := by
      rw [← ih (off + 1), List.map_map]
      congr 1
      funext j
      simp only [Function.comp_apply, Fin.val_succ]
      omega
    by_cases hc : q.1 = e ∨ q.2 = e
    · simp only [List.get_cons_zero, hc, decide_true, if_true, List.map_cons, Fin.val_zero,
        zero_add]
      rw [key]
    · simp only [List.get_cons_zero, hc, decide_false, if_false]
      rw [if_neg (by simp)]
      exact key

end feet

/-- A list read in the direction of an edge: backwards on an ascending edge. -/
def dirList (t : Bool) (x : List ℕ) : List ℕ := bif t then x.reverse else x

/-- Renumbering commutes with reading in the direction of an edge. -/
theorem dirList_map (t : Bool) (x : List ℕ) (f : ℕ → ℕ) :
    (dirList t x).map f = dirList t (x.map f) := by
  cases t <;> simp [dirList]

/-- The chords on an edge, as numbers counted from `off`. -/
theorem edgeChords_map (up : Fin c → Bool) (l : List (Fin c × Fin c)) (e : Fin c) (off : ℕ) :
    (edgeChords up l.get e).map (fun j => j.val + off) = dirList (up e) (feet e l off) := by
  unfold edgeChords dirList
  cases up e
  · simp only [cond_false]
    exact filter_finRange_map e l off
  · simp only [cond_true, List.map_reverse]
    rw [filter_finRange_map]

/-- The Gauss word of a word, renumbered, edge after edge. -/
theorem circleWord_map (up : Fin c → Bool) (l : List (Fin c × Fin c)) (f : ℕ → ℕ) :
    (circleWord up l.get).map (fun j => f j.val) =
      (List.finRange c).flatMap fun e => (dirList (up e) (feet e l 0)).map f := by
  unfold circleWord
  rw [List.map_flatMap]
  congr 1
  funext e
  rw [← edgeChords_map up l e 0, List.map_map]
  rfl

/-- A concatenation over the edges as a concatenation over their numbers. -/
theorem finRange_flatMap (n : ℕ) (F : Fin n → List ℕ) :
    (List.finRange n).flatMap F =
      (List.range n).flatMap fun k => if h : k < n then F ⟨k, h⟩ else [] := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext e
  rw [dif_pos e.2]

/-- The numbers below `n + 3 + r`: those below `n`, three more, and the rest. -/
theorem range_split_three (n r : ℕ) :
    List.range (n + 3 + r) =
      List.range n ++ [n, n + 1, n + 2] ++ (List.range r).map (fun i => n + 3 + i) := by
  rw [List.range_add, List.range_add]
  rfl

/-- The numbers below `n + 1 + r`: those below `n`, one more, and the rest. -/
theorem range_split_one (n r : ℕ) :
    List.range (n + 1 + r) =
      List.range n ++ [n] ++ (List.range r).map (fun i => n + 1 + i) := by
  rw [List.range_add, List.range_add]
  rfl

/-- The edge of the curve with `c` edges from which an edge of the curve with `c + 2` edges
comes, when the edge `e₀` is replaced by a zigzag of three edges `e₀`, `e₀ + 1`, `e₀ + 2`. -/
def zigCollapse (e₀ : Fin c) (k : Fin (c + 2)) : Fin c :=
  if h : (k : ℕ) ≤ e₀ then ⟨k, lt_of_le_of_lt h e₀.2⟩
  else if h' : (k : ℕ) ≤ e₀ + 2 then e₀ else ⟨k - 2, by omega⟩

/-- The place of an edge in the zigzag: `0`, `1`, `2` for its three edges. -/
def zigPlace (e₀ : Fin c) (k : Fin (c + 2)) : Fin 3 :=
  if (k : ℕ) ≤ e₀ then 0 else if (k : ℕ) = e₀ + 1 then 1 else 2

/-- The directions of the edges after the edge `e₀` is replaced by a zigzag: the middle edge
of the zigzag runs against `e₀`. -/
def zigUp (up : Fin c → Bool) (e₀ : Fin c) (k : Fin (c + 2)) : Bool :=
  if (k : ℕ) = e₀ + 1 then !up e₀ else up (zigCollapse e₀ k)

/-- The edge `k` is one of the three edges of the zigzag. -/
def InZig (e₀ : Fin c) (k : Fin (c + 2)) : Prop :=
  (e₀ : ℕ) ≤ k ∧ (k : ℕ) ≤ e₀ + 2

section zig

variable (e₀ : Fin c)

/-- Away from the zigzag the collapse of the edges is injective. -/
theorem zigCollapse_eq_iff_of_not_inZig {k : Fin (c + 2)} (hk : ¬InZig e₀ k)
    (x : Fin (c + 2)) : zigCollapse e₀ x = zigCollapse e₀ k ↔ x = k := by
  have hk' : (k : ℕ) < e₀ ∨ (e₀ : ℕ) + 2 < k := by
    unfold InZig at hk
    omega
  unfold zigCollapse
  rcases hk' with hk' | hk'
  · rw [dif_pos (le_of_lt hk')]
    split_ifs <;> simp only [Fin.ext_iff] <;> constructor <;> intro h <;> omega
  · rw [dif_neg (show ¬(k : ℕ) ≤ e₀ by omega),
      dif_neg (show ¬(k : ℕ) ≤ e₀ + 2 by omega)]
    split_ifs <;> simp only [Fin.ext_iff] <;> constructor <;> intro h <;> omega

/-- The edges that collapse to the edge `e₀` are the edges of the zigzag. -/
theorem zigCollapse_eq_self_iff (x : Fin (c + 2)) : zigCollapse e₀ x = e₀ ↔ InZig e₀ x := by
  unfold zigCollapse InZig
  split_ifs <;> simp only [Fin.ext_iff] <;> constructor <;> intro h <;>
    first | omega | trivial

/-- The place of an edge of the zigzag. -/
theorem zigPlace_eq_iff {x : Fin (c + 2)} (hx : InZig e₀ x) (i : Fin 3) :
    zigPlace e₀ x = i ↔ (x : ℕ) = e₀ + i := by
  unfold InZig at hx
  unfold zigPlace
  have hi := i.2
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    constructor <;> intro h <;> omega

/-- The feet on an edge of a word made of three parts. -/
theorem feet_three {α : Type*} [DecidableEq α] (k : α) (u z v : List (α × α)) :
    feet k (u ++ z ++ v) 0 =
      feet k u 0 ++ feet k z u.length ++ feet k v (u.length + z.length) := by
  rw [feet_append, feet_append, List.length_append, zero_add, zero_add]

/-- The feet on an edge of the outer word, with the chords below the zigzag renumbered. -/
theorem feet_outer_map {α : Type*} [DecidableEq α] (e : α) (u v : List (α × α)) (b : ℕ) :
    (feet e (u ++ v) 0).map (fun j => if j < u.length then j else j + b) =
      feet e u 0 ++ feet e v (u.length + b) := by
  rw [feet_append, List.map_append, zero_add]
  congr 1
  · have h : ∀ j ∈ feet e u 0, (fun j => if j < u.length then j else j + b) j = j := by
      intro j hj
      have := (mem_feet_lt e u 0 hj).2
      simp only
      rw [if_pos (by omega)]
    rw [List.map_congr_left h, List.map_id']
  · have h1 := feet_add e v 0 u.length
    have h2 := feet_add e v 0 (u.length + b)
    rw [zero_add] at h1 h2
    rw [h1, h2, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    rw [if_neg (by omega)]
    omega

/-- A concatenation over a list depends only on the values on the list. -/
theorem flatMap_congr_mem {ι : Type*} (l : List ι) (f g : ι → List ℕ)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

/-- The Gauss word of a word on the curve with a zigzag, made of chords above the
zigzag, chords among its three edges and chords below it: the feet of the chords of the zigzag
form one block, which is the Gauss word of the closed zigzag, and the other feet form the Gauss
word of the outer chords on the curve without the zigzag. -/
theorem circleWord_zigzag (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) + 2 else e₀)
    (hz : ∀ q ∈ z, q.1 ≠ q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 ≠ q.2 ∧ ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k →
      (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) :
    ∃ A B : List ℕ,
      (circleWord (zigUp up e₀) (u ++ z ++ v).get).map Fin.val =
        A ++ (circleWord ![up e₀, !up e₀, up e₀]
          (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val)
          ++ B ∧
      (circleWord up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get).map
          (fun j => if j.val < u.length then j.val else j.val + z.length) = A ++ B := by
  -- the edge lists of the outer word and of the word with the zigzag
  let C : Fin (c + 2) × Fin (c + 2) → Fin c × Fin c :=
    Prod.map (zigCollapse e₀) (zigCollapse e₀)
  let P : Fin c → List ℕ := fun e =>
    dirList (up e) (feet e (u.map C) 0 ++ feet e (v.map C) (u.length + z.length))
  let Q : Fin (c + 2) → List ℕ := fun k =>
    dirList (zigUp up e₀ k) (feet k u 0 ++ feet k z u.length ++ feet k v (u.length + z.length))
  have hP : (circleWord up ((u ++ v).map C).get).map
      (fun j => if j.val < u.length then j.val else j.val + z.length) =
      (List.finRange c).flatMap P := by
    rw [circleWord_map up ((u ++ v).map C) (fun j => if j < u.length then j else j + z.length)]
    congr 1
    funext e
    have h := feet_outer_map e (u.map C) (v.map C) z.length
    rw [List.length_map] at h
    rw [dirList_map, List.map_append, h]
  have hQ : (circleWord (zigUp up e₀) (u ++ z ++ v).get).map Fin.val =
      (List.finRange (c + 2)).flatMap Q := by
    refine (circleWord_map (zigUp up e₀) (u ++ z ++ v) id).trans ?_
    congr 1
    funext k
    rw [List.map_id, feet_three]
  -- the three edges of the zigzag
  let E0 : Fin (c + 2) := ⟨e₀, by omega⟩
  let E1 : Fin (c + 2) := ⟨e₀ + 1, by omega⟩
  let E2 : Fin (c + 2) := ⟨e₀ + 2, by omega⟩
  have hI0 : InZig e₀ E0 := ⟨le_refl _, Nat.le_add_right _ _⟩
  have hI1 : InZig e₀ E1 := ⟨Nat.le_add_right _ _, by simp [E1]⟩
  have hI2 : InZig e₀ E2 := ⟨Nat.le_add_right _ _, le_refl _⟩
  -- the block of the zigzag
  have hzi : ∀ (i : Fin 3) (Ei : Fin (c + 2)), (Ei : ℕ) = e₀ + i →
      (feet i (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) 0).map (fun j => u.length + j) =
        feet Ei z u.length := by
    intro i Ei hEi
    have h1 := feet_add i (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) 0 u.length
    rw [zero_add] at h1
    have h2 : (fun j => u.length + j) = (· + u.length) := by
      funext j
      omega
    rw [h2, ← h1]
    refine feet_map (zigPlace e₀) Ei i z u.length fun q hq => ?_
    obtain ⟨-, hq1, hq2⟩ := hz q hq
    rw [zigPlace_eq_iff e₀ hq1, zigPlace_eq_iff e₀ hq2, Fin.ext_iff, Fin.ext_iff, hEi]
  have hZ : (circleWord ![up e₀, !up e₀, up e₀]
      (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val) =
      dirList (up e₀) (feet E0 z u.length) ++ dirList (!up e₀) (feet E1 z u.length) ++
        dirList (up e₀) (feet E2 z u.length) := by
    rw [circleWord_map _ _ (fun j => u.length + j)]
    have h3 : List.finRange 3 = [0, 1, 2] := rfl
    rw [h3]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dirList_map]
    rw [hzi 0 E0 rfl, hzi 1 E1 rfl, hzi 2 E2 rfl, List.append_assoc]
    rfl
  -- the edges away from the zigzag
  have hnz : ∀ k, ¬InZig e₀ k → Q k = P (zigCollapse e₀ k) := by
    intro k hk
    have hup : zigUp up e₀ k = up (zigCollapse e₀ k) := by
      unfold zigUp
      rw [if_neg]
      unfold InZig at hk
      omega
    have hzk : feet k z u.length = [] := by
      refine feet_eq_nil k z _ fun q hq => ?_
      obtain ⟨-, h1, h2⟩ := hz q hq
      rintro (rfl | rfl)
      · exact hk h1
      · exact hk h2
    have huk : ∀ (l : List (Fin (c + 2) × Fin (c + 2))) (off : ℕ),
        feet (zigCollapse e₀ k) (l.map C) off = feet k l off := fun l off =>
      feet_map (zigCollapse e₀) k (zigCollapse e₀ k) l off fun q _ => by
        rw [zigCollapse_eq_iff_of_not_inZig e₀ hk, zigCollapse_eq_iff_of_not_inZig e₀ hk]
    simp only [Q, P]
    rw [hup, hzk, huk, huk, List.append_nil]
  -- the directions of the edges of the zigzag
  have hup0 : zigUp up e₀ E0 = up e₀ := by
    unfold zigUp
    rw [if_neg (by simp [E0]), (zigCollapse_eq_self_iff e₀ E0).2 hI0]
  have hup1 : zigUp up e₀ E1 = !up e₀ := by
    unfold zigUp
    rw [if_pos rfl]
  have hup2 : zigUp up e₀ E2 = up e₀ := by
    unfold zigUp
    rw [if_neg (by simp [E2]), (zigCollapse_eq_self_iff e₀ E2).2 hI2]
  -- the feet on the zigzag of a list of chords that meet it in one end edge only
  have hend : ∀ (l : List (Fin (c + 2) × Fin (c + 2))) (t : ℕ),
      (∀ q ∈ l, ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k → (k : ℕ) = t) →
      (∀ (T : Fin (c + 2)), InZig e₀ T → (T : ℕ) = t → ∀ off,
        feet e₀ (l.map C) off = feet T l off) ∧
      ∀ (E : Fin (c + 2)), InZig e₀ E → (E : ℕ) ≠ t → ∀ off, feet E l off = [] := by
    intro l t hl
    refine ⟨fun T hT hTt off => ?_, fun E hE hne off => ?_⟩
    · refine feet_map (zigCollapse e₀) T e₀ l off fun q hq => ?_
      rw [zigCollapse_eq_self_iff, zigCollapse_eq_self_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl (Fin.ext ((hl q hq q.1 (Or.inl rfl) h).trans hTt.symm))
        · exact Or.inr (Fin.ext ((hl q hq q.2 (Or.inr rfl) h).trans hTt.symm))
      · rintro (h | h)
        · exact Or.inl (h ▸ hT)
        · exact Or.inr (h ▸ hT)
    · refine feet_eq_nil E l off fun q hq => ?_
      rintro (h | h)
      · exact hne (hl q hq E (Or.inl h.symm) hE)
      · exact hne (hl q hq E (Or.inr h.symm) hE)
  -- the three edges of the zigzag together
  have hzig : ∃ X Y : List ℕ,
      Q E0 ++ Q E1 ++ Q E2 = X ++ (circleWord ![up e₀, !up e₀, up e₀]
        (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get).map (fun j => u.length + j.val)
        ++ Y ∧ P e₀ = X ++ Y := by
    rw [hZ]
    simp only [Q, P, hup0, hup1, hup2]
    cases hb : up e₀
    · obtain ⟨huT, huN⟩ := hend u e₀ fun q hq k hk hkz => by
        have := (hu q hq).2 k hk hkz
        rwa [hb, if_neg (by simp)] at this
      obtain ⟨hvT, hvN⟩ := hend v (e₀ + 2) fun q hq k hk hkz => by
        have := (hv q hq).2 k hk hkz
        rwa [hb, if_neg (by simp)] at this
      refine ⟨feet E0 u 0, feet E2 v (u.length + z.length), ?_, ?_⟩
      · rw [hvN E0 hI0 (by simp [E0]), huN E1 hI1 (by simp [E1]), hvN E1 hI1 (by simp [E1]),
          huN E2 hI2 (by simp [E2])]
        simp [dirList]
      · rw [huT E0 hI0 rfl, hvT E2 hI2 rfl]
        simp [dirList]
    · obtain ⟨huT, huN⟩ := hend u (e₀ + 2) fun q hq k hk hkz => by
        have := (hu q hq).2 k hk hkz
        rwa [hb, if_pos rfl] at this
      obtain ⟨hvT, hvN⟩ := hend v e₀ fun q hq k hk hkz => by
        have := (hv q hq).2 k hk hkz
        rwa [hb, if_pos rfl] at this
      refine ⟨(feet E0 v (u.length + z.length)).reverse, (feet E2 u 0).reverse, ?_, ?_⟩
      · rw [huN E0 hI0 (by simp [E0]), huN E1 hI1 (by simp [E1]), hvN E1 hI1 (by simp [E1]),
          hvN E2 hI2 (by simp [E2])]
        simp [dirList]
      · rw [huT E2 hI2 rfl, hvT E0 hI0 rfl]
        simp [dirList]
  obtain ⟨X, Y, hXY, hPe⟩ := hzig
  -- the edges by their numbers
  let G₂ : ℕ → List ℕ := fun n => if h : n < c + 2 then Q ⟨n, h⟩ else []
  let G₀ : ℕ → List ℕ := fun n => if h : n < c then P ⟨n, h⟩ else []
  obtain ⟨r, hr⟩ : ∃ r, c = e₀ + 1 + r := ⟨c - 1 - e₀, by omega⟩
  have hR2 : List.range (c + 2) =
      List.range e₀ ++ [(e₀ : ℕ), e₀ + 1, e₀ + 2] ++
        (List.range r).map (fun i => (e₀ : ℕ) + 3 + i) := by
    have h : c + 2 = e₀ + 3 + r := by omega
    rw [h, range_split_three]
  have hR0 : List.range c =
      List.range e₀ ++ [(e₀ : ℕ)] ++ (List.range r).map (fun i => (e₀ : ℕ) + 1 + i) := by
    rw [congrArg List.range hr, range_split_one]
  have hbefore : (List.range e₀).flatMap G₂ = (List.range e₀).flatMap G₀ := by
    refine flatMap_congr_mem _ _ _ fun n hn => ?_
    have hn' : n < e₀ := List.mem_range.1 hn
    have h2 : n < c + 2 := by omega
    have h0 : n < c := by omega
    simp only [G₂, G₀, dif_pos h2, dif_pos h0]
    rw [hnz ⟨n, h2⟩ (by unfold InZig; simp; omega)]
    congr 1
    unfold zigCollapse
    rw [dif_pos (by simp; omega)]
  have hafter : ((List.range r).map (fun i => (e₀ : ℕ) + 3 + i)).flatMap G₂ =
      ((List.range r).map (fun i => (e₀ : ℕ) + 1 + i)).flatMap G₀ := by
    rw [List.flatMap_map, List.flatMap_map]
    refine flatMap_congr_mem _ _ _ fun i hi => ?_
    have hi' : i < r := List.mem_range.1 hi
    have h2 : (e₀ : ℕ) + 3 + i < c + 2 := by omega
    have h0 : (e₀ : ℕ) + 1 + i < c := by omega
    simp only [G₂, G₀, dif_pos h2, dif_pos h0]
    rw [hnz ⟨e₀ + 3 + i, h2⟩ (by unfold InZig; simp; omega)]
    congr 1
    unfold zigCollapse
    rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
    exact Fin.ext (by simp; omega)
  have hmid : [(e₀ : ℕ), e₀ + 1, e₀ + 2].flatMap G₂ = Q E0 ++ Q E1 ++ Q E2 := by
    have h0 : (e₀ : ℕ) < c + 2 := by omega
    have h1 : (e₀ : ℕ) + 1 < c + 2 := by omega
    have h2 : (e₀ : ℕ) + 2 < c + 2 := by omega
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, G₂, dif_pos h0, dif_pos h1,
      dif_pos h2, List.append_assoc]
    rfl
  refine ⟨(List.range e₀).flatMap G₀ ++ X,
    Y ++ ((List.range r).map (fun i => (e₀ : ℕ) + 1 + i)).flatMap G₀, ?_, ?_⟩
  · rw [hQ, finRange_flatMap, hR2, List.flatMap_append, List.flatMap_append, hbefore, hafter,
      hmid, hXY]
    simp only [List.append_assoc]
  · rw [hP, finRange_flatMap, hR0, List.flatMap_append, List.flatMap_append]
    have h0 : (e₀ : ℕ) < c := e₀.2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, G₀, dif_pos h0]
    rw [show (⟨(e₀ : ℕ), h0⟩ : Fin c) = e₀ from rfl, hPe]
    simp only [List.append_assoc]

end zig

end Invariance

end Kontsevich
