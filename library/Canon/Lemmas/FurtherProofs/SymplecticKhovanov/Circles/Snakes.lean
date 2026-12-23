/-
Dots of small arcs, and snakes round blocks of arcs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Same
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Words

/-!
# Dots and snakes

In a calculus of arcs with values in spaces with dots, half twists and snakes move the dots from
point to point.  The dots of the two ends of a small arc are opposite: with a snake next to the arc,
one end is carried round to the other.  A snake may enclose a block of arcs, and a small circle may
be moved to the left end of the line.

## Main results

* `SeidelSmith.ArcCalculus.Dots.dot_succ_left`, `SeidelSmith.ArcCalculus.Dots.dot_succ_right`: the
  dots of a small arc.
* `SeidelSmith.ArcCalculus.Dots.value_cup_arcs_left`,
  `SeidelSmith.ArcCalculus.Dots.value_cup_arcs_right`: snakes round a block.
* `SeidelSmith.ArcCalculus.Dots.value_cup_cup`: small circles.
-/

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F] {U V W : DottedSpace F} {g g' : ℕ → ℕ} {ε ε' : ℕ → F} {s t : ℤ}
  {p q : ℕ}

/-- Isomorphisms that rename the dots, one after the other. -/
theorem IsSame.trans_relabel {f : ℕ → ℕ} {η : ℕ → F} (h : U.IsSame (V.relabel g ε) 0)
    (h' : V.IsSame (W.relabel g' ε') 0) (hf : ∀ p, g' (g p) = f p)
    (hη : ∀ p, ε p * ε' (g p) = η p) : U.IsSame (W.relabel f η) 0 := by
  have h1 := h.trans (h'.relabel g ε)
  rwa [relabel_relabel, show g' ∘ g = f from funext hf, funext hη, add_zero] at h1

/-- The dots may be renamed by the identity. -/
theorem isSame_relabel {f : ℕ → ℕ} (hf : ∀ p, f p = p) : V.IsSame (V.relabel f 1) 0 := by
  obtain rfl : id = f := funext fun p => (hf p).symm
  simpa [relabel] using IsSame.refl V

/-- Isomorphic spaces have opposite dots at the same points. -/
theorem IsSame.dot_eq_neg_iff (h : V.IsSame W s) : V.dot p = -V.dot q ↔ W.dot p = -W.dot q := by
  obtain ⟨e, -, hd⟩ := h
  refine ⟨fun h => LinearMap.ext fun y => ?_, fun h => LinearMap.ext fun x => e.injective ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hd, h, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hd]
  · rw [hd, h, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hd]

/-- Opposite dots, after a renaming on the left. -/
theorem IsSame.dot_iff_of_relabel_left (h : (V.relabel g 1).IsSame W s) :
    V.dot (g p) = -V.dot (g q) ↔ W.dot p = -W.dot q := by
  have h1 := h.dot_eq_neg_iff (p := p) (q := q)
  change (1 : F) • V.dot (g p) = -((1 : F) • V.dot (g q)) ↔ _ at h1
  rwa [one_smul, one_smul] at h1

/-- Opposite dots, after a renaming on the right. -/
theorem IsSame.dot_iff_of_relabel (h : V.IsSame (W.relabel g ε) s) :
    V.dot p = -V.dot q ↔ ε p • W.dot (g p) = -(ε q • W.dot (g q)) :=
  h.dot_eq_neg_iff

end DottedSpace

open SymplecticKhovanov.ArcWord

namespace ArcCalculus.Dots

variable {Obj T : Type*} {S : ArcCalculus Obj T} {F : Type} [Field F] (D : S.Dots F) {A B : Obj}
  {i j p q : ℕ} {b : Bool} {u : List ℕ}

/-- A half twist on the left is the opposite one on the right; the dots of its points are exchanged.
-/
theorem dot_twist_iff {p' q' : ℕ} (hs : S.size A = S.size B) (hj : j + 2 ≤ 2 * S.size A)
    (hp : Equiv.swap j (j + 1) p = p') (hq : Equiv.swap j (j + 1) q = q') :
    (D.value (S.twist j b A) B).dot p' = -(D.value (S.twist j b A) B).dot q' ↔
      (D.value A (S.twist j (!b) B)).dot p = -(D.value A (S.twist j (!b) B)).dot q := by
  subst hp hq
  have h := (D.value_twist (j := j) (b := b) (A := A) (B := S.twist j (!b) B) (by simpa using hs)
    hj).dot_iff_of_relabel_left (p := p) (q := q)
  have h1 := S.twist_not (j := j) (b := !b) (A := B) (by omega)
  rw [Bool.not_not] at h1
  rwa [h1] at h

/-- The arc in the next gap, as the small arc moved past a point by two half twists. -/
theorem _root_.SeidelSmith.ArcCalculus.twist_twist_cup_succ (S : ArcCalculus Obj T) (b : Bool)
    (hi : i < 2 * S.size A) :
    S.twist (i + 1) b (S.twist i b (S.cup (i + 1) A)) = S.cup i A := by
  have h1 := S.twist_not (j := i) (b := !b) (A := S.twist (i + 1) (!b) (S.cup i A)) (by simp; omega)
  have h2 := S.twist_not (j := i + 1) (b := !b) (A := S.cup i A) (by simp; omega)
  rw [Bool.not_not] at h1 h2
  rw [S.cup_succ (!b) hi, h1, h2]

/-- The dots of the point after a snake and of the point before it. -/
theorem dot_snake_iff {V W : DottedSpace F} {s : ℤ}
    (h : W.IsSame (V.relabel (collapse (j + 1) 0) (collapseSign F (j + 1))) s) :
    W.dot (j + 3) = -W.dot j ↔ V.dot (j + 1) = -V.dot j := by
  rw [h.dot_iff_of_relabel, show collapse (j + 1) 0 (j + 3) = j + 1 by simp [collapse],
    show collapse (j + 1) 0 j = j by simp [collapse],
    show collapseSign F (j + 1) (j + 3) = 1 from if_neg (by omega),
    show collapseSign F (j + 1) j = 1 from if_neg (by omega), one_smul, one_smul]

/-- The dots of the first two points of a snake are opposite. -/
theorem dot_snake {V W : DottedSpace F} {s : ℤ}
    (h : W.IsSame (V.relabel (collapse i 0) (collapseSign F i)) s) :
    W.dot (i + 1) = -W.dot i ∧ W.dot (i + 1) = -W.dot (i + 2) := by
  rw [h.dot_iff_of_relabel, h.dot_iff_of_relabel,
    show collapse i 0 i = i by simp [collapse], show collapse i 0 (i + 1) = i by simp [collapse],
    show collapse i 0 (i + 2) = i by simp [collapse],
    show collapseSign F i (i + 1) = -1 from if_pos rfl,
    show collapseSign F i (i + 2) = 1 from if_neg (by omega),
    show collapseSign F i i = 1 from if_neg (by omega), neg_smul]
  exact ⟨rfl, rfl⟩

/-- **The dots of a small arc on the left** are opposite. -/
theorem dot_succ_left (hA : 1 ≤ S.size A) (hB : S.size B = S.size A + 1) (hj : j ≤ 2 * S.size A) :
    (D.value (S.cup j A) B).dot (j + 1) = -(D.value (S.cup j A) B).dot j := by
  have hC : S.size (S.cup j A) = S.size A + 1 := S.size_cup _ _
  have hC' : S.cup j (S.cup j A) = S.cup (j + 2) (S.cup j A) := S.cup_cup le_rfl hj
  set C := S.cup j A
  -- a snake next to the arc
  rw [← dot_snake_iff (D.value_cup_left (i := j + 1) (A := C) (B := B) (by omega) (by omega)),
    S.cup_succ true (by omega)]
  -- one end is carried round the snake
  have hne : ∀ {k : ℕ}, k + 1 < j + 3 → Equiv.swap k (k + 1) (j + 3) = j + 3 := fun h =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [D.dot_twist_iff (by simp; omega) (by simp; omega) (hne (by omega))
      (Equiv.swap_apply_right j (j + 1)),
    D.dot_twist_iff (by simp; omega) (by simp; omega) (hne (by omega))
      (Equiv.swap_apply_right (j + 1) (j + 2)), hC',
    ← S.cup_twist_left (i := j + 2) le_rfl (by omega),
    ← (D.value_turn (i := j + 2) (b := true) (by omega) (by simp; omega)
      (by omega)).dot_eq_neg_iff,
    D.dot_twist_iff (by simp; omega) (by simp; omega) (Equiv.swap_apply_left (j + 2) (j + 3))
      (Equiv.swap_apply_right (j + 2) (j + 3)),
    S.twist_twist_cup_succ (i := j + 1) (!true) (by simp; omega)]
  exact (dot_snake (D.value_cup_right (i := j + 1) (by simp; omega) (by omega))).2

/-- **The dots of a small arc on the right** are opposite. -/
theorem dot_succ_right (hA : 1 ≤ S.size A) (hB : S.size B = S.size A + 1)
    (hj : j ≤ 2 * S.size A) :
    (D.value B (S.cup j A)).dot (j + 1) = -(D.value B (S.cup j A)).dot j := by
  have hC : S.size (S.cup j A) = S.size A + 1 := S.size_cup _ _
  have hC' : S.cup j (S.cup j A) = S.cup (j + 2) (S.cup j A) := S.cup_cup le_rfl hj
  set C := S.cup j A
  -- a snake next to the arc
  rw [← dot_snake_iff (D.value_cup_right (i := j + 1) (A := B) (B := C) (by omega) (by omega)),
    S.cup_succ (i := j) (A := C) true (by omega)]
  -- one end is carried round the snake
  have hne : Equiv.swap j (j + 1) (j + 3) = j + 3 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hne' : Equiv.swap (j + 2) (j + 3) (j + 1) = j + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [← Bool.not_false, ← D.dot_twist_iff (b := false) (by simp; omega) (by simp; omega) hne
      (Equiv.swap_apply_left j (j + 1)), hC', ← S.cup_twist_left (i := j + 2) le_rfl (by omega),
    ← (D.value_turn (i := j + 2) (b := false) (by simp; omega) (by simp; omega)
      (by simp; omega)).dot_eq_neg_iff,
    D.dot_twist_iff (by simp; omega) (by simp; omega) (Equiv.swap_apply_left (j + 2) (j + 3)) hne',
    S.twist_twist_cup_succ (i := j + 1) _ (by omega)]
  exact (dot_snake (D.value_cup_right (i := j + 1) (by simp; omega) (by simp; omega))).1

/-- **Small circles.** A small circle goes to the left end. -/
theorem value_cup_cup (hs : S.size A = S.size B) (hj : j ≤ 2 * S.size A) :
    (D.value (S.cup j A) (S.cup j B)).IsSame
      ((D.value (S.cup 0 A) (S.cup 0 B)).relabel (moveOut j) 1) 0 := by
  induction j with
  | zero => exact DottedSpace.isSame_relabel fun p => by unfold moveOut; split_ifs <;> omega
  | succ j ih =>
    have h1 := D.value_twist_twist (j := j) (b := true) (A := S.twist (j + 1) true (S.cup j A))
      (B := S.twist (j + 1) true (S.cup j B)) (by simpa using hs) (by simp; omega)
    have h2 := D.value_twist_twist (j := j + 1) (b := true) (A := S.cup j A) (B := S.cup j B)
      (by simpa using hs) (by simp; omega)
    rw [S.cup_succ true (by omega), S.cup_succ true (by omega)]
    refine h1.trans_relabel (h2.trans_relabel (ih (by omega)) (fun _ => rfl) fun _ => rfl)
      (fun p => ?_) fun _ => by simp
    simp only [Equiv.swap_apply_def, moveOut]
    split_ifs <;> omega

/-- A small arc on the one side passes the points that two points pass on the other side. -/
theorem isSame_cup_pull {v : Obj → Obj → DottedSpace F} {l : ℕ}
    (hv : ∀ {j A B}, S.size A = S.size B → j + 2 ≤ 2 * S.size A →
      (v (S.twist j b A) (S.twist j b B)).IsSame ((v A B).relabel (Equiv.swap j (j + 1)) 1) 0)
    (hs : S.size B = S.size A + 1) (hl : j + l ≤ 2 * S.size A) :
    (v (S.cup j A) (S.pull (j + 1) b l (S.pull j b l B))).IsSame
      ((v (S.cup (j + l) A) B).relabel (fun p =>
        if p < j then p else if p ≤ j + 1 then p + l else if p ≤ j + 1 + l then p - 2 else p) 1)
      0 := by
  induction l generalizing B with
  | zero => exact DottedSpace.isSame_relabel fun p => by split_ifs <;> omega
  | succ l ih =>
    have h1 := hv (j := j + l + 1) (A := S.twist (j + l) b (S.cup (j + l + 1) A))
      (B := S.twist (j + l) b B) (by simp [hs]) (by simp; omega)
    have h2 := hv (j := j + l) (A := S.cup (j + l + 1) A) (B := B) (by simp [hs]) (by simp; omega)
    rw [S.twist_twist_cup_succ b (by omega)] at h1
    rw [ArcCalculus.pull, ArcCalculus.pull, S.twist_pull (by omega) (by simp; omega),
      show j + 1 + l = j + l + 1 by omega]
    refine (ih (by simpa using hs) (by omega)).trans_relabel
      (h1.trans_relabel h2 (fun _ => rfl) fun _ => rfl) (fun p => ?_) fun _ => by simp
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A snake round a block, for either order of the pair. -/
theorem isSame_cup_arcs {v : Obj → Obj → DottedSpace F}
    (hv : ∀ {j b A B}, S.size A = S.size B → j + 2 ≤ 2 * S.size A →
      (v (S.twist j b A) (S.twist j b B)).IsSame ((v A B).relabel (Equiv.swap j (j + 1)) 1) 0)
    (hc : ∀ {i A B}, S.size A = S.size B → i < 2 * S.size A →
      (v (S.cup i A) (S.cup (i + 1) B)).IsSame
        ((v A B).relabel (collapse i 0) (collapseSign F i)) 0)
    (hu : IsBlock j u) (hs : S.size A = S.size B + u.length) (hj : j < 2 * S.size B) :
    (v (S.cup j A) (S.arcs (u.map (· + 2)) (S.cup (j + 1) B))).IsSame
      ((v A (S.arcs u B)).relabel (collapse j u.length) (collapseSign F j)) 0 := by
  rw [show u.map (· + 2) = (u.map (· + 1)).map (· + 1) by simp,
    S.arcs_succ (isBlock_map_add hu 1) true (by simp; omega), S.arcs_succ hu true (by simp; omega),
    List.length_map, S.arcs_cup hu (by omega) (by omega), Nat.add_right_comm]
  refine (isSame_cup_pull hv (by simp; omega) (by omega)).trans_relabel
    (hc (by simpa using hs) (by omega)) (fun p => ?_) fun p => ?_
  · simp only [collapse]
    split_ifs <;> omega
  · simp only [collapseSign, Pi.one_apply, one_mul]
    split_ifs <;> first | rfl | omega

/-- **A snake round a block**, the block on the right. -/
theorem value_cup_arcs_left (hu : IsBlock j u) (hs : S.size A = S.size B + u.length)
    (hj : j < 2 * S.size B) :
    (D.value (S.cup j A) (S.arcs (u.map (· + 2)) (S.cup (j + 1) B))).IsSame
      ((D.value A (S.arcs u B)).relabel (collapse j u.length) (collapseSign F j)) 0 :=
  isSame_cup_arcs D.value_twist_twist D.value_cup_left hu hs hj

/-- **A snake round a block**, the block on the left. -/
theorem value_cup_arcs_right (hu : IsBlock j u) (hs : S.size B = S.size A + u.length)
    (hj : j < 2 * S.size A) :
    (D.value (S.arcs (u.map (· + 2)) (S.cup (j + 1) A)) (S.cup j B)).IsSame
      ((D.value (S.arcs u A) B).relabel (collapse j u.length) (collapseSign F j)) 0 :=
  isSame_cup_arcs (v := fun A B => D.value B A)
    (fun hs hj => D.value_twist_twist hs.symm (hs ▸ hj))
    (fun hs hi => D.value_cup_right hs.symm (hs ▸ hi)) hu hs hj

end ArcCalculus.Dots

end SeidelSmith
