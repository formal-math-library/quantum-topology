/-
Zigzags of several parallel strings in lists of slices.
-/
import Canon.Lemmas.GJS.WordBasics
import Canon.Lemmas.PlanarAlgebra.Isotopy

/-!
# Zigzags of parallel strings

A list of slices whose first points on the lower edge are led around nested caps on its left and
back through nested cups is isotopic to the list itself, and likewise for the first points of
its upper edge.  Nested loops can be removed one at a time.
-/

namespace PlanarAlgebraB.GJS

universe u

variable {L : ℕ → Type u}

/-- Nested caps, the outermost split off. -/
theorem capsN_succ (p m : ℕ) :
    (capsN p (m + 1) : List (Slice L)) = Slice.cap p :: capsN (p + 1) m := by
  simp only [capsN, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  show Slice.cap (p + (j + 1)) = Slice.cap (p + 1 + j)
  rw [Nat.add_right_comm, Nat.add_assoc p j 1]

/-- Nested cups, the innermost split off. -/
theorem cupsN_succ (p m : ℕ) :
    (cupsN p (m + 1) : List (Slice L)) = Slice.cup (p + m) :: cupsN p m := by
  simp [cupsN, List.range_succ]

/-- Nested caps moved to the right. -/
theorem map_shift_capsN (i p m : ℕ) :
    ((capsN p m).map (Slice.shift i) : List (Slice L)) = capsN (i + p) m := by
  simp only [capsN, List.map_map]
  apply List.map_congr_left
  intro j _
  show Slice.cap (i + (p + j)) = Slice.cap (i + p + j)
  rw [Nat.add_assoc]

/-- A list of slices moved `2 * d` strings to the right is valid for the same shading. -/
theorem valid_map_shift_two_mul {s : Bool} {a b : ℕ} {t : List (Slice L)} (ht : Valid s a t b)
    (d : ℕ) : Valid s (a + 2 * d) (t.map (Slice.shift (2 * d))) (b + 2 * d) := by
  have h := valid_shift_even (even_two_mul d) ht
  rwa [Nat.add_comm (2 * d) a, Nat.add_comm (2 * d) b] at h

/-- The zigzag of `d` parallel strings with the caps on the left: nested caps whose right legs
are joined by nested cups to the `d` strings on their right may be removed. -/
theorem isotopic_capsN_cupsN_right {s : Bool} {a b : ℕ} (d p : ℕ) (u v : List (Slice L))
    (hw : Valid s a (u ++ (capsN p d ++ cupsN (p + d) d) ++ v) b) :
    IsotopicB s a b (u ++ (capsN p d ++ cupsN (p + d) d) ++ v) (u ++ v) := by
  induction d generalizing p with
  | zero =>
    have e : u ++ ((capsN p 0 : List (Slice L)) ++ cupsN (p + 0) 0) ++ v = u ++ v := by
      simp [capsN, cupsN]
    rw [e]
    exact Relation.EqvGen.refl _
  | succ d ih =>
    have e₁ : u ++ ((capsN p (d + 1) : List (Slice L)) ++ cupsN (p + (d + 1)) (d + 1)) ++ v =
        (u ++ [Slice.cap p]) ++ ((capsN (p + 1) d).map (Slice.shift 0) ++
          [(0 + (p + 1 + 0 + 2 * d) + 0, Sum.inl false)]) ++ (cupsN (p + 1 + d) d ++ v) := by
      rw [capsN_succ, cupsN_succ, map_shift_zero]
      have e' : p + (d + 1) = p + 1 + d := by omega
      have e'' : 0 + (p + 1 + 0 + 2 * d) + 0 = p + 1 + d + d := by omega
      rw [e', e'']
      simp [Slice.cup]
    rw [e₁] at hw ⊢
    have h₁ := IsotopicB.block_up (capsN (p + 1) d) 0 0 (Sum.inl false)
      (valid_capsN (shade s 0) (p + 1) d 0) (u ++ [Slice.cap p]) (cupsN (p + 1 + d) d ++ v) hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : (u ++ [Slice.cap p]) ++ ((0 + (p + 1 + 0) + 0, Sum.inl false) ::
        (capsN (p + 1) d).map (Slice.shift 0)) ++ (cupsN (p + 1 + d) d ++ v) =
        u ++ [Slice.cap p, Slice.cup (p + 1)] ++
          (capsN (p + 1) d ++ cupsN (p + 1 + d) d ++ v) := by
      rw [map_shift_zero]
      simp [Slice.cup]
    rw [e₂] at h₁ hw₁
    have h₂ := IsotopicB.of_snake ⟨p, Or.inl rfl⟩ hw₁
    have hw₂ := (IsotopicB.valid_iff h₂).1 hw₁
    have e₃ : u ++ ((capsN (p + 1) d : List (Slice L)) ++ cupsN (p + 1 + d) d ++ v) =
        u ++ (capsN (p + 1) d ++ cupsN (p + 1 + d) d) ++ v := by
      simp
    rw [e₃] at h₂ hw₂
    exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.trans _ _ _ h₂ (ih (p + 1) hw₂))

/-- The zigzag of `d` parallel strings with the caps on the right: nested caps whose left legs
are joined by nested cups to the `d` strings on their left may be removed. -/
theorem isotopic_capsN_cupsN_left {s : Bool} {c : ℕ} (d p : ℕ) (hc : p + d ≤ c) :
    IsotopicB s c c (capsN (p + d) d ++ cupsN p d : List (Slice L)) [] := by
  obtain ⟨r, rfl⟩ : ∃ r, c = p + r := ⟨c - p, by omega⟩
  induction d with
  | zero => exact Relation.EqvGen.refl _
  | succ d ih =>
    have hcaps : Valid (L := L) s (p + r) (capsN (p + d) d) (p + r + 2 * d) := by
      have h := valid_capsN (L := L) s (p + d) d (r - d)
      have e : p + d + (r - d) = p + r := by omega
      rwa [e] at h
    have hcups : Valid (L := L) s (p + r + 2 * d) (cupsN p d) (p + r) := valid_cupsN s p d r
    -- the list with the innermost cup moved above the inner caps
    have hw₁ : Valid (L := L) s (p + r) ([Slice.cap (p + d + 1)] ++
        (Slice.cup (p + d) :: (capsN 0 d).map (Slice.shift (p + d + 0 + 0))) ++ cupsN p d)
        (p + r) := by
      rw [map_shift_capsN]
      refine ⟨?_, ?_, ?_⟩
      · show p + d + 1 ≤ p + r
        omega
      · show p + d + 2 ≤ p + r - 0 + 2
        omega
      · have e : p + r - 0 + 2 - 2 + 0 = p + r := by omega
        have e' : p + d + 0 + 0 + 0 = p + d := by omega
        show Valid s (p + r - 0 + 2 - 2 + 0) (capsN (p + d + 0 + 0 + 0) d ++ cupsN p d) (p + r)
        rw [e, e']
        exact hcaps.append hcups
    have h₁ : IsotopicB s (p + r) (p + r)
        ([Slice.cap (p + d + 1)] ++
          (Slice.cup (p + d) :: (capsN 0 d).map (Slice.shift (p + d + 0 + 0))) ++ cupsN p d)
        ([Slice.cap (p + d + 1)] ++
          ((capsN 0 d).map (Slice.shift (p + d + 2 + 0)) ++ [Slice.cup (p + d)]) ++ cupsN p d) :=
      IsotopicB.block_down (capsN 0 d) (Slice.cup (p + d)) 0 [Slice.cap (p + d + 1)]
        (cupsN p d) hw₁
    have e₁ : [Slice.cap (p + d + 1)] ++
        ((capsN 0 d).map (Slice.shift (p + d + 2 + 0)) ++ [Slice.cup (p + d)]) ++ cupsN p d =
        (capsN (p + (d + 1)) (d + 1) ++ cupsN p (d + 1) : List (Slice L)) := by
      rw [map_shift_capsN, capsN_succ, cupsN_succ]
      have e' : p + d + 2 + 0 + 0 = p + (d + 1) + 1 := by omega
      rw [e']
      simp
      rfl
    rw [e₁] at h₁
    have e₃ : [Slice.cap (p + d + 1)] ++
        (Slice.cup (p + d) :: (capsN 0 d).map (Slice.shift (p + d + 0 + 0))) ++ cupsN p d =
        ([] : List (Slice L)) ++ [Slice.cap (p + d + 1), Slice.cup (p + d)] ++
          ((capsN 0 d).map (Slice.shift (p + d + 0 + 0)) ++ cupsN p d) := by
      simp
    rw [e₃] at h₁ hw₁
    have h₂ := IsotopicB.of_snake ⟨p + d, Or.inr rfl⟩ hw₁
    have e₂ : ([] : List (Slice L)) ++ ((capsN 0 d).map (Slice.shift (p + d + 0 + 0)) ++
        cupsN p d) = capsN (p + d) d ++ cupsN p d := by
      rw [map_shift_capsN]
      simp
    rw [e₂] at h₂
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁)
      (Relation.EqvGen.trans _ _ _ h₂ (ih (by omega)))

/-- The first `d` points of the lower edge of a list of slices led around a zigzag on the left:
`d` nested caps are put on the left of the list and nested cups join their right halves to the
first `d` points below the list. -/
theorem isotopic_zigzag_left {s : Bool} {a b d : ℕ} {t : List (Slice L)} (ht : Valid s a t b)
    (hd : d ≤ b) :
    IsotopicB s a b (capsN 0 d ++ t.map (Slice.shift (2 * d)) ++ cupsN d d) t := by
  have hcaps : Valid (L := L) s a (capsN 0 d) (a + 2 * d) := by
    have h := valid_capsN (L := L) s 0 d a
    rwa [Nat.zero_add] at h
  have hcups : Valid (L := L) s (b + 2 * d) (cupsN d d) b := by
    have h := valid_cupsN (L := L) s d d (b - d)
    have e : d + (b - d) = b := by omega
    rwa [e] at h
  have hc0 : Valid (L := L) s 0 (capsN 0 d) (2 * d) := by
    have h := valid_capsN (L := L) s 0 d 0
    rwa [Nat.zero_add, Nat.zero_add] at h
  have hw : Valid s a ([] ++ (capsN 0 d ++ t.map (Slice.shift (2 * d))) ++ cupsN d d) b := by
    rw [List.nil_append]
    exact (hcaps.append (valid_map_shift_two_mul ht d)).append hcups
  -- the caps move below the list
  have h₁ := IsotopicB.block_up_list (capsN 0 d) hc0 t [] (cupsN d d) hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  have e₁ : ([] : List (Slice L)) ++ (t.map (Slice.shift 0) ++ capsN 0 d) ++ cupsN d d =
      t ++ (capsN 0 d ++ cupsN (0 + d) d) ++ [] := by
    rw [map_shift_zero, Nat.zero_add]
    simp
  rw [e₁] at h₁ hw₁
  -- the zigzag below the list is removed
  have h₂ := isotopic_capsN_cupsN_right d 0 t [] hw₁
  rw [List.append_nil t] at h₂
  rw [List.nil_append] at h₁
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- The first `i` points of the upper edge of a list of slices led around a zigzag on the left:
`i` nested caps are put on the right of these points, the list acts on the right halves of the
caps, and nested cups join the points to the left halves. -/
theorem isotopic_zigzag_right {s : Bool} {a b i : ℕ} {t : List (Slice L)} (ht : Valid s a t b)
    (hi : i ≤ a) :
    IsotopicB s a b (capsN i i ++ t.map (Slice.shift (2 * i)) ++ cupsN 0 i) t := by
  have hcaps : Valid (L := L) s a (capsN i i) (a + 2 * i) := by
    have h := valid_capsN (L := L) s i i (a - i)
    have e : i + (a - i) = a := by omega
    rwa [e] at h
  have hcups : Valid (L := L) s (a + 2 * i) (cupsN 0 i) a := by
    have h := valid_cupsN (L := L) s 0 i a
    rwa [Nat.zero_add] at h
  have hc0 : Valid (L := L) s (2 * i) (cupsN 0 i) 0 := by
    have h := valid_cupsN (L := L) s 0 i 0
    rwa [Nat.zero_add, Nat.zero_add] at h
  have hw : Valid s a (capsN i i ++ (cupsN 0 i ++ t.map (Slice.shift 0)) ++ []) b := by
    rw [map_shift_zero, List.append_nil]
    exact hcaps.append (hcups.append ht)
  -- the cups move above the list
  have h₁ := IsotopicB.block_up_list (cupsN 0 i) hc0 t (capsN i i) [] hw
  have e₁ : capsN i i ++ (cupsN 0 i ++ t.map (Slice.shift 0)) ++ [] =
      (capsN (0 + i) i ++ cupsN 0 i) ++ t := by
    rw [map_shift_zero, Nat.zero_add]
    simp
  have e₂ : capsN i i ++ (t.map (Slice.shift (2 * i)) ++ cupsN 0 i) ++ [] =
      capsN i i ++ t.map (Slice.shift (2 * i)) ++ cupsN 0 i := by
    simp
  rw [e₁, e₂] at h₁
  -- the zigzag above the list is removed
  have h₂ := (isotopic_capsN_cupsN_left (L := L) (s := s) i 0
    (by omega : 0 + i ≤ a)).append_right ht
  rw [List.nil_append] at h₂
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₂

/-- A list of slices on the far left and a list of slices on its right may exchange
heights. -/
theorem isotopic_shift_comm {s : Bool} {a b a' b' : ℕ} {t r : List (Slice L)}
    (ht : Valid s a t b) (hr : Valid (shade s b) a' r b') :
    IsotopicB s (a + a') (b + b') (t ++ r.map (Slice.shift b)) (r.map (Slice.shift a) ++ t) := by
  have hw : Valid s (a + a') ([] ++ (t ++ r.map (Slice.shift b)) ++ []) (b + b') := by
    rw [List.nil_append, List.append_nil]
    exact (ht.add_right a').append (hr.shift 0)
  have h := IsotopicB.block_up_list t ht r [] [] hw
  simpa using h

end PlanarAlgebraB.GJS
