/-
Isotopies between the words of the Jones projections of the tower of boxes.
-/
import Canon.Lemmas.GJS.Zigzag

/-!
# Isotopies for the Jones projections

The isotopies of lists of slices behind the relations of the tower of the algebras of boxes:
the tangle `[cup k, cap k]` on `k + 2` strings commutes with the boxes of level `k`, implements
the closure of the last string of the boxes of level `k + 1`, has the Markov property, and every
box of level `k + 2` in front of it may be replaced by a box of level `k + 1`.
-/

namespace PlanarAlgebraB.GJS

universe u

variable {L : ℕ → Type u}

/-- A slice on the right of a block of slices that starts at the far left may be moved from
below the block to above it, between two lists of slices; the block may change the number of
strings. -/
theorem isotopic_slice_above {s s' : Bool} {a b a' b' : ℕ} {t : List (Slice L)}
    (ht : Valid s' a' t b') (d : ℕ) (κ : Bool ⊕ Sigma L) (u v : List (Slice L))
    (hw : Valid s a (u ++ (t ++ [(b' + d, κ)]) ++ v) b) :
    IsotopicB s a b (u ++ (t ++ [(b' + d, κ)]) ++ v) (u ++ ((a' + d, κ) :: t) ++ v) := by
  have h := IsotopicB.block_up t 0 d κ ht u v (by rwa [map_shift_zero, Nat.zero_add])
  rwa [map_shift_zero, Nat.zero_add, Nat.zero_add] at h

/-- The tangle `[cup k, cap k]` commutes with the boxes of level `k`. -/
theorem isotopic_jones_comm {k : ℕ} {x : List (Slice L)} (hx : IsAt k x) :
    IsotopicB false (k + 2) (deg x + (k + 2)) ([Slice.cup k, Slice.cap k] ++ x)
      (x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)]) := by
  have hx' : Valid false k x (deg x + k) := hx
  have hw : Valid false (k + 2)
      ([] ++ (x ++ [Slice.cup 0, Slice.cap 0].map (Slice.shift (deg x + k))) ++ [])
      (deg x + (k + 2)) := by
    rw [List.nil_append, List.append_nil]
    exact (hx'.add_right 2).append (valid_cup_cap false (Nat.le_refl _))
  have h := IsotopicB.block_up_list x hx' [Slice.cup 0, Slice.cap 0] [] [] hw
  rw [List.nil_append, List.append_nil, List.nil_append, List.append_nil] at h
  exact Relation.EqvGen.symm _ _ h

/-- A box of level `k + 1` between two copies of the tangle `[cup k, cap k]` is the box with
its last string closed, followed by one copy. -/
theorem isotopic_jones_exp {k : ℕ} {x : List (Slice L)} (hx : IsAt (k + 1) x) :
    IsotopicB false (k + 2) (deg x + (k + 2))
      ([Slice.cup k, Slice.cap k] ++ x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)])
      (closeW k x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)]) := by
  have hc : Valid false k (closeW k x) (deg x + k) := valid_closeW hx
  have hw : Valid false (k + 2)
      ([] ++ (closeW k x ++ [(deg x + k + 0, Sum.inl false)]) ++ [Slice.cap (deg x + k)])
      (deg x + (k + 2)) := by
    rw [List.nil_append, List.append_assoc]
    exact (hc.add_right 2).append (valid_cup_cap false (Nat.le_refl _))
  have h := isotopic_slice_above hc 0 (Sum.inl false) [] [Slice.cap (deg x + k)] hw
  have e₁ : ([] : List (Slice L)) ++ (closeW k x ++ [(deg x + k + 0, Sum.inl false)]) ++
      [Slice.cap (deg x + k)] =
      closeW k x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)] := by
    simp [Slice.cup]
  have e₂ : ([] : List (Slice L)) ++ ((k + 0, Sum.inl false) :: closeW k x) ++
      [Slice.cap (deg x + k)] =
      [Slice.cup k, Slice.cap k] ++ x ++ [Slice.cup (deg x + k), Slice.cap (deg x + k)] := by
    simp [Slice.cup, closeW]
  rw [e₁, e₂] at h
  exact Relation.EqvGen.symm _ _ h

/-- The top term of the product of a box of level `k + 1` with its last string closed and a
box of level `k` is the top term of the product of the two boxes with its last string
closed. -/
theorem isotopic_closeW_mulW {k d : ℕ} {x b : List (Slice L)} (hx : IsAt (k + 1) x)
    (hb : IsAt k b) (hdx : deg x = d) (hdb : deg b = d) :
    IsotopicB false k k (mulW d (closeW k x) b)
      (Slice.cap k :: (mulW d x b ++ [Slice.cup k])) := by
  subst hdx
  have hx' : Valid false (k + 1) x (deg x + (k + 1)) := hx
  have hb' : Valid false k b (deg x + k) := by
    have h : Valid false k b (deg b + k) := hb
    rwa [hdb] at h
  have hT : Valid false (deg x + k)
      (b.map (Slice.shift (deg x)) ++ cupsDown (deg x) (deg x)) k := by
    have h₁ := valid_shift_even (even_deg x) hb'
    have h₂ : Valid (L := L) false (deg x + (deg x + k)) (cupsDown (deg x) (deg x))
        (deg x + (deg x + k) - 2 * deg x) :=
      valid_cupsDown false (Nat.le_refl _) (by omega)
    have e : deg x + (deg x + k) - 2 * deg x = k := by omega
    rw [e] at h₂
    exact h₁.append h₂
  have hw : Valid false k
      ((Slice.cap k :: x) ++ ((b.map (Slice.shift (deg x)) ++ cupsDown (deg x) (deg x)) ++
        [(k + 0, Sum.inl false)]) ++ []) k := by
    rw [List.append_nil]
    have h₀ : Valid (L := L) false k [Slice.cap k] (k + 2) := ⟨Nat.le_refl k, rfl⟩
    have h₁ : Valid false (k + 2) x (deg x + k + 2) := hx'.add_right 1
    have h₂ := hT.add_right 2
    have h₃ : Valid (L := L) false (k + 2) [(k + 0, Sum.inl false)] k :=
      ⟨Nat.le_refl (k + 2), rfl⟩
    exact ((h₀.append h₁).append (h₂.append h₃))
  have h := isotopic_slice_above hT 0 (Sum.inl false) (Slice.cap k :: x) [] hw
  have e₁ : (Slice.cap k :: x) ++ ((b.map (Slice.shift (deg x)) ++ cupsDown (deg x) (deg x)) ++
      [(k + 0, Sum.inl false)]) ++ [] = Slice.cap k :: (mulW (deg x) x b ++ [Slice.cup k]) := by
    simp [Slice.cup, mulW]
  have e₂ : (Slice.cap k :: x) ++ ((deg x + k + 0, Sum.inl false) ::
      (b.map (Slice.shift (deg x)) ++ cupsDown (deg x) (deg x))) ++ [] =
      mulW (deg x) (closeW k x) b := by
    rw [mulW, (isAt_closeW hx).2]
    simp [Slice.cup, closeW]
  rw [e₁, e₂] at h
  exact Relation.EqvGen.symm _ _ h

/-- The Markov property: a tangle on `k + 1` strings followed by `[cup k, cap k]`, with its
last string closed, is the tangle. -/
theorem isotopic_jones_markov {k : ℕ} {x : List (Slice L)} (hx : Valid false (k + 1) x (k + 1)) :
    IsotopicB false (k + 1) (k + 1)
      (Slice.cap (k + 1) :: (x ++ [Slice.cup k, Slice.cap k] ++ [Slice.cup (k + 1)])) x := by
  have hw₀ : Valid false (k + 1)
      (Slice.cap (k + 1) :: (x ++ [Slice.cup k, Slice.cap k] ++ [Slice.cup (k + 1)])) (k + 1) := by
    have h₀ : Valid (L := L) false (k + 1) [Slice.cap (k + 1)] (k + 3) := ⟨Nat.le_refl _, rfl⟩
    have h₁ : Valid false (k + 3) x (k + 3) := hx.add_right 2
    have h₂ : Valid (L := L) false (k + 3) [Slice.cup k, Slice.cap k] (k + 3) :=
      valid_cup_cap false (by omega)
    have h₃ : Valid (L := L) false (k + 3) [Slice.cup (k + 1)] (k + 1) :=
      ⟨Nat.le_refl (k + 3), rfl⟩
    exact h₀.append ((h₁.append h₂).append h₃)
  have e₀ : Slice.cap (k + 1) :: (x ++ [Slice.cup k, Slice.cap k] ++ [Slice.cup (k + 1)]) =
      (Slice.cap (k + 1) :: (x ++ [Slice.cup k])) ++ [Slice.cap k, Slice.cup (k + 1)] ++ [] := by
    simp
  rw [e₀] at hw₀ ⊢
  have h₁ := IsotopicB.of_snake ⟨k, Or.inl rfl⟩ hw₀
  have hw₂ : Valid false (k + 1) ([] ++ (x ++ [(k + 1 + 0, Sum.inl true)]) ++ [Slice.cup k])
      (k + 1) := by
    rw [List.nil_append, List.append_assoc]
    have h : Valid (L := L) false (k + 1) [(k + 1 + 0, Sum.inl true), Slice.cup k] (k + 1) :=
      ⟨Nat.le_refl (k + 1), Nat.le_succ (k + 2), rfl⟩
    exact hx.append h
  have h₂ := isotopic_slice_above hx 0 (Sum.inl true) [] [Slice.cup k] hw₂
  have e₁ : ([] : List (Slice L)) ++ ((k + 1 + 0, Sum.inl true) :: x) ++ [Slice.cup k] =
      (Slice.cap (k + 1) :: (x ++ [Slice.cup k])) ++ [] := by
    simp [Slice.cap]
  have e₂ : ([] : List (Slice L)) ++ (x ++ [(k + 1 + 0, Sum.inl true)]) ++ [Slice.cup k] =
      x ++ [Slice.cap (k + 1), Slice.cup k] ++ [] := by
    simp [Slice.cap]
  rw [e₁, e₂] at h₂
  rw [e₂] at hw₂
  have h₃ := IsotopicB.of_snake ⟨k, Or.inr rfl⟩ hw₂
  rw [List.append_nil x] at h₃
  exact Relation.EqvGen.trans _ _ _ h₁
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₂) h₃)

/-- The pull-down: a box `z` of level `k + 2` followed by the tangle `[cup k, cap k]` is a box
of level `k + 1` followed by the same tangle. -/
theorem isotopic_jones_pull {k : ℕ} {z : List (Slice L)} (hz : IsAt (k + 2) z) :
    IsotopicB false (k + 2) (deg z + (k + 2))
      (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)]) ++
        [Slice.cup (deg z + k), Slice.cap (deg z + k)])
      (z ++ [Slice.cup (deg z + k), Slice.cap (deg z + k)]) := by
  have hz' : Valid false (k + 2) z (deg z + (k + 2)) := hz
  have hT : Valid false (k + 2) (z ++ [Slice.cup (deg z + k)]) (deg z + k) :=
    hz'.append ⟨Nat.le_refl (deg z + k + 2), rfl⟩
  have hw : Valid false (k + 2)
      ([Slice.cap (k + 1)] ++ ((z ++ [Slice.cup (deg z + k)]) ++
        [(deg z + k + 0, Sum.inl false)]) ++ [Slice.cap (deg z + k)]) (deg z + (k + 2)) := by
    have h₀ : Valid (L := L) false (k + 2) [Slice.cap (k + 1)] (k + 2 + 2) :=
      ⟨Nat.le_succ (k + 1), rfl⟩
    have h₁ := hT.add_right 2
    have h₂ : Valid (L := L) false (deg z + k + 2)
        [(deg z + k + 0, Sum.inl false), Slice.cap (deg z + k)] (deg z + (k + 2)) :=
      valid_cup_cap false (Nat.le_refl _)
    rw [List.append_assoc, List.append_assoc]
    exact h₀.append (h₁.append h₂)
  have h₁ := isotopic_slice_above hT 0 (Sum.inl false) [Slice.cap (k + 1)]
    [Slice.cap (deg z + k)] hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  have e₁ : [Slice.cap (k + 1)] ++ ((z ++ [Slice.cup (deg z + k)]) ++
      [(deg z + k + 0, Sum.inl false)]) ++ [Slice.cap (deg z + k)] =
      Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)]) ++
        [Slice.cup (deg z + k), Slice.cap (deg z + k)] := by
    simp [Slice.cup]
  have e₂ : [Slice.cap (k + 1)] ++ ((k + 2 + 0, Sum.inl false) ::
      (z ++ [Slice.cup (deg z + k)])) ++ [Slice.cap (deg z + k)] =
      [] ++ [Slice.cap (k + 1), Slice.cup (k + 1 + 1)] ++
        (z ++ [Slice.cup (deg z + k), Slice.cap (deg z + k)]) := by
    simp [Slice.cup]
  rw [e₁, e₂] at h₁
  rw [e₂] at hw₁
  have h₂ := IsotopicB.of_snake ⟨k + 1, Or.inl rfl⟩ hw₁
  rw [List.nil_append] at h₂
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- The box of level `k + 1` that replaces a box of level `k + 2` in the pull-down. -/
theorem isAt_pull {k : ℕ} {z : List (Slice L)} (hz : IsAt (k + 2) z) :
    IsAt (k + 1) (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)])) ∧
      deg (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)])) = deg z := by
  have hz' : Valid false (k + 2) z (deg z + (k + 2)) := hz
  have hv : Valid false (k + 1) (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)]))
      (deg z + (k + 1)) := by
    have h₀ : Valid (L := L) false (k + 1) [Slice.cap (k + 1)] (k + 2 + 1) :=
      ⟨Nat.le_refl _, rfl⟩
    have h₁ := hz'.add_right 1
    have h₂ : Valid (L := L) false (deg z + (k + 2) + 1) [Slice.cup (deg z + k)]
        (deg z + (k + 1)) := ⟨Nat.le_succ _, rfl⟩
    exact h₀.append (h₁.append h₂)
  have hd : deg (Slice.cap (k + 1) :: (z ++ [Slice.cup (deg z + k)])) = deg z := by
    rw [deg_of_valid hv]
    omega
  refine ⟨?_, hd⟩
  show Valid false (k + 1) _ _
  rw [hd]
  exact hv

/-- A tangle on `k` strings commutes with the boxes of level `0`. -/
theorem isotopic_zero_comm {k : ℕ} {c x : List (Slice L)} (hc : Valid false k c k)
    (hx : IsAt 0 x) :
    IsotopicB false k (deg x + k) (c ++ x) (x ++ c.map (Slice.shift (deg x))) := by
  have hx' : Valid false 0 x (deg x) := hx
  have hc' : Valid (shade false (deg x)) k c k := by
    rw [shade_of_even false (even_deg x)]
    exact hc
  have h := isotopic_shift_comm hx' hc'
  rw [map_shift_zero, Nat.zero_add] at h
  exact Relation.EqvGen.symm _ _ h

/-- A list of slices on the right of the first string commutes with the boxes of level `1`. -/
theorem isotopic_one_comm {k : ℕ} {v x : List (Slice L)} (hv : Valid true k v k)
    (hx : IsAt 1 x) :
    IsotopicB false (k + 1) (deg x + (k + 1)) (v.map (Slice.shift 1) ++ x)
      (x ++ v.map (Slice.shift (deg x + 1))) := by
  have hx' : Valid false 1 x (deg x + 1) := hx
  have hs : shade false (deg x + 1) = true := by
    show (!shade false (deg x)) = true
    rw [shade_of_even false (even_deg x)]
    rfl
  have hv' : Valid (shade false (deg x + 1)) k v k := by
    rw [hs]
    exact hv
  have h := isotopic_shift_comm hx' hv'
  have e₁ : 1 + k = k + 1 := Nat.add_comm 1 k
  have e₂ : deg x + 1 + k = deg x + (k + 1) := by omega
  rw [e₁, e₂] at h
  exact Relation.EqvGen.symm _ _ h

end PlanarAlgebraB.GJS
