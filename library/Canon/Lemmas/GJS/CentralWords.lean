/-
Isotopies between the words of products with the cup and the double cup.
-/
import Canon.Lemmas.GJS.Zigzag
import Canon.Lemmas.PlanarAlgebra.Moves

/-!
# Isotopies for the cup and the double cup

The box `∪ = [cap 0]` of level `0` with two top points joined by a string, and the box
`[cap 0, cap 1]` of level `0` with four top points joined by two nested strings, act on the left
and on the right of the boxes of every level.  This file collects the isotopies that compute
the terms of these products: on a general box for `∪`, and on the boxes `∪ ⋯ ∪ ⊗ c`, a row of
cups followed by a tangle `c`, for the double cup.

## Main definitions

* `PlanarAlgebraB.GJS.cupPow`: a row of cups.
* `PlanarAlgebraB.GJS.dcupL`, `PlanarAlgebraB.GJS.dcupR`: a double cup on the left, and on the
  right, of a row of cups.
-/

namespace PlanarAlgebraB.GJS

universe u

variable {L : ℕ → Type u}

/-- A row of `a` cups: the box of level `0` with `2 a` top points joined in neighbouring
pairs. -/
def cupPow (a : ℕ) : List (Slice L) :=
  (List.range a).map fun j => Slice.cap (2 * j)

/-- A double cup on the left of a row of `b` cups. -/
def dcupL (b : ℕ) : List (Slice L) :=
  [Slice.cap 0, Slice.cap 1] ++ (cupPow b).map (Slice.shift 4)

/-- A double cup on the right of a row of `b` cups. -/
def dcupR (b : ℕ) : List (Slice L) :=
  cupPow b ++ [Slice.cap (2 * b), Slice.cap (2 * b + 1)]

/-- A row of cups is a list of slices from `r` points to `2 a + r` points. -/
theorem valid_cupPow (s : Bool) (a r : ℕ) : Valid (L := L) s r (cupPow a) (2 * a + r) := by
  induction a with
  | zero =>
    show r = 2 * 0 + r
    omega
  | succ a ih =>
    rw [cupPow, List.range_succ, List.map_append]
    refine Valid.append ih ⟨?_, ?_⟩
    · show 2 * a ≤ 2 * a + r
      omega
    · show 2 * a + r - 0 + 2 = 2 * (a + 1) + r
      omega

/-- A row of `a` cups has `2 a` top points. -/
theorem deg_cupPow (a : ℕ) : deg (cupPow a : List (Slice L)) = 2 * a := by
  rw [deg_of_valid (valid_cupPow false a 0)]
  omega

/-- A double cup on the left of a row of cups is a list of slices from `r` points to
`2 b + 4 + r` points. -/
theorem valid_dcupL (s : Bool) (b r : ℕ) : Valid (L := L) s r (dcupL b) (2 * b + 4 + r) := by
  refine Valid.append (b := r + 4) ⟨?_, ?_, ?_⟩ ?_
  · show 0 ≤ r
    omega
  · show 1 ≤ r - 0 + 2
    omega
  · show r - 0 + 2 - 0 + 2 = r + 4
    omega
  · have h := (valid_cupPow (L := L) (shade s 4) b 0).shift (s := s) (i := 4) r
    rwa [show 4 + 0 + r = r + 4 by omega, show 4 + (2 * b + 0) + r = 2 * b + 4 + r by omega] at h

/-- A double cup on the right of a row of cups is a list of slices from `r` points to
`2 b + 4 + r` points. -/
theorem valid_dcupR (s : Bool) (b r : ℕ) : Valid (L := L) s r (dcupR b) (2 * b + 4 + r) := by
  refine Valid.append (valid_cupPow s b r) ⟨?_, ?_, ?_⟩
  · show 2 * b ≤ 2 * b + r
    omega
  · show 2 * b + 1 ≤ 2 * b + r - 0 + 2
    omega
  · show 2 * b + r - 0 + 2 - 0 + 2 = 2 * b + 4 + r
    omega

/-- A row of cups, one by one: a cup on the left of a shorter row. -/
theorem cupPow_succ (a : ℕ) :
    (cupPow (a + 1) : List (Slice L)) = Slice.cap 0 :: (cupPow a).map (Slice.shift 2) := by
  rw [cupPow, List.range_succ_eq_map, List.map_cons, List.map_map, cupPow, List.map_map]
  refine congrArg (List.cons _) (List.map_congr_left fun j _ => ?_)
  show Slice.cap (2 * (j + 1)) = Slice.cap (2 + 2 * j)
  rw [Nat.mul_succ, Nat.add_comm]

/-! ### The cup on a general box -/

/-- A cap on the far left of a list of slices may be moved from above the list to below
it. -/
theorem isotopic_cap_below {s : Bool} {a b : ℕ} (t u v : List (Slice L))
    (hw : Valid s a (u ++ (Slice.cap 0 :: t.map (Slice.shift 2)) ++ v) b) :
    IsotopicB s a b (u ++ (Slice.cap 0 :: t.map (Slice.shift 2)) ++ v)
      (u ++ (t ++ [Slice.cap 0]) ++ v) := by
  have h : IsotopicB s a b (u ++ (Slice.cap 0 :: t.map (Slice.shift 2)) ++ v)
      (u ++ (t.map (Slice.shift 0) ++ [Slice.cap 0]) ++ v) :=
    IsotopicB.block_down t (Slice.cap 0) 0 u v hw
  rwa [map_shift_zero] at h

/-- The middle term of the product of the cup with a box on its right is the box. -/
theorem isotopic_cup_mulW_one {k : ℕ} {w : List (Slice L)} (hw : IsAt k w) (hd : 2 ≤ deg w) :
    IsotopicB false k (deg w + k) (mulW 1 [Slice.cap 0] w) w := by
  have hv : Valid false k ([] ++ (Slice.cap 0 :: w.map (Slice.shift 2)) ++ [Slice.cup 1])
      (deg w + k) := by
    rw [List.nil_append]
    refine ⟨Nat.zero_le k, ?_⟩
    have h := valid_shift_even (d := 2) ⟨1, rfl⟩ hw
    refine Valid.append (b := 2 + (deg w + k)) ?_ ⟨?_, ?_⟩
    · show Valid false (k - 0 + 2) (w.map (Slice.shift 2)) (2 + (deg w + k))
      rwa [Nat.add_comm 2 k] at h
    · show 1 + 2 ≤ 2 + (deg w + k)
      omega
    · show 2 + (deg w + k) - 2 + 0 = deg w + k
      omega
  have h₁ := isotopic_cap_below w [] [Slice.cup 1] hv
  have hv₁ := (IsotopicB.valid_iff h₁).1 hv
  simp only [List.nil_append, List.append_assoc] at h₁ hv₁
  have hv₂ : Valid false k (w ++ [Slice.cap 0, Slice.cup (0 + 1)] ++ []) (deg w + k) := by
    rw [List.append_nil]
    exact hv₁
  have h₂ := IsotopicB.of_snake ⟨0, Or.inl rfl⟩ hv₂
  rw [List.append_nil, List.append_nil] at h₂
  exact h₁.trans h₂

/-- The last term of the product of the cup with a box on its right is the box with its
first two top points joined. -/
theorem isotopic_cup_mulW_two {k : ℕ} {w : List (Slice L)} (hw : IsAt k w) (hd : 2 ≤ deg w) :
    IsotopicB false k (deg w - 2 + k) (mulW 2 [Slice.cap 0] w) (w ++ [Slice.cup 0]) := by
  have hv : Valid (L := L) false (deg w + k) [Slice.cup 0] (deg w - 2 + k) := by
    refine ⟨?_, ?_⟩
    · show 0 + 2 ≤ deg w + k
      omega
    · show deg w + k - 2 + 0 = deg w - 2 + k
      omega
  have e : mulW 2 [Slice.cap 0] w = mulW 1 [Slice.cap 0] w ++ [Slice.cup 0] := by
    show [Slice.cap 0] ++ w.map (Slice.shift 2) ++ [Slice.cup 1, Slice.cup 0] =
      [Slice.cap 0] ++ w.map (Slice.shift 2) ++ [Slice.cup 1] ++ [Slice.cup 0]
    rw [List.append_assoc _ [Slice.cup 1] [Slice.cup 0]]
    rfl
  rw [e]
  exact (isotopic_cup_mulW_one hw hd).append_right hv

/-- The middle term of the product of a box with the cup on its right is the box. -/
theorem isotopic_mulW_cup_one {k : ℕ} {w : List (Slice L)} (hw : IsAt k w) (hd : 2 ≤ deg w) :
    IsotopicB false k (deg w + k) (mulW 1 w [Slice.cap 0]) w := by
  obtain ⟨d, hd'⟩ : ∃ d, deg w = d + 1 := ⟨deg w - 1, by omega⟩
  have e : mulW 1 w [Slice.cap 0] = w ++ [Slice.cap (d + 1), Slice.cup d] ++ [] := by
    show w ++ [Slice.cap (deg w)] ++ [Slice.cup (deg w - 1)] = _
    rw [hd', Nat.add_sub_cancel, List.append_nil, List.append_assoc]
    rfl
  have hv : Valid false k (w ++ [Slice.cap (d + 1), Slice.cup d] ++ []) (deg w + k) := by
    rw [List.append_nil]
    refine Valid.append hw ⟨?_, ?_, ?_⟩
    · show d + 1 ≤ deg w + k
      omega
    · show d + 2 ≤ deg w + k - 0 + 2
      omega
    · show deg w + k - 0 + 2 - 2 + 0 = deg w + k
      omega
  have h := IsotopicB.of_snake ⟨d, Or.inr rfl⟩ hv
  rw [List.append_nil w] at h
  rw [e]
  exact h

/-- The last term of the product of a box with the cup on its right is the box with its last
two top points joined. -/
theorem isotopic_mulW_cup_two {k : ℕ} {w : List (Slice L)} (hw : IsAt k w) (hd : 2 ≤ deg w) :
    IsotopicB false k (deg w - 2 + k) (mulW 2 w [Slice.cap 0]) (w ++ [Slice.cup (deg w - 2)]) := by
  obtain ⟨d, hd'⟩ : ∃ d, deg w = d + 2 := ⟨deg w - 2, by omega⟩
  have e : mulW 2 w [Slice.cap 0] =
      w ++ [Slice.cap (d + 1 + 1), Slice.cup (d + 1)] ++ [Slice.cup d] := by
    show w ++ [Slice.cap (deg w)] ++ [Slice.cup (deg w - 1), Slice.cup (deg w - 2)] = _
    rw [hd', Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega, List.append_assoc,
      List.append_assoc]
    rfl
  have hv : Valid false k (w ++ [Slice.cap (d + 1 + 1), Slice.cup (d + 1)] ++ [Slice.cup d])
      (deg w - 2 + k) := by
    rw [List.append_assoc]
    refine Valid.append hw ⟨?_, ?_, ?_, ?_⟩
    · show d + 1 + 1 ≤ deg w + k
      omega
    · show d + 1 + 2 ≤ deg w + k - 0 + 2
      omega
    · show d + 2 ≤ deg w + k - 0 + 2 - 2 + 0
      omega
    · show deg w + k - 0 + 2 - 2 + 0 - 2 + 0 = deg w - 2 + k
      omega
  have h := IsotopicB.of_snake ⟨d + 1, Or.inr rfl⟩ hv
  rw [e, hd', Nat.add_sub_cancel]
  rw [hd', Nat.add_sub_cancel] at h
  exact h

/-- A cup put on the left of the top points of a box and closed again is a loop in front of
the box. -/
theorem isotopic_cup_left_close {k : ℕ} {w : List (Slice L)} (hw : IsAt k w) :
    IsotopicB false k (deg w + k) (Slice.cap 0 :: w.map (Slice.shift 2) ++ [Slice.cup 0])
      ([Slice.cap 0, Slice.cup 0] ++ w) := by
  have hv : Valid false k ([Slice.cap 0] ++ (Slice.cup 0 :: w.map (Slice.shift 0)) ++ [])
      (deg w + k) := by
    rw [map_shift_zero, List.append_nil]
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ k
      omega
    · show 0 + 2 ≤ k - 0 + 2
      omega
    · show Valid false (k - 0 + 2 - 2 + 0) w (deg w + k)
      rw [show k - 0 + 2 - 2 + 0 = k by omega]
      exact hw
  have h := IsotopicB.block_down w (Slice.cup 0) 0 [Slice.cap 0] [] hv
  rw [List.append_nil, List.append_nil] at h
  have h' : IsotopicB false k (deg w + k) ([Slice.cap 0] ++ (Slice.cup 0 :: w.map (Slice.shift 0)))
      ([Slice.cap 0] ++ (w.map (Slice.shift 2) ++ [Slice.cup 0])) := h
  rw [map_shift_zero] at h'
  exact h'.symm

/-- A cup put on the right of the top points of a box commutes with joining the first two top
points. -/
theorem isotopic_cup_right_close {k : ℕ} {w : List (Slice L)} (hw : IsAt k w)
    (hd : 2 ≤ deg w) :
    IsotopicB false k (deg w + k) (w ++ [Slice.cap (deg w), Slice.cup 0])
      (w ++ [Slice.cup 0, Slice.cap (deg w - 2)]) := by
  obtain ⟨d, hd'⟩ : ∃ d, deg w = d + 2 := ⟨deg w - 2, by omega⟩
  have hex : Exchange ([Slice.cup 0, Slice.cap d] : List (Slice L))
      [Slice.cap (d + 2), Slice.cup 0] := by
    refine ⟨Slice.cup 0, Sum.inl true, d, ?_, ?_⟩
    · show [Slice.cup 0, Slice.cap d] = [Slice.cup 0, Slice.cap (0 + 0 + d)]
      rw [Nat.zero_add]
    · show [Slice.cap (d + 2), Slice.cup 0] = [Slice.cap (0 + 2 + d), Slice.cup 0]
      rw [Nat.zero_add, Nat.add_comm]
  have hv : Valid false k (w ++ [Slice.cup 0, Slice.cap d] ++ []) (deg w + k) := by
    rw [List.append_nil]
    refine Valid.append hw ⟨?_, ?_, ?_⟩
    · show 0 + 2 ≤ deg w + k
      omega
    · show d ≤ deg w + k - 2 + 0
      omega
    · show deg w + k - 2 + 0 - 0 + 2 = deg w + k
      omega
  have h := IsotopicB.of_exchange hex hv
  rw [List.append_nil, List.append_nil] at h
  rw [hd', Nat.add_sub_cancel]
  rw [hd'] at h
  exact h.symm

/-- On a tangle, a cup on the left of the top points is a cup on their right. -/
theorem isotopic_cup_left_right {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) :
    IsotopicB false k (k + 2) (Slice.cap 0 :: w.map (Slice.shift 2)) (w ++ [Slice.cap 0]) := by
  have hv : Valid false k ([] ++ (Slice.cap 0 :: w.map (Slice.shift 2)) ++ []) (k + 2) := by
    rw [List.append_nil, List.nil_append]
    refine ⟨Nat.zero_le k, ?_⟩
    have h := valid_shift_even (d := 2) ⟨1, rfl⟩ hw
    show Valid false (k - 0 + 2) (w.map (Slice.shift 2)) (k + 2)
    rwa [Nat.add_comm 2 k] at h
  have h := isotopic_cap_below w [] [] hv
  rwa [List.append_nil, List.append_nil, List.nil_append, List.nil_append] at h

/-- The adjoint of putting a cup on the left of the top points is joining the first two top
points. -/
theorem isotopic_cup_left_adjoint [∀ k, Star (L k)] {K : ℕ} {u v : List (Slice L)}
    (hu : IsAt K u) (hv : IsAt K v) (hd : deg v = deg u + 2) :
    IsotopicB false K K (v ++ starWord (Slice.cap 0 :: u.map (Slice.shift 2)))
      (v ++ [Slice.cup 0] ++ starWord u) := by
  have e : starWord (Slice.cap 0 :: u.map (Slice.shift 2)) =
      (starWord u).map (Slice.shift 2) ++ [Slice.cup 0] := by
    have hs : ∀ g : Slice L, (g.shift 2).star = g.star.shift 2 := by
      rintro ⟨i, c | x⟩ <;> rfl
    rw [starWord_cons, starWord, starWord, List.map_map, List.map_reverse, List.map_map]
    congr 3
    funext g
    exact hs g
  have hu' : Valid false (deg u + K) (starWord u) K := hu.star
  have hw : Valid false (deg v + K)
      ([] ++ (Slice.cup 0 :: (starWord u).map (Slice.shift 0)) ++ []) K := by
    rw [map_shift_zero, List.append_nil, List.nil_append]
    refine ⟨?_, ?_⟩
    · show 0 + 2 ≤ deg v + K
      omega
    · show Valid false (deg v + K - 2 + 0) (starWord u) K
      rw [show deg v + K - 2 + 0 = deg u + K by omega]
      exact hu'
  have h := IsotopicB.block_down (starWord u) (Slice.cup 0) 0 [] [] hw
  rw [List.append_nil, List.append_nil, List.nil_append, List.nil_append] at h
  have h' : IsotopicB false (deg v + K) K (Slice.cup 0 :: (starWord u).map (Slice.shift 0))
      ((starWord u).map (Slice.shift 2) ++ [Slice.cup 0]) := h
  rw [map_shift_zero] at h'
  rw [e, List.append_assoc]
  exact IsotopicB.append_left hv h'.symm

/-- The adjoint of the double cup is the double cup. -/
theorem isotopic_starW_dcup [∀ k, Star (L k)] :
    IsotopicB false 0 4 (starW ([Slice.cap 0, Slice.cap 1] : List (Slice L)))
      [Slice.cap 0, Slice.cap 1] :=
  isotopic_of_runMoves
    (w := [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.cup 5, Slice.cup 4])
    [Move.down 3, Move.del 2, Move.del 2] (of_decide_eq_true rfl) rfl

/-! ### Boxes of level `0` next to a tangle -/

/-- A list of slices moved twice to the right is moved by the sum. -/
theorem map_shift_shift (d d' : ℕ) (w : List (Slice L)) :
    (w.map (Slice.shift d')).map (Slice.shift d) = w.map (Slice.shift (d + d')) := by
  rw [List.map_map]
  refine List.map_congr_left fun g _ => ?_
  rcases g with ⟨i, t⟩
  show (d + (d' + i), t) = (d + d' + i, t)
  rw [Nat.add_assoc]

/-- The terms of the product of a box `x` of level `0` with a box `t` of level `0` followed by
a tangle `c`: the tangle stays on the right. -/
theorem isotopic_mulW_tens_left {k i : ℕ} {x t c : List (Slice L)} (hx : IsAt 0 x)
    (ht : IsAt 0 t) (hc : Valid false k c k) (hix : i ≤ deg x) (hit : i ≤ deg t) :
    IsotopicB false k (deg x + deg t - 2 * i + k) (mulW i x (t ++ c.map (Slice.shift (deg t))))
      (mulW i x t ++ c.map (Slice.shift (deg x + deg t - 2 * i))) := by
  have hev : Even (deg x + deg t - 2 * i) := by
    obtain ⟨p, hp⟩ := even_deg x
    obtain ⟨q, hq⟩ := even_deg t
    exact ⟨p + q - i, by omega⟩
  have hcups : Valid (L := L) false (deg x + deg t) (cupsDown (deg x) i)
      (deg x + deg t - 2 * i) := valid_cupsDown false hix (by omega)
  have hsrc : Valid false k (mulW i x t ++ c.map (Slice.shift (deg x + deg t - 2 * i)))
      (deg x + deg t - 2 * i + k) :=
    (valid_mulW (hx.mono (Nat.zero_le k)) (ht.mono (Nat.zero_le k)) hix hit).append
      (valid_shift_even hev hc)
  have e₁ : mulW i x t ++ c.map (Slice.shift (deg x + deg t - 2 * i)) =
      (x ++ t.map (Slice.shift (deg x))) ++
        (cupsDown (deg x) i ++ c.map (Slice.shift (deg x + deg t - 2 * i))) ++ [] := by
    rw [mulW, List.append_nil, List.append_assoc]
  have e₂ : mulW i x (t ++ c.map (Slice.shift (deg t))) =
      (x ++ t.map (Slice.shift (deg x))) ++
        (c.map (Slice.shift (deg x + deg t)) ++ cupsDown (deg x) i) ++ [] := by
    rw [mulW, List.map_append, map_shift_shift, List.append_nil]
    simp only [List.append_assoc]
  rw [e₁] at hsrc ⊢
  rw [e₂]
  exact (IsotopicB.block_up_list (cupsDown (deg x) i) hcups c _ [] hsrc).symm

/-- The terms of the product of a box `t` of level `0` followed by a tangle `c` with a box `x`
of level `0`: the tangle stays on the right. -/
theorem isotopic_mulW_tens_right {k i : ℕ} {x t c : List (Slice L)} (hx : IsAt 0 x)
    (ht : IsAt 0 t) (hc : Valid false k c k) (hix : i ≤ deg x) (hit : i ≤ deg t) :
    IsotopicB false k (deg t + deg x - 2 * i + k) (mulW i (t ++ c.map (Slice.shift (deg t))) x)
      (mulW i t x ++ c.map (Slice.shift (deg t + deg x - 2 * i))) := by
  have hev : Even (deg t + deg x - 2 * i) := by
    obtain ⟨p, hp⟩ := even_deg x
    obtain ⟨q, hq⟩ := even_deg t
    exact ⟨p + q - i, by omega⟩
  have htc : Valid false k (t ++ c.map (Slice.shift (deg t))) (deg t + k) :=
    Valid.append (ht.mono (Nat.zero_le k)) (valid_shift_even (even_deg t) hc)
  have hdeg : deg (t ++ c.map (Slice.shift (deg t))) = deg t := by
    rw [deg_of_valid htc, Nat.add_sub_cancel]
  have hcups : Valid (L := L) false (deg t + deg x) (cupsDown (deg t) i)
      (deg t + deg x - 2 * i) := valid_cupsDown false hit (by omega)
  have hxs : Valid false (deg t) (x.map (Slice.shift (deg t))) (deg t + deg x) := by
    have h := valid_shift_even (even_deg t) hx
    rwa [Nat.add_zero] at h
  have hsrc : Valid false k (mulW i t x ++ c.map (Slice.shift (deg t + deg x - 2 * i)))
      (deg t + deg x - 2 * i + k) :=
    (valid_mulW (ht.mono (Nat.zero_le k)) (hx.mono (Nat.zero_le k)) hit hix).append
      (valid_shift_even hev hc)
  have e₁ : mulW i t x ++ c.map (Slice.shift (deg t + deg x - 2 * i)) =
      (t ++ x.map (Slice.shift (deg t))) ++
        (cupsDown (deg t) i ++ c.map (Slice.shift (deg t + deg x - 2 * i))) ++ [] := by
    rw [mulW, List.append_nil, List.append_assoc]
  rw [e₁] at hsrc ⊢
  have h₁ := IsotopicB.block_up_list (cupsDown (deg t) i) hcups c _ [] hsrc
  have hmid := (IsotopicB.valid_iff h₁).1 hsrc
  have e₂ : (t ++ x.map (Slice.shift (deg t))) ++
        (c.map (Slice.shift (deg t + deg x)) ++ cupsDown (deg t) i) ++ [] =
      t ++ (x.map (Slice.shift (deg t)) ++ c.map (Slice.shift (deg t + deg x))) ++
        cupsDown (deg t) i := by
    simp only [List.append_assoc, List.append_nil]
  rw [e₂] at h₁ hmid
  have h₂ := IsotopicB.block_up_list (x.map (Slice.shift (deg t))) hxs c t (cupsDown (deg t) i) hmid
  have e₃ : mulW i (t ++ c.map (Slice.shift (deg t))) x =
      t ++ (c.map (Slice.shift (deg t)) ++ x.map (Slice.shift (deg t))) ++ cupsDown (deg t) i := by
    rw [mulW, hdeg]
    simp only [List.append_assoc]
  rw [e₃]
  exact (h₁.trans h₂).symm

/-! ### The double cup on a row of cups -/

/-- A row of cups moved `i` strings to the right is a list of slices from `i + r` points to
`2 a + i + r` points. -/
theorem valid_cupPow_shift (s : Bool) (a i r : ℕ) :
    Valid (L := L) s (i + r) ((cupPow a).map (Slice.shift i)) (2 * a + i + r) := by
  have h := (valid_cupPow (L := L) (shade s i) a 0).shift (s := s) (i := i) r
  rwa [Nat.add_zero, Nat.add_zero, show i + 2 * a + r = 2 * a + i + r by omega] at h

/-- A row of cups, one by one: a cup on the right of a shorter row. -/
theorem cupPow_succ_right (a : ℕ) :
    (cupPow (a + 1) : List (Slice L)) = cupPow a ++ [Slice.cap (2 * a)] := by
  rw [cupPow, List.range_succ, List.map_append]
  rfl

/-- One more string joined: the next term of the product has one more cup. -/
theorem mulW_succ (i : ℕ) (x y : List (Slice L)) :
    mulW (i + 1) x y = mulW i x y ++ [Slice.cup (deg x - 1 - i)] := by
  rw [mulW, mulW, cupsDown, List.range_succ, List.map_append, ← List.append_assoc]
  rfl

/-- A cup on the left of a list of slices may be moved from above the list to below it. -/
theorem isotopic_cup_below {s : Bool} {a b : ℕ} (p d : ℕ) (t u v : List (Slice L))
    (hw : Valid s a (u ++ (Slice.cup p :: t.map (Slice.shift (p + d))) ++ v) b) :
    IsotopicB s a b (u ++ (Slice.cup p :: t.map (Slice.shift (p + d))) ++ v)
      (u ++ (t.map (Slice.shift (p + 2 + d)) ++ [Slice.cup p]) ++ v) :=
  IsotopicB.block_down t (Slice.cup p) d u v hw

/-- The double cup times a row of cups, one string joined. -/
theorem isotopic_dcup_left_one (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a + 4)
      (mulW 1 [Slice.cap 0, Slice.cap 1] (cupPow (a + 1))) (dcupL a) := by
  have e : mulW 1 [Slice.cap 0, Slice.cap 1] (cupPow (a + 1) : List (Slice L)) =
      [Slice.cap 0, Slice.cap 1, Slice.cap 4] ++
        ((cupPow a).map (Slice.shift (3 + 2 + 1)) ++ [Slice.cup 3]) := by
    rw [cupPow_succ]
    show [Slice.cap 0, Slice.cap 1] ++
      (Slice.cap 4 :: ((cupPow a).map (Slice.shift 2)).map (Slice.shift 4)) ++ [Slice.cup 3] = _
    rw [map_shift_shift]
    rfl
  have hv : Valid (L := L) false 0 ([Slice.cap 0, Slice.cap 1, Slice.cap 4] ++
      (Slice.cup 3 :: (cupPow a).map (Slice.shift (3 + 1))) ++ []) (2 * a + 4) := by
    rw [List.append_nil]
    exact Valid.append (b := 4) (w := [Slice.cap 0, Slice.cap 1, Slice.cap 4, Slice.cup 3])
      (of_decide_eq_true rfl) (valid_cupPow_shift false a 4 0)
  have h₁ := isotopic_cup_below 3 1 (cupPow a) [Slice.cap 0, Slice.cap 1, Slice.cap 4] [] hv
  rw [List.append_nil, List.append_nil] at h₁
  rw [List.append_nil] at hv
  have h₂ : IsotopicB (L := L) false 0 (2 * a + 4)
      ([Slice.cap 0, Slice.cap 1] ++ [Slice.cap (3 + 1), Slice.cup 3] ++
        (cupPow a).map (Slice.shift 4)) ([Slice.cap 0, Slice.cap 1] ++
        (cupPow a).map (Slice.shift 4)) := IsotopicB.of_snake ⟨3, Or.inr rfl⟩ hv
  rw [e]
  exact h₁.symm.trans h₂

/-- The double cup times a row of cups, two strings joined. -/
theorem isotopic_dcup_left_two (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a + 2)
      (mulW 2 [Slice.cap 0, Slice.cap 1] (cupPow (a + 1))) (cupPow (a + 1)) := by
  have hc : Valid (L := L) false (2 * a + 4) [Slice.cup 2] (2 * a + 2) := by
    refine ⟨?_, ?_⟩
    · show 2 + 2 ≤ 2 * a + 4
      omega
    · show 2 * a + 4 - 2 + 0 = 2 * a + 2
      omega
  have h₀ := (isotopic_dcup_left_one (L := L) a).append_right hc
  have hv : Valid (L := L) false 0 ([Slice.cap 0, Slice.cap 1] ++
      (Slice.cup 2 :: (cupPow a).map (Slice.shift (2 + 0))) ++ []) (2 * a + 2) := by
    rw [List.append_nil]
    exact Valid.append (b := 2) (w := [Slice.cap 0, Slice.cap 1, Slice.cup 2])
      (of_decide_eq_true rfl) (valid_cupPow_shift false a 2 0)
  have h₁ := isotopic_cup_below 2 0 (cupPow a) [Slice.cap 0, Slice.cap 1] [] hv
  rw [List.append_nil, List.append_nil] at h₁
  rw [List.append_nil] at hv
  have h₂ : IsotopicB (L := L) false 0 (2 * a + 2)
      ([Slice.cap 0] ++ [Slice.cap 1, Slice.cup (1 + 1)] ++ (cupPow a).map (Slice.shift 2))
      ([Slice.cap 0] ++ (cupPow a).map (Slice.shift 2)) := IsotopicB.of_snake ⟨1, Or.inl rfl⟩ hv
  rw [mulW_succ, cupPow_succ a]
  rw [cupPow_succ a] at h₀
  exact h₀.trans (h₁.symm.trans h₂)

/-- The double cup times a row of cups, three strings joined. -/
theorem isotopic_dcup_left_three (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a + 2)
      (mulW 3 [Slice.cap 0, Slice.cap 1] (cupPow (a + 2))) (cupPow (a + 1)) := by
  have hc : Valid (L := L) false (2 * (a + 1) + 2) [Slice.cup 1] (2 * a + 2) := by
    refine ⟨?_, ?_⟩
    · show 1 + 2 ≤ 2 * (a + 1) + 2
      omega
    · show 2 * (a + 1) + 2 - 2 + 0 = 2 * a + 2
      omega
  have h₀ := (isotopic_dcup_left_two (L := L) (a + 1)).append_right hc
  have hv : Valid (L := L) false 0 ([Slice.cap 0, Slice.cap 2] ++
      (Slice.cup 1 :: (cupPow a).map (Slice.shift (1 + 1))) ++ []) (2 * a + 2) := by
    rw [List.append_nil]
    exact Valid.append (b := 2) (w := [Slice.cap 0, Slice.cap 2, Slice.cup 1])
      (of_decide_eq_true rfl) (valid_cupPow_shift false a 2 0)
  have h₁ := isotopic_cup_below 1 1 (cupPow a) [Slice.cap 0, Slice.cap 2] [] hv
  rw [List.append_nil, List.append_nil] at h₁
  rw [List.append_nil] at hv
  have h₂ : IsotopicB (L := L) false 0 (2 * a + 2)
      ([Slice.cap 0] ++ [Slice.cap (1 + 1), Slice.cup 1] ++ (cupPow a).map (Slice.shift 2))
      ([Slice.cap 0] ++ (cupPow a).map (Slice.shift 2)) := IsotopicB.of_snake ⟨1, Or.inr rfl⟩ hv
  have e : (cupPow (a + 1 + 1) : List (Slice L)) =
      [Slice.cap 0, Slice.cap 2] ++ (cupPow a).map (Slice.shift (1 + 2 + 1)) := by
    rw [cupPow_succ, cupPow_succ, List.map_cons, map_shift_shift]
    rfl
  rw [mulW_succ, cupPow_succ a]
  rw [e] at h₀
  rw [show a + 2 = a + 1 + 1 from rfl, e]
  exact h₀.trans (h₁.symm.trans h₂)

/-- The double cup times a row of cups, four strings joined: a loop. -/
theorem isotopic_dcup_left_four (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a)
      (mulW 4 [Slice.cap 0, Slice.cap 1] (cupPow (a + 2)))
      ([Slice.cap 0, Slice.cup 0] ++ cupPow a) := by
  have hc : Valid (L := L) false (2 * a + 2) [Slice.cup 0] (2 * a) := by
    refine ⟨?_, ?_⟩
    · show 0 + 2 ≤ 2 * a + 2
      omega
    · show 2 * a + 2 - 2 + 0 = 2 * a
      omega
  have h₀ := (isotopic_dcup_left_three (L := L) a).append_right hc
  have hX : IsAt 0 (cupPow a : List (Slice L)) := by
    rw [IsAt, deg_cupPow]
    exact valid_cupPow false a 0
  have h₁ := isotopic_cup_left_close hX
  rw [deg_cupPow, Nat.add_zero] at h₁
  rw [mulW_succ]
  rw [cupPow_succ a] at h₀
  exact h₀.trans h₁

/-- A cup between two cups on its left and right, joined to the right one, is isotopic to
nested cups: the small isotopy behind the products of a row of cups with the double cup. -/
theorem isotopic_cap_cap_cap_cup (s : Bool) (n : ℕ) :
    IsotopicB (L := L) s n (n + 4)
      [Slice.cap n, Slice.cap (n + 2), Slice.cap (n + 3), Slice.cup (n + 1)]
      [Slice.cap n, Slice.cap (n + 1)] := by
  have hex : Exchange ([Slice.cup (n + 1), Slice.cap (n + 1)] : List (Slice L))
      [Slice.cap (n + 3), Slice.cup (n + 1)] :=
    ⟨Slice.cup (n + 1), Sum.inl true, 0, rfl, rfl⟩
  have hv : Valid (L := L) s n ([Slice.cap n, Slice.cap (n + 2)] ++
      [Slice.cup (n + 1), Slice.cap (n + 1)] ++ []) (n + 4) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show n ≤ n
      omega
    · show n + 2 ≤ n - 0 + 2
      omega
    · show n + 1 + 2 ≤ n - 0 + 2 - 0 + 2
      omega
    · show n + 1 ≤ n - 0 + 2 - 0 + 2 - 2 + 0
      omega
    · show n - 0 + 2 - 0 + 2 - 2 + 0 - 0 + 2 = n + 4
      omega
  have h₁ := IsotopicB.of_exchange hex hv
  have hv' : Valid (L := L) s n ([Slice.cap n] ++ [Slice.cap (n + 1 + 1), Slice.cup (n + 1)] ++
      [Slice.cap (n + 1)]) (n + 4) := hv
  have h₂ := IsotopicB.of_snake ⟨n + 1, Or.inr rfl⟩ hv'
  exact h₁.symm.trans h₂

/-- A row of cups times the double cup, one string joined. -/
theorem isotopic_dcup_right_one (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a + 4)
      (mulW 1 (cupPow (a + 1)) [Slice.cap 0, Slice.cap 1]) (dcupR a) := by
  have e : mulW 1 (cupPow (a + 1) : List (Slice L)) [Slice.cap 0, Slice.cap 1] =
      cupPow a ++ [Slice.cap (2 * a), Slice.cap (2 * a + 2), Slice.cap (2 * a + 3),
        Slice.cup (2 * a + 1)] := by
    rw [mulW, deg_cupPow, cupPow_succ_right, List.append_assoc, List.append_assoc]
    rfl
  rw [e]
  exact IsotopicB.append_left (valid_cupPow false a 0) (isotopic_cap_cap_cap_cup false (2 * a))

/-- A row of cups times the double cup, two strings joined. -/
theorem isotopic_dcup_right_two (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a + 2)
      (mulW 2 (cupPow (a + 1)) [Slice.cap 0, Slice.cap 1]) (cupPow (a + 1)) := by
  have hc : Valid (L := L) false (2 * a + 4) [Slice.cup (2 * a)] (2 * a + 2) := by
    refine ⟨?_, ?_⟩
    · show 2 * a + 2 ≤ 2 * a + 4
      omega
    · show 2 * a + 4 - 2 + 0 = 2 * a + 2
      omega
  have h₀ := (isotopic_dcup_right_one (L := L) a).append_right hc
  have hv : Valid (L := L) false 0 (cupPow a ++ [Slice.cap (2 * a)] ++
      [Slice.cap (2 * a + 1), Slice.cup (2 * a)] ++ []) (2 * a + 2) := by
    rw [List.append_nil, List.append_assoc]
    refine Valid.append (valid_cupPow false a 0) ⟨?_, ?_, ?_, ?_⟩
    · show 2 * a ≤ 2 * a + 0
      omega
    · show 2 * a + 1 ≤ 2 * a + 0 - 0 + 2
      omega
    · show 2 * a + 2 ≤ 2 * a + 0 - 0 + 2 - 0 + 2
      omega
    · show 2 * a + 0 - 0 + 2 - 0 + 2 - 2 + 0 = 2 * a + 2
      omega
  have h₁ := IsotopicB.of_snake ⟨2 * a, Or.inr rfl⟩ hv
  rw [List.append_nil, List.append_nil] at h₁
  have e : dcupR a ++ [Slice.cup (2 * a)] = (cupPow a ++ [Slice.cap (2 * a)] ++
      [Slice.cap (2 * a + 1), Slice.cup (2 * a)] : List (Slice L)) := by
    rw [dcupR, List.append_assoc, List.append_assoc]
    rfl
  rw [e] at h₀
  rw [mulW_succ, deg_cupPow, cupPow_succ_right]
  rw [cupPow_succ_right] at h₀
  exact h₀.trans h₁

/-- A row of cups times the double cup, three strings joined. -/
theorem isotopic_dcup_right_three (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a + 2)
      (mulW 3 (cupPow (a + 2)) [Slice.cap 0, Slice.cap 1]) (cupPow (a + 1)) := by
  have hc : Valid (L := L) false (2 * (a + 1) + 2) [Slice.cup (2 * a + 1)] (2 * a + 2) := by
    refine ⟨?_, ?_⟩
    · show 2 * a + 1 + 2 ≤ 2 * (a + 1) + 2
      omega
    · show 2 * (a + 1) + 2 - 2 + 0 = 2 * a + 2
      omega
  have h₀ := (isotopic_dcup_right_two (L := L) (a + 1)).append_right hc
  have hv : Valid (L := L) false 0 (cupPow a ++ [Slice.cap (2 * a)] ++
      [Slice.cap (2 * a + 1 + 1), Slice.cup (2 * a + 1)] ++ []) (2 * a + 2) := by
    rw [List.append_nil, List.append_assoc]
    refine Valid.append (valid_cupPow false a 0) ⟨?_, ?_, ?_, ?_⟩
    · show 2 * a ≤ 2 * a + 0
      omega
    · show 2 * a + 1 + 1 ≤ 2 * a + 0 - 0 + 2
      omega
    · show 2 * a + 1 + 2 ≤ 2 * a + 0 - 0 + 2 - 0 + 2
      omega
    · show 2 * a + 0 - 0 + 2 - 0 + 2 - 2 + 0 = 2 * a + 2
      omega
  have h₁ := IsotopicB.of_snake ⟨2 * a + 1, Or.inr rfl⟩ hv
  rw [List.append_nil, List.append_nil] at h₁
  have e : (cupPow (a + 1 + 1) : List (Slice L)) ++ [Slice.cup (2 * a + 1)] =
      cupPow a ++ [Slice.cap (2 * a)] ++ [Slice.cap (2 * a + 1 + 1), Slice.cup (2 * a + 1)] := by
    rw [cupPow_succ_right, cupPow_succ_right, List.append_assoc _ _ [Slice.cup (2 * a + 1)]]
    rfl
  rw [mulW_succ, deg_cupPow, cupPow_succ_right a]
  rw [e] at h₀
  exact h₀.trans h₁

/-- A row of cups times the double cup, four strings joined: a loop. -/
theorem isotopic_dcup_right_four (a : ℕ) :
    IsotopicB (L := L) false 0 (2 * a)
      (mulW 4 (cupPow (a + 2)) [Slice.cap 0, Slice.cap 1])
      ([Slice.cap 0, Slice.cup 0] ++ cupPow a) := by
  have hc : Valid (L := L) false (2 * a + 2) [Slice.cup (2 * a)] (2 * a) := by
    refine ⟨?_, ?_⟩
    · show 2 * a + 2 ≤ 2 * a + 2
      omega
    · show 2 * a + 2 - 2 + 0 = 2 * a
      omega
  have h₀ := (isotopic_dcup_right_three (L := L) a).append_right hc
  have hv : Valid (L := L) false 0 ([] ++ (cupPow a ++
      ([Slice.cap 0, Slice.cup 0] : List (Slice L)).map (Slice.shift (2 * a))) ++ []) (2 * a) := by
    rw [List.append_nil, List.nil_append]
    refine Valid.append (valid_cupPow false a 0) ⟨?_, ?_, ?_⟩
    · show 2 * a + 0 ≤ 2 * a + 0
      omega
    · show 2 * a + 0 + 2 ≤ 2 * a + 0 - 0 + 2
      omega
    · show 2 * a + 0 - 0 + 2 - 2 + 0 = 2 * a
      omega
  have h₁ := IsotopicB.block_up_list (cupPow a) (valid_cupPow (L := L) false a 0)
    [Slice.cap 0, Slice.cup 0] [] [] hv
  rw [List.append_nil, List.append_nil, List.nil_append, List.nil_append] at h₁
  have e : cupPow (a + 1) ++ [Slice.cup (2 * a)] = (cupPow a ++
      ([Slice.cap 0, Slice.cup 0] : List (Slice L)).map (Slice.shift (2 * a))) := by
    rw [cupPow_succ_right, List.append_assoc]
    rfl
  rw [e] at h₀
  rw [mulW_succ, deg_cupPow]
  exact h₀.trans h₁

end PlanarAlgebraB.GJS
