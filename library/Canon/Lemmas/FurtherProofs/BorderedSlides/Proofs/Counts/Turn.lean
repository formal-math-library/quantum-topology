/-
The darts along a side of a beta circle.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Domains

/-!
# The darts along a side of a beta circle

Each side of a beta circle is passed through by a permutation of the darts, from the dart of one
face to that of the next.  A band is the function that counts the faces of a stretch of a side; its
alternating sum round a crossing sees only the two ends.

## Main definitions

* `FurtherProofs.BorderedSlides.turn`: the permutation.
* `FurtherProofs.BorderedSlides.crossing`: the darts at a crossing.
* `FurtherProofs.BorderedSlides.band`: the faces of a stretch.

## Main results

* `FurtherProofs.BorderedSlides.turn_zpow_ne`: the two sides of a circle are different.
* `FurtherProofs.BorderedSlides.cornerSum_band`: the ends of a band.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap}

variable (M) in
/-- To the next face along a side of a beta circle. -/
def turn : Equiv.Perm M.Dart where
  toFun d := M.sB (M.fA d)
  invFun d := M.fA (M.sB d)
  left_inv d := by simp
  right_inv d := by simp

/-- The next dart along a side. -/
theorem turn_apply (d : M.Dart) : turn M d = M.sB (M.fA d) := rfl

/-- One step more along a side. -/
theorem turn_zpow_add_one (i : ℤ) (a : M.Dart) :
    (turn M ^ (i + 1)) a = M.sB (M.fA ((turn M ^ i) a)) := by
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, turn_apply]

/-- Along an edge the direction changes. -/
theorem sB_turn_zpow (i : ℤ) (a : M.Dart) :
    M.sB ((turn M ^ i) a) = (turn M ^ (-i)) (M.sB a) := by
  have h : SemiconjBy (Function.Involutive.toPerm M.sB M.sB_sB) (turn M) (turn M)⁻¹ :=
    Equiv.ext fun x => by
      show M.sB (M.sB (M.fA x)) = M.fA (M.sB (M.sB x))
      simp
  have := congrArg (fun p : Equiv.Perm M.Dart => p a) (h.zpow_right i).eq
  rw [inv_zpow', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
  exact this

/-- Across the alpha axis the next face begins. -/
theorem fA_turn_zpow (i : ℤ) (a : M.Dart) :
    M.fA ((turn M ^ i) a) = M.sB ((turn M ^ (i + 1)) a) := by
  rw [turn_zpow_add_one, M.sB_sB]

/-- The other side is passed through in the same way. -/
theorem fB_turn_zpow (i : ℤ) (a : M.Dart) :
    M.fB ((turn M ^ i) a) = (turn M ^ i) (M.fB a) := by
  have h : SemiconjBy (Function.Involutive.toPerm M.fB M.fB_fB) (turn M) (turn M) :=
    Equiv.ext fun x => by
      show M.fB (M.sB (M.fA x)) = M.sB (M.fA (M.fB x))
      rw [← M.sB_fB, M.fA_fB]
  exact congrArg (fun p : Equiv.Perm M.Dart => p a) (h.zpow_right i).eq

/-- Along a side the orientation of the quadrants stays the same. -/
theorem parity_turn_zpow (i : ℤ) (a : M.Dart) : M.parity ((turn M ^ i) a) = M.parity a := by
  induction i with
  | zero => simp
  | succ i ih => rw [turn_zpow_add_one, M.parity_sB, M.parity_fA, ih, Bool.not_not]
  | pred i ih =>
    have h := turn_zpow_add_one (-(i : ℤ) - 1) a
    rw [sub_add_cancel] at h
    rw [← ih, h, M.parity_sB, M.parity_fA, Bool.not_not]

/-- **The two sides of a circle are different**: no dart is reached from `a` along its side both
across the circle and along an edge. -/
theorem turn_zpow_ne (i : ℤ) (a : M.Dart) : (turn M ^ i) a ≠ M.sB (M.fB a) := by
  intro h
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' i
  · set c := (turn M ^ j) a with hc
    have ha : a = (turn M ^ (-j)) c := by simp [hc]
    have h1 : (turn M ^ j) c = (turn M ^ j) (M.sB (M.fB c)) := by
      calc (turn M ^ j) c = (turn M ^ (2 * j)) a := by
            rw [hc, two_mul, zpow_add, Equiv.Perm.mul_apply]
        _ = M.sB (M.fB ((turn M ^ (-j)) c)) := by rw [h, ← ha]
        _ = _ := by rw [fB_turn_zpow, sB_turn_zpow, neg_neg]
    have h2 := (turn M ^ j).injective h1
    exact M.sB_ne_fB c (by simpa using congrArg M.sB h2)
  · set c := (turn M ^ j) a with hc
    have ha : a = (turn M ^ (-j)) c := by simp [hc]
    have h1 : (turn M ^ j) (turn M c) = (turn M ^ j) (M.sB (M.fB c)) := by
      calc (turn M ^ j) (turn M c) = (turn M ^ (2 * j + 1)) a := by
            rw [hc, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_assoc, ← zpow_one_add,
              ← zpow_add]
            congr 2
            ring
        _ = M.sB (M.fB ((turn M ^ (-j)) c)) := by rw [h, ← ha]
        _ = _ := by rw [fB_turn_zpow, sB_turn_zpow, neg_neg]
    have h2 := (turn M ^ j).injective h1
    exact M.fA_ne_fB c (M.sB_injective h2)

/-! ### Crossings -/

/-- The darts at the crossing of a dart. -/
def crossing (z : M.Dart) : Set M.Dart := {d | AtCrossing z d}

/-- The four quadrants at a crossing. -/
theorem mem_crossing {z d : M.Dart} :
    d ∈ crossing z ↔ d = z ∨ d = M.fA z ∨ d = M.fB z ∨ d = M.fA (M.fB z) := Iff.rfl

/-- Opposite quadrants are different. -/
theorem fA_fB_ne (z : M.Dart) : M.fA (M.fB z) ≠ z := fun h =>
  M.fA_ne_fB z (by simpa using (congrArg M.fA h).symm)

/-- Neighbouring quadrants are different. -/
theorem fA_ne (z : M.Dart) : M.fA z ≠ z := M.ne_of_parity (by simp)

/-- Neighbouring quadrants are different. -/
theorem fB_ne (z : M.Dart) : M.fB z ≠ z := M.ne_of_parity (by simp)

/-- Neighbouring quadrants have opposite signs. -/
theorem dartSign_fA (z : M.Dart) : dartSign (M.fA z) = -dartSign z := by
  cases h : M.parity z <;> simp [dartSign, h]

/-- Neighbouring quadrants have opposite signs. -/
theorem dartSign_fB (z : M.Dart) : dartSign (M.fB z) = -dartSign z := by
  cases h : M.parity z <;> simp [dartSign, h]

/-- The quadrants at the ends of an edge have opposite signs. -/
theorem dartSign_sA (z : M.Dart) : dartSign (M.sA z) = -dartSign z := by
  cases h : M.parity z <;> simp [dartSign, h]

/-- The quadrants at the ends of an edge have opposite signs. -/
theorem dartSign_sB (z : M.Dart) : dartSign (M.sB z) = -dartSign z := by
  cases h : M.parity z <;> simp [dartSign, h]

/-- Along a side the sign stays the same. -/
theorem dartSign_turn_pow (i : ℕ) (a : M.Dart) : dartSign ((turn M ^ i) a) = dartSign a := by
  have := parity_turn_zpow i a
  rw [zpow_natCast] at this
  rw [dartSign, dartSign, this]

/-- A sign has square one. -/
theorem dartSign_mul_self (z : M.Dart) : dartSign z * dartSign z = 1 := by
  cases h : M.parity z <;> simp [dartSign, h]

open Classical in
/-- The function that is one at a dart. -/
def single (z d : M.Dart) : ℤ := if d = z then 1 else 0

/-- The value at the dart itself. -/
theorem single_self (z : M.Dart) : single z z = 1 := if_pos rfl

/-- The value at the other darts. -/
theorem single_of_ne {z d : M.Dart} (h : d ≠ z) : single z d = 0 := if_neg h

/-- Two such values agree if the darts are equal in both cases or in none. -/
theorem single_congr {z d z' d' : M.Dart} (h : d = z ↔ d' = z') : single z d = single z' d' := by
  by_cases hd : d = z
  · rw [hd, h.1 hd, single_self, single_self]
  · rw [single_of_ne hd, single_of_ne (h.not.1 hd)]

/-- Its alternating sums see the crossing of the dart. -/
theorem cornerSum_single (z d : M.Dart) :
    cornerSum (single z) d = dartSign d * dartSign z * (crossing z).indicator 1 d := by
  classical
  have hA : ∀ x y, M.fA x = y ↔ x = M.fA y := fun x y =>
    ⟨fun h => by rw [← h, M.fA_fA], fun h => by rw [h, M.fA_fA]⟩
  have hB : ∀ x y, M.fB x = y ↔ x = M.fB y := fun x y =>
    ⟨fun h => by rw [← h, M.fB_fB], fun h => by rw [h, M.fB_fB]⟩
  simp only [cornerSum, single, hA, hB, Set.indicator_apply, mem_crossing, Pi.one_apply]
  by_cases h0 : d = z
  · subst h0
    simp [(fA_ne d).symm, (fB_ne d).symm, dartSign_mul_self, ← M.fA_fB, (fA_fB_ne d).symm]
  by_cases h1 : d = M.fA z
  · subst h1
    simp [h0, M.fA_ne_fB, dartSign_fA, dartSign_mul_self, ← M.fA_fB, M.fA_injective.eq_iff,
      (fB_ne z).symm]
  by_cases h2 : d = M.fB z
  · subst h2
    simp [h0, (M.fA_ne_fB z).symm, dartSign_fB, dartSign_mul_self, ← M.fA_fB, (fA_ne _).symm]
  by_cases h3 : d = M.fA (M.fB z)
  · subst h3
    simp [h0, h1, h2, dartSign_fA, dartSign_fB, dartSign_mul_self, ← M.fA_fB]
  · simp [h0, h1, h2, h3, ← M.fA_fB]

/-! ### Bands -/

/-- The number of times that a dart or the other end of its edge is among the first `n` darts after
`a` along the side. -/
def band (a : M.Dart) (n : ℕ) (d : M.Dart) : ℤ :=
  ∑ i ∈ Finset.range n, (single ((turn M ^ (i + 1)) a) d + single ((turn M ^ (i + 1)) a) (M.sB d))

/-- A band is constant along beta edges. -/
theorem band_sB (a : M.Dart) (n : ℕ) (d : M.Dart) : band a n (M.sB d) = band a n d :=
  Finset.sum_congr rfl fun i _ => by rw [M.sB_sB, add_comm]

/-- A band is not negative. -/
theorem band_nonneg (a : M.Dart) (n : ℕ) (d : M.Dart) : 0 ≤ band a n d :=
  Finset.sum_nonneg fun i _ => by
    unfold single
    split_ifs <;> simp

/-- **The ends of a band.** -/
theorem cornerSum_band (a : M.Dart) (n : ℕ) (d : M.Dart) :
    cornerSum (band a n) d = dartSign d * dartSign a *
      ((crossing ((turn M ^ n) a)).indicator 1 d - (crossing a).indicator 1 d) := by
  classical
  have hstep : ∀ d, band a n d - band a n (M.fA d) =
      single ((turn M ^ n) a) d - single a d -
        (single ((turn M ^ n) a) (M.fA d) - single a (M.fA d)) := by
    intro d
    have h1 := Finset.sum_range_sub (fun i => single ((turn M ^ i) a) d) n
    have h2 := Finset.sum_range_sub (fun i => single ((turn M ^ i) a) (M.fA d)) n
    simp only [pow_zero, Equiv.Perm.one_apply] at h1 h2
    rw [← h1, ← h2, band, band, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : single ((turn M ^ (i + 1)) a) (M.sB d) = single ((turn M ^ i) a) (M.fA d) := by
      refine single_congr ?_
      rw [pow_succ', Equiv.Perm.mul_apply, turn_apply, M.sB_injective.eq_iff]
      exact ⟨fun h => by rw [h, M.fA_fA], fun h => by rw [← h, M.fA_fA]⟩
    have e2 : single ((turn M ^ (i + 1)) a) (M.sB (M.fA d)) = single ((turn M ^ i) a) d := by
      refine single_congr ?_
      rw [pow_succ', Equiv.Perm.mul_apply, ← turn_apply, (turn M).injective.eq_iff]
    rw [e1, e2]
    ring
  have hs : ∀ z, dartSign z = dartSign a → ∀ d, single z d - single z (M.fA d) -
      (single z (M.fB d) - single z (M.fA (M.fB d))) =
        dartSign d * dartSign a * (crossing z).indicator 1 d := fun z hz d => by
    rw [← hz, ← cornerSum_single, cornerSum]
    ring
  rw [mul_sub, ← hs _ (dartSign_turn_pow n a) d, ← hs _ rfl d]
  have h1 := hstep d
  have h2 := hstep (M.fB d)
  unfold cornerSum
  linarith

end FurtherProofs.BorderedSlides
