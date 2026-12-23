/-
The Jones state sum and the Kauffman state sum:
`δ V = (-A ^ 3) ^ (-w) ⟨D⟩` at `t ^ (1 / 2) = A ^ (-2)`.
-/
import Canon.Lemmas.Diagram.CircleCount
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Jones state sum and the Kauffman state sum

The Jones polynomial of an oriented diagram `D` with writhe `w` is `δ⁻¹ (-A ^ 3) ^ (-w) ⟨D⟩`,
rewritten in `t ^ (1 / 2) = A ^ (-2)`, where `⟨D⟩` is the Kauffman bracket and
`δ = -A ^ 2 - A ^ (-2)`.  This file proves that the two state sums

* `∑ A ^ a * A⁻¹ ^ b * (-A ^ 2 - A⁻¹ ^ 2) ^ c` (the Kauffman bracket) and
* `(-1) ^ n * x ^ p * x⁻¹ ^ (2 * m) * ∑ x ^ b * (-x - x⁻¹) ^ (c - 1)` (the Jones polynomial in
  `x = t ^ (1 / 2)`)

of a diagram with `n` crossings, `p` positive and `m` negative, the sums running over the states
with `a` crossings `A`-smoothed, `b` crossings `B`-smoothed and `c` circles, are related in this
way.  Both sums are written out in every statement: the file imports neither of the files that
name them, so that the tests of both definitions can use these lemmas.

* `LinkPoly.one_le_numCircles`: a state of a diagram with a crossing or a loop has a circle.
* `LinkPoly.writhe_eq_sub`: the writhe is `p - m`.
* `LinkPoly.map_bracketSum`, `LinkPoly.eval₂_bracketSum`, `LinkPoly.map_jonesSum`,
  `LinkPoly.eval₂_jonesSum`: ring homomorphisms carry state sums to state sums, and the state sum
  at a unit of a ring is the value of the Laurent polynomial there.
* `LinkPoly.delta_mul_jonesSum_eq_bracketSum`: `δ` times the Jones state sum at `x = A⁻¹ ^ 2` is
  `(-A ^ 3) ^ (-w)` times the Kauffman state sum at `A`, for a unit `A` of any commutative ring.
* `LinkPoly.delta_mul_eval₂_jonesSum_eq_bracketSum`: the same for Laurent polynomials.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Every state of a diagram with a crossing or a loop has at least one circle. -/
theorem one_le_numCircles (D : PD) (h : 0 < D.numCrossings ∨ 0 < D.loops) (s : D.State) :
    1 ≤ D.numCircles s := by
  rw [PD.numCircles_eq]
  rcases h with h | h
  · have : Nonempty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      ⟨Quotient.mk _ (⟨0, h⟩, 0)⟩
    have := Nat.card_pos (α := Quotient (StateCircles.circleSetoid D.edge (D.smooth s)))
    unfold StateCircles.numCircles
    omega
  · omega

/-- The writhe is the number of positive crossings minus the number of negative crossings. -/
theorem writhe_eq_sub (D : PD) (o : D.Orientation) :
    D.writhe o = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card := by
  unfold PD.writhe
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => D.sign o c = 1)]
  have h1 : ∑ c ∈ Finset.univ.filter (fun c => D.sign o c = 1), D.sign o c =
      (Finset.univ.filter fun c => D.sign o c = 1).card := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun c hc => (Finset.mem_filter.mp hc).2)]
    simp
  have h2 : (Finset.univ.filter fun c => ¬ D.sign o c = 1) =
      Finset.univ.filter fun c => D.sign o c = -1 := by
    ext c
    rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  have h3 : ∑ c ∈ Finset.univ.filter (fun c => D.sign o c = -1), D.sign o c =
      -((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun c hc => (Finset.mem_filter.mp hc).2)]
    simp
  rw [h1, h2, h3]
  ring



/-- The numbers of positive and of negative crossings add up to the number of crossings. -/
theorem card_pos_add_card_neg (D : PD) (o : D.Orientation) :
    (Finset.univ.filter fun c => D.sign o c = 1).card +
      (Finset.univ.filter fun c => D.sign o c = -1).card = D.numCrossings := by
  have h2 : (Finset.univ.filter fun c => ¬ D.sign o c = 1) =
      Finset.univ.filter fun c => D.sign o c = -1 := by
    ext c
    rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
    (p := fun c => D.sign o c = 1)
  rw [h2, Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- The numbers of crossings with the `A`- and with the `B`-smoothing add up to the number of
crossings. -/
theorem card_false_add_card_true (D : PD) (s : D.State) :
    (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = D.numCrossings := by
  have h2 : (Finset.univ.filter fun c => ¬ s c = false) =
      Finset.univ.filter fun c => s c = true := by
    ext c
    simp
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
    (p := fun c => s c = false)
  rw [h2, Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- **The Jones state sum and the Kauffman bracket.**  Let `A` be a unit of a commutative ring and
`x = A⁻¹ ^ 2`.  For an oriented diagram with a crossing or a loop, `-A ^ 2 - A⁻¹ ^ 2` times the
Jones state sum at `x` is `(-A ^ 3) ^ (-w)` times the Kauffman state sum at `A`, where `w` is the
writhe.  Both state sums are written out, so that the statement does not depend on the files
that name them. -/
theorem delta_mul_jonesSum_eq_bracketSum (A x : Rˣ) (hx : x = A⁻¹ ^ 2) (D : PD)
    (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      ((-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1)) =
    (((-A ^ 3) ^ (-D.writhe o) : Rˣ) : R) *
      (∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
          ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s) := by
  subst hx
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  set m := (Finset.univ.filter fun c => D.sign o c = -1).card with hm
  have hn : p + m = D.numCrossings := card_pos_add_card_neg D o
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hx1 : (((A⁻¹ ^ 2 : Rˣ)) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by simp
  have hx2 : ((((A⁻¹ ^ 2)⁻¹ : Rˣ)) : R) = (A : R) ^ 2 := by simp
  -- the prefactor
  have hg : (((-A ^ 3) ^ (-D.writhe o) : Rˣ) : R) =
      (-(A : R) ^ 3) ^ m * (-((A⁻¹ : Rˣ) : R) ^ 3) ^ p := by
    have hw : -D.writhe o = (m : ℤ) - (p : ℤ) := by rw [writhe_eq_sub]; ring
    have hinv : (-A ^ 3 : Rˣ)⁻¹ = -A⁻¹ ^ 3 := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_mul_eq_one]
      ext
      simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
      calc -((A⁻¹ : Rˣ) : R) ^ 3 * -(A : R) ^ 3 = ((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 3 := by ring
        _ = 1 := by rw [hab, one_pow]
    rw [hw, zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, hinv]
    simp
  have hN : (-1 : R) ^ D.numCrossings = (-1) ^ (p + m) := by rw [hn]
  rw [hg, hx1, hx2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, hN]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ : ∃ k, D.numCircles s = k + 1 :=
    ⟨D.numCircles s - 1, (Nat.sub_add_cancel (one_le_numCircles D h s)).symm⟩
  have hs : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = p + m :=
    (card_false_add_card_true D s).trans hn.symm
  rw [hk, Nat.add_sub_cancel]
  generalize (Finset.univ.filter fun c => s c = false).card = a at hs ⊢
  generalize (Finset.univ.filter fun c => s c = true).card = b at hs ⊢
  generalize (A : R) = u at hab ⊢
  generalize ((A⁻¹ : Rˣ) : R) = v at hab ⊢
  have e1 : ∀ j : ℕ, (u * v) ^ j = 1 := fun j => by rw [hab, one_pow]
  have hv : v ^ (2 * p + 2 * b + a) = v ^ (3 * p + b + m) := by
    congr 1
    omega
  calc (-u ^ 2 - v ^ 2) * ((-1) ^ (p + m) * (v ^ 2) ^ p * (u ^ 2) ^ (2 * m) *
        ((v ^ 2) ^ b * (-v ^ 2 - u ^ 2) ^ k))
      = (-u ^ 2 - v ^ 2) * ((-1) ^ (p + m) * (v ^ 2) ^ p * (u ^ 2) ^ (2 * m) *
        ((v ^ 2) ^ b * (-v ^ 2 - u ^ 2) ^ k)) * (u * v) ^ a := by rw [e1, mul_one]
    _ = (-u ^ 2 - v ^ 2) ^ (k + 1) * (-1) ^ (p + m) * u ^ (4 * m + a) *
          v ^ (2 * p + 2 * b + a) := by ring
    _ = (-u ^ 2 - v ^ 2) ^ (k + 1) * (-1) ^ (p + m) * u ^ (4 * m + a) *
          v ^ (3 * p + b + m) := by rw [hv]
    _ = (-u ^ 3) ^ m * (-v ^ 3) ^ p * (u ^ a * v ^ b * (-u ^ 2 - v ^ 2) ^ (k + 1)) *
          (u * v) ^ m := by ring
    _ = (-u ^ 3) ^ m * (-v ^ 3) ^ p * (u ^ a * v ^ b * (-u ^ 2 - v ^ 2) ^ (k + 1)) := by
      rw [e1, mul_one]



variable {S : Type*} [CommRing S]

/-- A ring homomorphism carries the Kauffman state sum at `A` to the Kauffman state sum at the
image of `A`; the sum is written out. -/
theorem map_bracketSum (f : R →+* S) (A : Rˣ) (D : PD) :
    f (∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s) =
      ∑ s : D.State, ((Units.map (f : R →* S) A : Sˣ) : S) ^
          (Finset.univ.filter fun c => s c = false).card *
        (((Units.map (f : R →* S) A)⁻¹ : Sˣ) : S) ^ (Finset.univ.filter fun c => s c = true).card *
        (-((Units.map (f : R →* S) A : Sˣ) : S) ^ 2 -
          (((Units.map (f : R →* S) A)⁻¹ : Sˣ) : S) ^ 2) ^ D.numCircles s := by
  simp [map_sum]

/-- A ring homomorphism carries the Jones state sum at `x` to the Jones state sum at the image
of `x`; the sum is written out. -/
theorem map_jonesSum (f : R →+* S) (x : Rˣ) (D : PD) (o : D.Orientation) :
    f ((-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1)) =
      (-1) ^ D.numCrossings *
        ((Units.map (f : R →* S) x : Sˣ) : S) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        (((Units.map (f : R →* S) x)⁻¹ : Sˣ) : S) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, ((Units.map (f : R →* S) x : Sˣ) : S) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-((Units.map (f : R →* S) x : Sˣ) : S) - (((Units.map (f : R →* S) x)⁻¹ : Sˣ) : S)) ^
            (D.numCircles s - 1) := by
  simp [map_sum]

/-- Evaluating the variable of a Laurent polynomial at a unit `x` carries the unit `T` to `x`. -/
theorem map_eval₂_unit_T (x : Rˣ) :
    Units.map ((eval₂ (Int.castRingHom R) x : ℤ[T;T⁻¹] →+* R) : ℤ[T;T⁻¹] →* R)
      (isUnit_T 1).unit = x := by
  ext
  simp [eval₂_T]

/-- The Kauffman state sum at a unit `A` of a commutative ring is the value at `A` of the Kauffman
state sum in the ring of Laurent polynomials; both sums are written out. -/
theorem eval₂_bracketSum (A : Rˣ) (D : PD) :
    eval₂ (Int.castRingHom R) A
      (∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^ D.numCircles s) =
      ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  rw [map_bracketSum, map_eval₂_unit_T]



/-- The Jones state sum at a unit `x` of a commutative ring is the value at `x` of the Jones state
sum in the ring of Laurent polynomials; both sums are written out. -/
theorem eval₂_jonesSum (x : Rˣ) (D : PD) (o : D.Orientation) :
    eval₂ (Int.castRingHom R) x
      ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1)) =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) := by
  rw [map_jonesSum, map_eval₂_unit_T]

/-- The inverse of the unit `T` of the ring of Laurent polynomials is `T⁻¹`. -/
theorem unit_T_inv : ((isUnit_T (R := ℤ) 1).unit)⁻¹ = (isUnit_T (R := ℤ) (-1)).unit := by
  rw [inv_eq_iff_mul_eq_one]
  apply Units.ext
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← T_add, Units.val_one]
  exact T_zero

/-- The integer powers of `-A ^ 3` in the ring of Laurent polynomials in `A`. -/
theorem val_neg_unit_T_pow_three_zpow (z : ℤ) :
    (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ z.natAbs * T (3 * z) := by
  have base : ∀ n : ℕ, (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ n * T (3 * n) := by
    intro n
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
      T_pow, neg_pow, T_pow]
    congr 2
    push_cast
    ring
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, base, Int.natAbs_natCast]
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      Units.inv_eq_of_mul_eq_one_right]
    rw [base]
    calc (-1 : ℤ[T;T⁻¹]) ^ n * T (3 * n) * ((-1) ^ n * T (3 * -(n : ℤ)))
        = ((-1) ^ n * (-1) ^ n) * (T (3 * n) * T (3 * -(n : ℤ))) := by ring
      _ = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, ← T_add, mul_neg, add_neg_cancel]
        exact T_zero

/-- **The Jones polynomial from the Kauffman bracket.**  For an oriented diagram with a crossing
or a loop, the Jones state sum, with `A ^ (-2)` substituted for its variable `t ^ (1 / 2)` and
multiplied by `δ = -A ^ 2 - A ^ (-2)`, is `(-A ^ 3) ^ (-w)` times the Kauffman state sum, `w` the
writhe.  Both state sums are written out, so that the statement does not depend on the files
that name them. -/
theorem delta_mul_eval₂_jonesSum_eq_bracketSum (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit
      ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1)) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) *
        (∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^ D.numCircles s) := by
  have hx : (isUnit_T (R := ℤ) (-2)).unit = ((isUnit_T (R := ℤ) 1).unit)⁻¹ ^ 2 := by
    rw [unit_T_inv]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec, T_pow]
    rfl
  have key := delta_mul_jonesSum_eq_bracketSum (isUnit_T (R := ℤ) 1).unit
    (isUnit_T (R := ℤ) (-2)).unit hx D o h
  have h1 : (-T 2 - T (-2) : ℤ[T;T⁻¹]) =
      -(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 := by
    rw [unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow]
    rfl
  have h2 : (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^ (-D.writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) := by
    rw [val_neg_unit_T_pow_three_zpow, Int.natAbs_neg]
    congr 2
    ring
  rw [map_jonesSum, map_eval₂_unit_T, h1, key, h2]

end LinkPoly
