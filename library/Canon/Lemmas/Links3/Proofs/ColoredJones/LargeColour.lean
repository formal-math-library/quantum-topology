import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum
import Canon.Published3.ColoredJones.LargeColour
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.Inverse

/-!
# The weights of the state sum in a variable colour

The proof of the Melvin–Morton conjecture writes the coloured Jones polynomials in all colours at
once as a state sum over labels `0, 1, 2, …`.  The weight of a positive crossing is the entry of the
official large colour R-matrix, and that of a negative crossing is the entry at the inverse
variables, in a rescaled basis: the scalar `LargeColour.gauge` of a label is the same for both
signs.  The weights of the turning edges are the official ones.  The variables `q^{1/2}` and
`x^{1/2}` are the squares of the variables `A` and `Z` of the state sum.

## Main definitions

* `Published3.Links.LargeColour.gauge`: the scalar of a basis vector.

## Main results

* `Published3.Links.LargeColour.colourEntry_mul_gauge`
* `Published3.Links.LargeColour.colourWeight_mul_gauge`
* `Published3.Links.LargeColour.colourWeight_eq`
* `Published3.Links.LargeColour.edgeWeight_eq`
* `Published3.Links.LargeColour.closingWeight_eq`
-/

noncomputable section

open Finset Published3.LargeColour

open Canon.MelvinMorton hiding gauge

namespace Published3.Links.LargeColour

section Ring

variable {R : Type*} [CommRing R] (A Z : Rˣ)

/-- The product `∏_{1 ≤ l ≤ j} (1 - x⁻¹ q^l)` for `q = A ^ 4` and `x = Z ^ 4`. -/
def colourPochhammer (j : ℕ) : R :=
  ∏ l ∈ range j, (1 - ((Z ^ (-4 : ℤ) * A ^ (4 * ((l : ℤ) + 1)) : Rˣ) : R))

/-- The scalar `q^(-j²/2) ∏_{1 ≤ l ≤ j} (1 - x⁻¹ q^l)` of the basis vector of index `j`, for
`q = A ^ 4` and `x = Z ^ 4`. -/
def gauge (j : ℕ) : R :=
  ((A ^ (-(2 * (j : ℤ) ^ 2)) : Rˣ) : R) * colourPochhammer A Z j

theorem monomial_mul (a b c d : ℤ) :
    Z ^ a * A ^ b * (Z ^ c * A ^ d) = Z ^ (a + c) * A ^ (b + d) := by
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]

theorem val_mul_one_sub (u v : Rˣ) : (u : R) * (1 - (v : R)) = u - ((u * v : Rˣ) : R) := by
  rw [mul_one_sub, Units.val_mul]

/-- The factors of the steps down from a label. -/
theorem prod_loweringFactor_mul (c k : ℕ) :
    (∏ i ∈ range k, loweringFactor A Z true (c + k) i) * colourPochhammer A Z c =
      ((Z ^ (2 * (k : ℤ)) * A ^ (-(2 * (c : ℤ) * k + k * (k + 1))) : Rˣ) : R) *
        colourPochhammer A Z (c + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∀ i, loweringFactor A Z true (c + (k + 1)) (i + 1) =
        loweringFactor A Z true (c + k) i := fun i => by
      rw [loweringFactor, loweringFactor, show ((i + 1 : ℕ) : ℤ) - (c + (k + 1) : ℕ) =
        (i : ℤ) - (c + k : ℕ) by push_cast; ring]
    have h2 : colourPochhammer A Z (c + (k + 1)) = colourPochhammer A Z (c + k) *
        (1 - ((Z ^ (-4 : ℤ) * A ^ (4 * (((c + k : ℕ) : ℤ) + 1)) : Rˣ) : R)) :=
      prod_range_succ _ _
    have h3 : loweringFactor A Z true (c + (k + 1)) 0 =
        ((Z ^ (2 : ℤ) * A ^ (-(2 * ((c : ℤ) + k + 1))) : Rˣ) : R) *
          (1 - ((Z ^ (-4 : ℤ) * A ^ (4 * (((c + k : ℕ) : ℤ) + 1)) : Rˣ) : R)) := by
      rw [loweringFactor, if_pos rfl, one_mul, val_mul_one_sub, mul_mul_mul_comm, ← zpow_add,
        ← zpow_add]
      congr 4
      push_cast
      ring
    have h4 : (Z ^ (2 * ((k + 1 : ℕ) : ℤ)) *
        A ^ (-(2 * (c : ℤ) * (k + 1 : ℕ) + (k + 1 : ℕ) * ((k + 1 : ℕ) + 1))) : Rˣ) =
        (Z ^ (2 * (k : ℤ)) * A ^ (-(2 * (c : ℤ) * k + k * (k + 1)))) *
          (Z ^ (2 : ℤ) * A ^ (-(2 * ((c : ℤ) + k + 1)))) := by
      rw [monomial_mul]
      congr 2
      push_cast
      ring
    rw [prod_range_succ', prod_congr rfl fun i _ => h1 i, h2, h3, h4,
      Units.val_mul (Z ^ (2 * (k : ℤ)) * A ^ (-(2 * (c : ℤ) * k + k * (k + 1)))), mul_right_comm,
      ih]
    ring

/-- The factors of the official coefficient. -/
theorem colourPochhammer_mul_prod (b k : ℕ) :
    colourPochhammer A Z b * (∏ l ∈ Icc 1 k,
        (1 - (((Z ^ 2) ^ (-2 : ℤ) * (A ^ 2) ^ (2 * ((b : ℤ) + l)) : Rˣ) : R))) =
      colourPochhammer A Z (b + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (Nat.le_add_left 1 k), ← mul_assoc, ih, ← add_assoc, colourPochhammer,
      colourPochhammer, prod_range_succ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 4
    push_cast
    ring_nf

/-- The entry of a crossing from the two products of steps. -/
theorem entry_aux {U₁ U₂ V₁ V₂ V₃ V₄ W : Rˣ} {B P₁ P₂ P₃ P₄ L O : R} (hl : L * P₁ = W * P₂)
    (ho : P₃ * O = P₄) (hu : U₁ * (V₁ * V₂) * W = U₂ * (V₃ * V₄)) :
    U₁ * B * L * (V₁ * P₄ * (V₂ * P₁)) = B * O * U₂ * (V₃ * P₃ * (V₄ * P₂)) := by
  have h := congrArg Units.val hu
  simp only [Units.val_mul] at h
  linear_combination (U₁ * B * V₁ * V₂ * P₄) * hl + B * P₄ * P₂ * h - B * U₂ * V₃ * V₄ * P₂ * ho

/-- A positive crossing. -/
theorem colourEntry_true_mul_gauge (c b k : ℕ) :
    colourEntry A Z true (c + k) b k * (gauge A Z (b + k) * gauge A Z c) =
      coefficient (A ^ 2) (Z ^ 2) (c + k) b k * (gauge A Z b * gauge A Z (c + k)) := by
  have h2 : ∀ (u : Rˣ) (e : ℤ), (u ^ 2) ^ e = u ^ (2 * e) := fun u e => by
    rw [← zpow_natCast, ← zpow_mul]
    rfl
  rw [colourEntry, coefficient, QuantumGroup.otherQBinom_eq]
  refine entry_aux (prod_loweringFactor_mul A Z c k) (colourPochhammer_mul_prod A Z b k) ?_
  rw [h2, h2, leadingUnit, entryShift, if_pos rfl, if_pos rfl, ← zpow_mul, ← zpow_add,
    ← zpow_add, mul_assoc (Z ^ _), mul_mul_mul_comm, ← zpow_add, ← zpow_add, ← zpow_add,
    mul_assoc (Z ^ _), ← zpow_add]
  congr 2 <;> push_cast <;> ring

/-- The products at the inverse variables. -/
theorem colourPochhammer_inv (j : ℕ) : colourPochhammer A⁻¹ Z⁻¹ j =
    (-1) ^ j * ((Z ^ (4 * (j : ℤ)) * A ^ (-(2 * (j : ℤ) * (j + 1))) : Rˣ) : R) *
      colourPochhammer A Z j := by
  induction j with
  | zero => simp [colourPochhammer]
  | succ j ih =>
    have h1 : (1 - ((Z⁻¹ ^ (-4 : ℤ) * A⁻¹ ^ (4 * ((j : ℤ) + 1)) : Rˣ) : R)) =
        -((Z ^ (4 : ℤ) * A ^ (-(4 * ((j : ℤ) + 1))) : Rˣ) : R) *
          (1 - ((Z ^ (-4 : ℤ) * A ^ (4 * ((j : ℤ) + 1)) : Rˣ) : R)) := by
      rw [neg_mul, val_mul_one_sub, mul_mul_mul_comm, ← zpow_add, ← zpow_add, inv_zpow', inv_zpow']
      simp
    have h2 : Z ^ (4 * ((j + 1 : ℕ) : ℤ)) *
        A ^ (-(2 * ((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) + 1))) =
        (Z ^ (4 * (j : ℤ)) * A ^ (-(2 * (j : ℤ) * (j + 1)))) *
          (Z ^ (4 : ℤ) * A ^ (-(4 * ((j : ℤ) + 1)))) := by
      rw [monomial_mul]
      congr 2
      push_cast
      ring
    rw [colourPochhammer, prod_range_succ, ← colourPochhammer, ih, h1, h2, colourPochhammer,
      colourPochhammer, prod_range_succ, Units.val_mul (_ * _) (_ * _), pow_succ]
    ring

/-- The unit by which the scalar of a label changes when the variables are inverted. -/
def gaugeUnit (j : ℕ) : Rˣ :=
  (-1) ^ j * (Z ^ (4 * (j : ℤ)) * A ^ (2 * (j : ℤ) ^ 2 - 2 * j))

/-- The scalars at the inverse variables. -/
theorem gauge_inv (j : ℕ) : gauge A⁻¹ Z⁻¹ j = gaugeUnit A Z j * gauge A Z j := by
  have h : A⁻¹ ^ (-(2 * (j : ℤ) ^ 2)) * (Z ^ (4 * (j : ℤ)) * A ^ (-(2 * (j : ℤ) * (j + 1)))) =
      Z ^ (4 * (j : ℤ)) * A ^ (2 * (j : ℤ) ^ 2 - 2 * j) * A ^ (-(2 * (j : ℤ) ^ 2)) := by
    rw [inv_zpow', mul_left_comm, ← zpow_add, mul_assoc (Z ^ _), ← zpow_add]
    congr 2
    ring
  have h' := congrArg Units.val h
  rw [gauge, gauge, gaugeUnit, colourPochhammer_inv]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h' ⊢
  linear_combination (-1) ^ j * colourPochhammer A Z j * h'

/-- The units of the labels at a crossing. -/
theorem gaugeUnit_mul (b c k : ℕ) : gaugeUnit A Z (b + k) * gaugeUnit A Z c =
    gaugeUnit A Z b * gaugeUnit A Z (c + k) *
      A ^ (-4 * (k : ℤ) * ((c + k : ℕ) - b - k)) := by
  rw [gaugeUnit, gaugeUnit, gaugeUnit, gaugeUnit, mul_mul_mul_comm, mul_mul_mul_comm ((-1) ^ b),
    ← pow_add, ← pow_add, monomial_mul, monomial_mul, mul_assoc, mul_assoc (Z ^ _), ← zpow_add,
    add_right_comm, add_assoc b]
  congr 3 <;> push_cast <;> ring

/-- **The entries of a crossing.**  At a positive crossing the entry of the state sum is the
official coefficient in the basis rescaled by `gauge`; at a negative crossing it is the official
coefficient at the inverse variables, in the same basis. -/
theorem colourEntry_mul_gauge (pos : Bool) {a k : ℕ} (h : k ≤ a) (b : ℕ) :
    colourEntry A Z pos a b k * (gauge A Z (b + k) * gauge A Z (a - k)) =
      coefficient (A ^ (if pos then 2 else -2 : ℤ)) (Z ^ (if pos then 2 else -2 : ℤ)) a b k *
        (gauge A Z b * gauge A Z a) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]
  cases pos
  · have hu := congrArg Units.val (gaugeUnit_mul A Z b c k)
    have hi : ∀ v : Rˣ, v⁻¹ ^ 2 = v ^ (if false then 2 else -2 : ℤ) := fun v => by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      rfl
    have h := colourEntry_true_mul_gauge A⁻¹ Z⁻¹ c b k
    rw [gauge_inv, gauge_inv, gauge_inv, gauge_inv, hi, hi] at h
    rw [VolumeConjecture.Expansion.colourEntry_false_eq]
    refine (Units.mul_right_inj (gaugeUnit A Z b * gaugeUnit A Z (c + k))).1 ?_
    simp only [Units.val_mul] at hu ⊢
    linear_combination h -
      colourEntry A⁻¹ Z⁻¹ true (c + k) b k * gauge A Z (b + k) * gauge A Z c * hu
  · exact colourEntry_true_mul_gauge A Z c b k

/-- **The weight of a crossing.**  The lower strand passes from `l` to `l'` and the upper one from
`u` to `u'`.  The weight is the entry of the official large colour R-matrix, at the inverse
variables for a negative crossing, in the basis rescaled by `gauge`. -/
theorem colourWeight_mul_gauge (pos : Bool) (u l u' l' : ℕ) :
    colourWeight A Z pos u l u' l' * (gauge A Z u' * gauge A Z l') =
      rMatrix (A ^ (if pos then 2 else -2 : ℤ)) (Z ^ (if pos then 2 else -2 : ℤ)) (u', l') (l, u) *
        (gauge A Z u * gauge A Z l) := by
  rw [colourWeight, rMatrix]
  by_cases h : l' ≤ l ∧ l' + u' = l + u
  · have h' : u ≤ u' ∧ u' + l' = l + u := by omega
    have e := colourEntry_mul_gauge A Z pos (Nat.sub_le l l') u
    rw [if_pos h, if_pos h']
    rw [Nat.sub_sub_self h.1, show u + (l - l') = u' by omega] at e
    rw [e, show u' - u = l - l' by omega]
  · have h' : ¬(u ≤ u' ∧ u' + l' = l + u) := by omega
    rw [if_neg h, if_neg h', zero_mul, zero_mul]

/-- **The weight of an edge** of rotation `t` is the scalar of the power `-t` of the official
pivotal element. -/
theorem edgeWeight_eq (t : ℤ) (a : ℕ) :
    edgeWeight A Z t a = pivotalWeight (A ^ 2) (Z ^ 2) (-t) a := by
  rw [edgeWeight, pivotalWeight, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_zpow, ← zpow_mul,
    ← zpow_mul]
  congr 3 <;> push_cast <;> ring

end Ring

section Field

variable {K : Type*} [Field K] {A Z : Kˣ}

/-- The scalars do not vanish when `x` is not a power of `q` with a positive exponent. -/
theorem gauge_ne_zero {j : ℕ} (h : ∀ l : ℕ, l < j → Z ^ 4 ≠ A ^ (4 * (l + 1))) :
    gauge A Z j ≠ 0 := by
  refine mul_ne_zero (Units.ne_zero _) (prod_ne_zero_iff.2 fun l hl h0 => h l (mem_range.1 hl) ?_)
  have h1 : Z ^ (-4 : ℤ) * A ^ (4 * ((l : ℤ) + 1)) = 1 := Units.ext (sub_eq_zero.1 h0).symm
  rw [zpow_neg, inv_mul_eq_one] at h1
  exact_mod_cast h1

/-- Over a field and for `x` not a power of `q` with a positive exponent, the weights of the
crossings are the entries of the official R-matrix in the rescaled basis. -/
theorem colourWeight_eq (h : ∀ l : ℕ, Z ^ 4 ≠ A ^ (4 * (l + 1))) (pos : Bool) (u l u' l' : ℕ) :
    colourWeight A Z pos u l u' l' =
      rMatrix (A ^ (if pos then 2 else -2 : ℤ)) (Z ^ (if pos then 2 else -2 : ℤ)) (u', l') (l, u) *
        (gauge A Z u * gauge A Z l) / (gauge A Z u' * gauge A Z l') := by
  have hg : ∀ j, gauge A Z j ≠ 0 := fun j => gauge_ne_zero fun l _ => h l
  rw [eq_div_iff (mul_ne_zero (hg _) (hg _)), colourWeight_mul_gauge]

/-- **The weight of an edge round the axis**, on the irreducible module of dimension `N`, is the
scalar of the inverse of the official pivotal element, with the sign `(-1) ^ (N - 1)` of the
bracket. -/
theorem closingWeight_eq (N : ℕ) (a : Fin N) :
    closingWeight A N a = (-1) ^ (N - 1) * pivotalWeight (A ^ 2) ((A ^ 2) ^ N) (-1) a := by
  have hN : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by have := a.isLt; omega
  have h1 : (-1 : Kˣ) ^ (-((N : ℤ) - 1 - 2 * (a : ℕ))) = (-1) ^ (N - 1) := by
    rw [show -((N : ℤ) - 1 - 2 * (a : ℕ)) = ((N - 1 : ℕ) : ℤ) + 2 * ((a : ℕ) - (N - 1 : ℕ)) by
      rw [hN]; ring, zpow_add, zpow_mul, zpow_natCast]
    simp
  rw [closingWeight, pivotalWeight, ← neg_one_mul (A ^ 2), mul_zpow]
  simp only [Canon.QHolonomicity.WeightModule.irreducible]
  rw [h1, Units.val_mul, ← zpow_natCast (A ^ 2) N, ← zpow_add, ← zpow_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  congr 3
  ring

end Field

end Published3.Links.LargeColour

end
