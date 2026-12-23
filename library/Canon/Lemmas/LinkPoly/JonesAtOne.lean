import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.StateCircles.StateSum
import Canon.Lemmas.StateCircles.Basic
import Canon.Lemmas.Khovanov.JonesStateSum
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Jones polynomial at `t = 1`: value and first derivative

For an oriented diagram `D` with `N ≥ 1` components, the Jones state sum at `t ^ (1 / 2) = 1` is
`(-2) ^ (N - 1)` (`LinkPoly.jonesAt_one`), and the derivative of the Jones polynomial at `1` with
respect to its variable `t ^ (1 / 2)` is given by the crossings between different components
(`LinkPoly.two_mul_sum_coeff_jones`): twice this derivative is `3 * (-2) ^ (N - 1)` times the sum
of the signs of these crossings.  This is the diagram form of the formula of Murakami for the
derivative of the Jones polynomial at `1`.

The value at `1` is the state sum of `(-2) ^ (circles)`, which collapses by the three-term relation
of `StateCircles.three_transitions`.  The derivative is read off the value of the state sum at the
dual number `1 + ε`; it reduces to the first moment of the same state sum, which is a sum of local
terms: smoothing one crossing merges two components, or splits one component, or leaves the number
of closed curves unchanged, according to the kind of the crossing.

No planarity is used.
-/

open Finset

namespace Diagram.PD

/-- Summing over the states of a diagram is summing over the sets of crossings that receive the
`A`-smoothing. -/
theorem sum_state_eq_sum_finset {M : Type*} [AddCommMonoid M] (D : PD)
    (f : Finset D.Crossing → M) :
    ∑ s : D.State, f (univ.filter fun c => s c = false) = ∑ T : Finset D.Crossing, f T := by
  refine Finset.sum_nbij' (fun s => univ.filter fun c => s c = false)
    (fun T c => decide (c ∉ T)) ?_ ?_ ?_ ?_ ?_
  · intro s _; exact mem_univ _
  · intro T _; exact mem_univ _
  · intro s _; funext c; cases h : s c <;> simp [h]
  · intro T _; ext c; simp
  · intro s _; rfl

/-- The sum over all states of `(-2) ^ (number of circles)` is, up to the sign
`(-1) ^ (number of crossings)`, the power `(-2) ^ (number of components)`. -/
theorem sum_neg_two_pow_numCircles (D : PD) :
    ∑ s : D.State, (-2 : ℤ) ^ D.numCircles s =
      (-1) ^ D.numCrossings * (-2) ^ D.numComponentsB := by
  have h := StateCircles.sum_states_neg_two_pow D.isSmoothingPair D.smooth_false_ne_smooth_true
    (fun c => ⟨(c, 0), rfl⟩)
  have hopp : (D.smooth fun _ => false) ∘ (D.smooth fun _ => true) = D.opp :=
    funext D.smooth_false_smooth_true
  rw [hopp, Fintype.card_fin] at h
  have e : ∀ s : D.State, (-2 : ℤ) ^ D.numCircles s =
      (-2) ^ StateCircles.numCircles D.edge (StateCircles.statePairing (D.smooth fun _ => false)
        (D.smooth fun _ => true) Prod.fst (univ.filter fun c => s c = false)) * (-2) ^ D.loops := by
    intro s
    rw [D.numCircles_eq, D.smooth_eq_statePairing, pow_add]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_mul,
    D.sum_state_eq_sum_finset fun T => (-2 : ℤ) ^ StateCircles.numCircles D.edge
      (StateCircles.statePairing (D.smooth fun _ => false) (D.smooth fun _ => true) Prod.fst T),
    h, D.numComponents_eq, pow_add, mul_assoc]

/-- In a diagram with at least one component every state has at least one circle. -/
theorem numCircles_pos (D : PD) (h : 0 < D.numComponentsB) (s : D.State) : 0 < D.numCircles s := by
  rw [D.numCircles_eq]
  rw [D.numComponents_eq] at h
  by_cases hl : 0 < D.loops
  · omega
  · have h1 : 0 < StateCircles.numCircles D.edge D.opp := by omega
    have hne : Nonempty (Quotient (StateCircles.circleSetoid D.edge D.opp)) :=
      (Nat.card_pos_iff.mp h1).1
    obtain ⟨q⟩ := hne
    have : Nonempty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      ⟨Quotient.mk _ q.out⟩
    have h2 : 0 < StateCircles.numCircles D.edge (D.smooth s) := Nat.card_pos
    omega

/-- The sum over all states of `(-2) ^ (number of circles - 1)`, for a diagram with at least one
component. -/
theorem sum_neg_two_pow_numCircles_sub_one (D : PD) (h : 0 < D.numComponentsB) :
    ∑ s : D.State, (-2 : ℤ) ^ (D.numCircles s - 1) =
      (-1) ^ D.numCrossings * (-2) ^ (D.numComponentsB - 1) := by
  have h1 := D.sum_neg_two_pow_numCircles
  have e : ∀ s : D.State, (-2 : ℤ) ^ D.numCircles s = (-2) ^ (D.numCircles s - 1) * (-2) := by
    intro s
    rw [← pow_succ, Nat.sub_add_cancel (D.numCircles_pos h s)]
  have e' : (-2 : ℤ) ^ D.numComponentsB = (-2) ^ (D.numComponentsB - 1) * (-2) := by
    rw [← pow_succ, Nat.sub_add_cancel h]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_mul, e', ← mul_assoc] at h1
  exact mul_right_cancel₀ (by norm_num) h1

end Diagram.PD

namespace LinkPoly

open Diagram

/-- **The Jones state sum at `t ^ (1 / 2) = 1`.** For an oriented diagram with at least one
component, the value is `(-2) ^ (number of components - 1)`. -/
theorem jonesAt_one {R : Type*} [CommRing R] (D : PD) (o : D.Orientation)
    (h : 0 < D.numComponentsB) : jonesAt (1 : Rˣ) D o = (-2) ^ (D.numComponentsB - 1) := by
  have hsum : ∑ s : D.State, ((1 : Rˣ) : R) ^ (univ.filter fun c => s c = true).card *
      (-((1 : Rˣ) : R) - (((1 : Rˣ)⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) =
      ((∑ s : D.State, (-2 : ℤ) ^ (D.numCircles s - 1) : ℤ) : R) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (-((1 : Rˣ) : R) - (((1 : Rˣ)⁻¹ : Rˣ) : R)) = -2 := by
      simp only [inv_one, Units.val_one]; ring
    rw [this]
    simp
  unfold jonesAt
  rw [hsum, D.sum_neg_two_pow_numCircles_sub_one h]
  simp only [Units.val_one, one_pow, mul_one, inv_one, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]
  simp

end LinkPoly

namespace Diagram.PD

open StateCircles

/-- The smoothing of a state uses the `B`-smoothing at the crossings where the state is `true`
and the `A`-smoothing elsewhere. -/
theorem smooth_eq_statePairing_true (D : PD) (s : D.State) :
    D.smooth s = statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
      (Prod.fst : D.Dart → D.Crossing) (univ.filter fun c => s c = true) := by
  funext d
  obtain ⟨c, i⟩ := d
  unfold statePairing
  by_cases h : s c = true
  · have hm : (c, i).1 ∈ univ.filter fun c => s c = true := by simpa using h
    rw [if_pos hm, smooth_apply, smooth_apply, h]
  · have hm : (c, i).1 ∉ univ.filter fun c => s c = true := by simpa using h
    have h' : s c = false := by simpa using h
    rw [if_neg hm, smooth_apply, smooth_apply, h']

/-- Summing over the states of a diagram is summing over the sets of crossings that receive the
`B`-smoothing. -/
theorem sum_state_eq_sum_finset_true {M : Type*} [AddCommMonoid M] (D : PD)
    (f : Finset D.Crossing → M) :
    ∑ s : D.State, f (univ.filter fun c => s c = true) = ∑ T : Finset D.Crossing, f T := by
  refine Finset.sum_nbij' (fun s => univ.filter fun c => s c = true)
    (fun T c => decide (c ∈ T)) ?_ ?_ ?_ ?_ ?_
  · intro s _; exact mem_univ _
  · intro T _; exact mem_univ _
  · intro s _; funext c; cases h : s c <;> simp [h]
  · intro T _; ext c; simp
  · intro s _; rfl

open Classical in
/-- The `B`-smoothing of a single crossing `v` of an oriented diagram, all other crossings being
passed through, compared with the diagram itself: the number of closed curves drops by one if the
two strands at `v` lie on different components, rises by one if they lie on the same component and
`v` is negative, and does not change if they lie on the same component and `v` is positive. -/
theorem two_mul_neg_two_pow_smoothOne (D : PD) (o : D.Orientation) (v : D.Crossing) :
    2 * (-2 : ℤ) ^ StateCircles.numCircles D.edge (triPairing (D.smooth fun _ => true)
        (D.smooth fun _ => false) Prod.fst (fun c => if c = v then 0 else 2)) =
      (-2) ^ StateCircles.numCircles D.edge D.opp *
        ((if D.sign o v = 1 then 2 else 0) - (if D.sign o v = -1 then 4 else 0) -
          3 * (if circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v)) := by
  have hS := D.isSmoothingPair.symm
  have hne : ∀ d, D.smooth (fun _ => true) d ≠ D.smooth (fun _ => false) d :=
    fun d h => D.smooth_false_ne_smooth_true d h.symm
  have hopp : (D.smooth fun _ => true) ∘ (D.smooth fun _ => false) = D.opp :=
    funext D.smooth_true_smooth_false
  have hB : D.smooth (fun _ => true) (v, 0) = (v, 1) ∨
      D.smooth (fun _ => true) (v, 0) = D.opp (v, 1) := by
    rw [smooth_apply]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hiff : circleSetoid D.edge D.opp (v, 0) (D.smooth (fun _ => true) (v, 0)) ↔
      circleSetoid D.edge D.opp (v, 0) (v, 1) := by
    rcases hB with h | h
    · rw [h]
    · rw [h]
      constructor
      · intro h'
        exact Setoid.trans' _ h' (Setoid.symm' _ (circleSetoid_right D.edge D.opp (v, 1)))
      · intro h'
        exact Setoid.trans' _ h' (circleSetoid_right D.edge D.opp (v, 1))
  by_cases hself : circleSetoid D.edge D.opp (v, 0) (v, 1)
  · have hself' : circleSetoid D.edge ((D.smooth fun _ => true) ∘ (D.smooth fun _ => false))
        (v, 0) (D.smooth (fun _ => true) (v, 0)) := by rw [hopp]; exact hiff.mpr hself
    have key := numCircles_smoothOne_self hS hne (v, 0) hself' o.out o.out_edge
      (fun x => by
        have := o.out_opp x
        rwa [← D.smooth_true_smooth_false] at this)
    rw [hopp] at key
    rw [if_pos hself]
    rcases D.sign_eq_one_or o v with h1 | h1
    · have := key.2 (D.out_smooth_true_of_sign_eq_one o v h1 0)
      rw [this, h1]
      norm_num
      ring
    · have := key.1 ((D.sign_eq_neg_one_iff o v).mp h1 0)
      rw [this, h1, pow_succ]
      norm_num
      ring
  · have hmix : ¬ circleSetoid D.edge ((D.smooth fun _ => true) ∘ (D.smooth fun _ => false))
        (v, 0) (D.smooth (fun _ => true) (v, 0)) := by
      rw [hopp]; exact fun h => hself (hiff.mp h)
    have key := numCircles_smoothOne_mixed hS hne (v, 0) hmix
    rw [hopp] at key
    rw [if_neg hself, ← key, pow_succ]
    rcases D.sign_eq_one_or o v with h1 | h1
    · rw [h1]; norm_num; ring
    · rw [h1]; norm_num; ring

open Classical in
/-- **First moment of the state sum at loop value `-2`.** Twice the sum over all states of
`(number of B-smoothings) * (-2) ^ (number of circles)` is a sum of local contributions of the
crossings. -/
theorem two_mul_sum_card_mul_neg_two_pow (D : PD) (o : D.Orientation) :
    2 * ∑ s : D.State, ((univ.filter fun c => s c = true).card : ℤ) * (-2) ^ D.numCircles s =
      -((-1) ^ D.numCrossings * (-2) ^ D.numComponentsB *
        ∑ v : D.Crossing, ((if D.sign o v = 1 then 2 else 0) -
          (if D.sign o v = -1 then 4 else 0) -
          3 * (if circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v))) := by
  have hS := D.isSmoothingPair.symm
  have hne : ∀ d, D.smooth (fun _ => true) d ≠ D.smooth (fun _ => false) d :=
    fun d h => D.smooth_false_ne_smooth_true d h.symm
  have h := sum_states_card_mul_neg_two_pow hS hne (fun c => ⟨(c, 0), rfl⟩)
  rw [Fintype.card_fin] at h
  have e : ∀ s : D.State, ((univ.filter fun c => s c = true).card : ℤ) * (-2) ^ D.numCircles s =
      ((univ.filter fun c => s c = true).card : ℤ) * (-2) ^ StateCircles.numCircles D.edge
        (statePairing (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst
          (univ.filter fun c => s c = true)) * (-2) ^ D.loops := by
    intro s
    rw [D.numCircles_eq, D.smooth_eq_statePairing_true, pow_add, mul_assoc]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_mul,
    D.sum_state_eq_sum_finset_true fun T => (T.card : ℤ) * (-2 : ℤ) ^ StateCircles.numCircles D.edge
      (statePairing (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst T),
    h, D.numComponents_eq, pow_add]
  have hsum : 2 * ∑ v : D.Crossing, (-2 : ℤ) ^ StateCircles.numCircles D.edge
      (triPairing (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst
        (fun c => if c = v then 0 else 2)) =
      (-2) ^ StateCircles.numCircles D.edge D.opp *
        ∑ v : D.Crossing, ((if D.sign o v = 1 then 2 else 0) -
          (if D.sign o v = -1 then 4 else 0) -
          3 * (if circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => D.two_mul_neg_two_pow_smoothOne o v
  linear_combination (-(-1 : ℤ) ^ D.numCrossings * (-2) ^ D.loops) * hsum

end Diagram.PD

namespace LinkPoly

open Diagram LaurentPolynomial TrivSqZeroExt DualNumber

/-- The unit `1 + ε` of the dual numbers over the integers; its inverse is `1 - ε`. -/
def dualUnit : (DualNumber ℤ)ˣ where
  val := 1 + ε
  inv := 1 - ε
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The powers of `1 + ε` have first component `1`. -/
theorem fst_dualUnit_zpow (k : ℤ) : ((dualUnit ^ k : (DualNumber ℤ)ˣ) : DualNumber ℤ).fst = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, fst_pow]
    simp [dualUnit]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, fst_pow]
    simp [dualUnit]

/-- The power `(1 + ε) ^ k` has second component `k`, for every integer `k`. -/
theorem snd_dualUnit_zpow (k : ℤ) : ((dualUnit ^ k : (DualNumber ℤ)ˣ) : DualNumber ℤ).snd = k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, snd_pow]
    simp [dualUnit]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, snd_pow]
    simp [dualUnit]

/-- Evaluating a Laurent polynomial with integer coefficients at the dual number `1 + ε` gives
its value at `1` and, as the coefficient of `ε`, its derivative at `1`: the sum of `k * a k` over
the exponents `k`, where `a k` is the coefficient of `T ^ k`. -/
theorem snd_eval₂_dualUnit (p : ℤ[T;T⁻¹]) :
    (eval₂ (Int.castRingHom (DualNumber ℤ)) dualUnit p).snd =
      ∑ k ∈ p.coeff.support, k * p.coeff k := by
  have key : (eval₂ (Int.castRingHom (DualNumber ℤ)) dualUnit p).snd =
      p.coeff.sum fun k a => k * a := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, snd_add, hp, hq]
      exact (Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)).symm
    | C_mul_T n a =>
      have hc : (C a * T n : ℤ[T;T⁻¹]).coeff = Finsupp.single n a := by
        rw [← single_eq_C_mul_T]
        rfl
      rw [eval₂_C_mul_T, hc, Finsupp.sum_single_index (mul_zero _)]
      simp [snd_dualUnit_zpow, fst_dualUnit_zpow, mul_comm]
  rw [key]
  rfl

/-- The derivative at `t = 1` of a finite sum of terms `a k * t ^ (k / 2)` with integer `k`. -/
theorem deriv_sum_rpow_half (s : Finset ℤ) (a : ℤ → ℤ) :
    deriv (fun t : ℝ => ∑ k ∈ s, (a k : ℝ) * t ^ ((k : ℝ) / 2)) 1 =
      ((∑ k ∈ s, k * a k : ℤ) : ℝ) / 2 := by
  have h : ∀ k ∈ s, HasDerivAt (fun t : ℝ => (a k : ℝ) * t ^ ((k : ℝ) / 2))
      ((a k : ℝ) * ((k : ℝ) / 2)) 1 := by
    intro k _
    have := (Real.hasDerivAt_rpow_const (x := 1) (p := (k : ℝ) / 2) (Or.inl one_ne_zero)).const_mul
      (a k : ℝ)
    simpa using this
  have h' := HasDerivAt.fun_sum h
  rw [h'.deriv]
  push_cast
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring


/-- The Jones state sum at the dual number `1 + ε`: the first component is the state sum of
`(-2) ^ (circles - 1)` and the second adds the exponents of `t ^ (1 / 2)` as weights. -/
theorem jonesAt_dualUnit (D : PD) (o : D.Orientation) :
    (jonesAt dualUnit D o).fst = (-1) ^ D.numCrossings *
        ∑ s : D.State, (-2 : ℤ) ^ (D.numCircles s - 1) ∧
    (jonesAt dualUnit D o).snd = (-1) ^ D.numCrossings *
        (∑ s : D.State, ((univ.filter fun c => s c = true).card : ℤ) *
          (-2 : ℤ) ^ (D.numCircles s - 1) +
        (((univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ)) *
          ∑ s : D.State, (-2 : ℤ) ^ (D.numCircles s - 1)) := by
  have hδ : -(dualUnit : DualNumber ℤ) - ((dualUnit⁻¹ : (DualNumber ℤ)ˣ) : DualNumber ℤ) =
      inl (-2) := by
    ext <;> simp [dualUnit]
  have hterm : ∀ s : D.State, (dualUnit : DualNumber ℤ) ^ (univ.filter fun c => s c = true).card *
      (-(dualUnit : DualNumber ℤ) - ((dualUnit⁻¹ : (DualNumber ℤ)ˣ) : DualNumber ℤ)) ^
        (D.numCircles s - 1) =
      inl ((-2) ^ (D.numCircles s - 1)) +
        inr (((univ.filter fun c => s c = true).card : ℤ) * (-2) ^ (D.numCircles s - 1)) := by
    intro s
    rw [hδ, ← inl_pow]
    ext
    · simp only [fst_mul, fst_pow, fst_inl, fst_add, fst_inr, add_zero]
      simp [dualUnit]
    · simp only [DualNumber.snd_mul, snd_pow, snd_inl, fst_inl, snd_add, snd_inr, zero_add, smul_zero]
      simp [dualUnit, mul_comm]
  unfold jonesAt
  simp only [hterm]
  constructor
  · simp [dualUnit, fst_sum]
  · simp only [DualNumber.snd_mul, fst_mul, fst_pow, snd_pow, fst_sum, snd_sum, fst_add, snd_add, fst_inl,
      snd_inl, fst_inr, snd_inr, add_zero, zero_add]
    simp [dualUnit]
    ring

open Classical in
/-- **The derivative of the Jones polynomial at `1`.**  Let `a k` be the coefficient of
`t ^ (k / 2)` in the Jones polynomial of an oriented diagram with `N ≥ 1` components.  Twice the
sum of `k * a k` is `3 * (-2) ^ (N - 1)` times the sum of the signs of the crossings whose two
strands lie on different components. -/
theorem two_mul_sum_coeff_jones (D : PD) (o : D.Orientation) (h : 0 < D.numComponentsB) :
    2 * ∑ k ∈ (jones D o).coeff.support, k * (jones D o).coeff k =
      3 * (-2) ^ (D.numComponentsB - 1) *
        ∑ v : D.Crossing,
          if StateCircles.circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v := by
  rw [← snd_eval₂_dualUnit, eval₂_jones, (jonesAt_dualUnit D o).2]
  have hS0 := D.sum_neg_two_pow_numCircles_sub_one h
  have hm := D.two_mul_sum_card_mul_neg_two_pow o
  have e : ∀ s : D.State, ((univ.filter fun c => s c = true).card : ℤ) * (-2) ^ D.numCircles s =
      ((univ.filter fun c => s c = true).card : ℤ) * (-2) ^ (D.numCircles s - 1) * (-2) := by
    intro s
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (D.numCircles_pos h s)]
  have hN : (-2 : ℤ) ^ D.numComponentsB = (-2) ^ (D.numComponentsB - 1) * (-2) := by
    rw [← pow_succ, Nat.sub_add_cancel h]
  have hw : ∑ v : D.Crossing, ((if D.sign o v = 1 then (2 : ℤ) else 0) -
        (if D.sign o v = -1 then 4 else 0) -
        3 * (if StateCircles.circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v)) =
      2 * ((univ.filter fun c => D.sign o c = 1).card : ℤ) -
        4 * ((univ.filter fun c => D.sign o c = -1).card : ℤ) -
        3 * ∑ v : D.Crossing,
          if StateCircles.circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_mul, hN, hw] at hm
  have hsq : ((-1 : ℤ) ^ D.numCrossings) * (-1) ^ D.numCrossings = 1 := by
    rw [← mul_pow]; simp
  rw [hS0]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  linear_combination (-(-1 : ℤ) ^ D.numCrossings) * hm +
    6 * (-2) ^ (D.numComponentsB - 1) *
      (∑ v : D.Crossing,
        if StateCircles.circleSetoid D.edge D.opp (v, 0) (v, 1) then 0 else D.sign o v) * hsq

end LinkPoly
