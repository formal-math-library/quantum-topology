/-
Feet and normal parts of the points under the caps of some planes of a right-angled family.
-/
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Feet of points under caps

A future null vector is negative on the planes of only finitely many members of a right-angled
family, and these are pairwise orthogonal.  Subtracting its components along those in a set `A`
leaves a vector on all of them, its foot, which is in the chamber if the null vector is
nonnegative on the other planes.  The foot and the components are the only such decomposition.

## Main definitions and results

* `Hyperbolic.RightAngledWalls.capWeight`, `Hyperbolic.RightAngledWalls.capFoot`: the components
  and the foot.
* `Hyperbolic.RightAngledWalls.lorentz_normalVector_capFoot_nonneg`: the foot is in the chamber.
* `Hyperbolic.RightAngledWalls.capWeight_eq_of_eq`: uniqueness.
* `Hyperbolic.RightAngledWalls.exists_finite_nonpos`: near a future timelike vector only finitely
  many planes are nonpositive.
-/

open Set Filter Topology
open scoped OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The Lorentz product is symmetric. -/
theorem lorentz_comm (x y : Fin 4 → ℝ) : lorentz x y = lorentz y x := by
  simp only [lorentz_apply]
  ring

/-- Vectors with nonpositive square in the future cone have nonpositive products. -/
theorem lorentz_nonpos_of_future {x y : Fin 4 → ℝ} (hx : lorentz x x ≤ 0) (hx0 : 0 ≤ x 0)
    (hy : lorentz y y ≤ 0) (hy0 : 0 ≤ y 0) : lorentz x y ≤ 0 := by
  rw [lorentz_apply] at hx hy ⊢
  have hsq : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    rw [mul_pow]
    calc (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2
        ≤ (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
          linarith [sq_nonneg (x 1 * y 2 - x 2 * y 1), sq_nonneg (x 1 * y 3 - x 3 * y 1),
            sq_nonneg (x 2 * y 3 - x 3 * y 2)]
      _ ≤ x 0 ^ 2 * y 0 ^ 2 :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (sq_nonneg _)
  linarith [(abs_le.1 (abs_le_of_sq_le_sq hsq (mul_nonneg hx0 hy0))).2]

/-- A vector of nonpositive square with negative product with a future one is in the future. -/
theorem zero_lt_of_lorentz_neg {x y : Fin 4 → ℝ} (hx : lorentz x x ≤ 0) (hy : lorentz y y ≤ 0)
    (hy0 : 0 ≤ y 0) (h : lorentz x y < 0) : 0 < x 0 := by
  by_contra hx0
  have := lorentz_nonpos_of_future (x := -x) (by simpa using hx)
    (by simpa using not_lt.1 hx0) hy hy0
  simp only [map_neg, LinearMap.neg_apply] at this
  linarith

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι) (A : Set ι)

/-- Two planes of product at most minus one have nonnegative sum on future null vectors. -/
theorem lorentz_add_nonneg {i j : ι} (h : (P.wall i).inner (P.wall j) ≤ -1) {X : Fin 4 → ℝ}
    (hX : lorentz X X = 0) (h0 : 0 < X 0) :
    0 ≤ lorentz (P.wall i).normalVector X + lorentz (P.wall j).normalVector X := by
  obtain ⟨c, hc, hX'⟩ := exists_smul_nullLift hX h0
  have hsum := Wall.idealValue_add_nonneg h
    (add_pos (P.value_base_pos i) (P.value_base_pos j)) (nullPoint X)
  rw [Wall.idealValue_eq_lorentz, Wall.idealValue_eq_lorentz] at hsum
  rw [hX', map_smul, map_smul, ← smul_add]
  exact mul_nonneg hc.le (by linarith)

/-- Planes negative at one future null vector are orthogonal. -/
theorem inner_eq_zero_of_neg {i j : ι} (hij : i ≠ j) {X : Fin 4 → ℝ}
    (hX : lorentz X X = 0) (h0 : 0 < X 0) (hi : lorentz (P.wall i).normalVector X < 0)
    (hj : lorentz (P.wall j).normalVector X < 0) : (P.wall i).inner (P.wall j) = 0 :=
  (P.inner_eq_zero_or_le i j hij).resolve_right fun h => by
    linarith [P.lorentz_add_nonneg h hX h0]

/-- A future null vector is negative on finitely many planes. -/
theorem finite_setOf_neg {X : Fin 4 → ℝ} (hX : lorentz X X = 0) (h0 : 0 < X 0) :
    {i | lorentz (P.wall i).normalVector X < 0}.Finite := by
  by_contra hinf
  have := Set.infinite_coe_iff.2 hinf
  let e := Infinite.natEmbedding {i | lorentz (P.wall i).normalVector X < 0}
  have hli : LinearIndependent ℝ fun n : Fin 5 => (P.wall (e n.1).1).normalVector := by
    rw [Fintype.linearIndependent_iff]
    intro g hg m
    have hm := congrArg (lorentz (P.wall (e m.1).1).normalVector) hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hm
    rw [Finset.sum_eq_single m] at hm
    · rwa [Wall.lorentz_normalVector_self, mul_one] at hm
    · intro n _ hnm
      rw [← Wall.inner_eq_lorentz, P.inner_eq_zero_of_neg
        (fun he => hnm (Fin.ext (e.injective (Subtype.ext he)).symm)) hX h0 (e m.1).2 (e n.1).2,
        mul_zero]
    · simp
  have := hli.fintype_card_le_finrank
  simp at this

/-- The components of a null vector along the planes of `A` under whose caps it is. -/
def capWeight (X : Fin 4 → ℝ) (i : ι) : ℝ :=
  A.indicator (fun i => min (lorentz (P.wall i).normalVector X) 0) i

/-- The foot of a null vector under the caps of `A`. -/
def capFoot (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  X - ∑ᶠ i, P.capWeight A X i • (P.wall i).normalVector

variable {P A} {X : Fin 4 → ℝ}

/-- The components are not positive. -/
theorem capWeight_nonpos (i : ι) : P.capWeight A X i ≤ 0 :=
  indicator_nonpos (fun _ _ => min_le_right _ _) i

/-- A plane with a component is one of `A` negative at the vector. -/
theorem capWeight_ne_zero {i : ι} (h : P.capWeight A X i ≠ 0) :
    i ∈ A ∧ lorentz (P.wall i).normalVector X < 0 :=
  ⟨mem_of_indicator_ne_zero h, not_le.1 fun hle => h (by simp [capWeight, hle])⟩

/-- The component along a plane under whose cap the vector is. -/
theorem capWeight_of_neg {i : ι} (hi : i ∈ A) (h : lorentz (P.wall i).normalVector X < 0) :
    P.capWeight A X i = lorentz (P.wall i).normalVector X := by
  rw [capWeight, indicator_of_mem hi, min_eq_left h.le]

/-- Planes with nonzero components are orthogonal. -/
theorem inner_of_capWeight {i j : ι} (hij : i ≠ j) (hX : lorentz X X = 0) (h0 : 0 < X 0)
    (hi : P.capWeight A X i ≠ 0) (hj : P.capWeight A X j ≠ 0) :
    (P.wall i).inner (P.wall j) = 0 :=
  P.inner_eq_zero_of_neg hij hX h0 (capWeight_ne_zero hi).2 (capWeight_ne_zero hj).2

variable (A) in
/-- Finitely many components. -/
theorem finite_support_capWeight (hX : lorentz X X = 0) (h0 : 0 < X 0) :
    (Function.support (P.capWeight A X)).Finite :=
  (P.finite_setOf_neg hX h0).subset fun _ h => (capWeight_ne_zero h).2

/-- The sum as a sum over any finite set with all the components. -/
theorem capFoot_eq_sum {T : Finset ι} (hT : Function.support (P.capWeight A X) ⊆ T) :
    P.capFoot A X = X - ∑ i ∈ T, P.capWeight A X i • (P.wall i).normalVector := by
  rw [capFoot, finsum_eq_sum_of_support_subset _
    (subset_trans (fun i hi => fun h => hi (by simp [h])) hT)]

/-- The product of the foot with a plane orthogonal to all the planes with components. -/
theorem lorentz_normalVector_capFoot (hX : lorentz X X = 0) (h0 : 0 < X 0) (j : ι) :
    lorentz (P.wall j).normalVector (P.capFoot A X) = lorentz (P.wall j).normalVector X -
      ∑ᶠ i, P.capWeight A X i * (P.wall j).inner (P.wall i) := by
  have hT := finite_support_capWeight (P := P) A hX h0
  rw [capFoot_eq_sum hT.coe_toFinset.symm.subset,
    finsum_eq_sum_of_support_subset _ (subset_trans (Function.support_mul_subset_left _ _)
      hT.coe_toFinset.symm.subset)]
  simp [map_sum, Wall.inner_eq_lorentz]

/-- The foot lies on every plane with a component. -/
theorem lorentz_capFoot_eq_zero (hX : lorentz X X = 0) (h0 : 0 < X 0) {j : ι}
    (hj : P.capWeight A X j ≠ 0) : lorentz (P.wall j).normalVector (P.capFoot A X) = 0 := by
  rw [lorentz_normalVector_capFoot hX h0, finsum_eq_single _ j fun i hi => ?_,
    Wall.inner_self, mul_one,
    capWeight_of_neg (capWeight_ne_zero hj).1 (capWeight_ne_zero hj).2, sub_self]
  rcases eq_or_ne (P.capWeight A X i) 0 with h | h
  · rw [h, zero_mul]
  · rw [inner_of_capWeight hi.symm hX h0 hj h, mul_zero]

/-- The products of the foot with itself and with the vector. -/
theorem lorentz_capFoot_self (hX : lorentz X X = 0) (h0 : 0 < X 0) {T : Finset ι}
    (hT : Function.support (P.capWeight A X) ⊆ T) :
    lorentz (P.capFoot A X) (P.capFoot A X) = -∑ i ∈ T, P.capWeight A X i ^ 2 ∧
      lorentz (P.capFoot A X) X = -∑ i ∈ T, P.capWeight A X i ^ 2 := by
  have hfX : lorentz (P.capFoot A X) X = -∑ i ∈ T, P.capWeight A X i ^ 2 := by
    rw [capFoot_eq_sum hT]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hX, zero_sub, neg_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (P.capWeight A X i) 0 with h | h
    · simp [h]
    · rw [← capWeight_of_neg (capWeight_ne_zero h).1 (capWeight_ne_zero h).2, sq]
  refine ⟨?_, hfX⟩
  conv_lhs => enter [2]; rw [capFoot_eq_sum hT]
  rw [map_sub, map_sum, hfX, sub_eq_self]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (P.capWeight A X i) 0 with h | h
  · simp [h]
  · rw [map_smul, lorentz_comm, lorentz_capFoot_eq_zero hX h0 h, smul_zero]

/-- Without components the foot is the vector. -/
theorem capFoot_eq_self (h : ∀ i, P.capWeight A X i = 0) : P.capFoot A X = X := by
  simp [capFoot, h]

/-- With a component the foot is timelike. -/
theorem lorentz_capFoot_self_neg (hX : lorentz X X = 0) (h0 : 0 < X 0) {i : ι}
    (hi : P.capWeight A X i ≠ 0) : lorentz (P.capFoot A X) (P.capFoot A X) < 0 := by
  rw [(lorentz_capFoot_self hX h0
    (finite_support_capWeight A hX h0).coe_toFinset.symm.subset).1, neg_lt_zero]
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, (finite_support_capWeight A hX h0).mem_toFinset.2 hi, by positivity⟩

/-- The foot points to the future. -/
theorem capFoot_zero_pos (hX : lorentz X X = 0) (h0 : 0 < X 0) : 0 < P.capFoot A X 0 := by
  by_cases h : ∀ i, P.capWeight A X i = 0
  · rwa [capFoot_eq_self h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hneg := lorentz_capFoot_self_neg hX h0 hi
    refine zero_lt_of_lorentz_neg hneg.le hX.le h0.le ?_
    obtain ⟨h₁, h₂⟩ := lorentz_capFoot_self hX h0
      (finite_support_capWeight A hX h0).coe_toFinset.symm.subset
    linarith

/-- **The foot is in the chamber** when the vector is on the positive sides of the planes outside
`A`. -/
theorem lorentz_normalVector_capFoot_nonneg (hX : lorentz X X = 0) (h0 : 0 < X 0) (j : ι)
    (hj : j ∈ A ∨ 0 ≤ lorentz (P.wall j).normalVector X) :
    0 ≤ lorentz (P.wall j).normalVector (P.capFoot A X) := by
  by_cases hc : P.capWeight A X j = 0
  swap
  · exact (lorentz_capFoot_eq_zero hX h0 hc).ge
  have hjX : 0 ≤ lorentz (P.wall j).normalVector X := hj.elim (fun hjA => not_lt.1 fun h => by
    rw [capWeight_of_neg hjA h] at hc
    linarith) id
  by_cases horth : ∀ i, P.capWeight A X i ≠ 0 → (P.wall j).inner (P.wall i) = 0
  · rw [lorentz_normalVector_capFoot hX h0, finsum_eq_zero_of_forall_eq_zero fun i => ?_, sub_zero]
    · exact hjX
    · rcases eq_or_ne (P.capWeight A X i) 0 with h | h
      · rw [h, zero_mul]
      · rw [horth i h, mul_zero]
  · push Not at horth
    obtain ⟨i, hi, hji⟩ := horth
    have hij : j ≠ i := fun e => hi (e ▸ hc)
    have hle := (P.inner_eq_zero_or_le j i hij).resolve_left hji
    set Y := P.capFoot A X
    have hY0 : 0 < Y 0 := capFoot_zero_pos hX h0
    have hYY := lorentz_capFoot_self_neg hX h0 hi
    set s := √(-lorentz Y Y) with hs_def
    have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
    obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := s⁻¹ • Y) (by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      rw [hs_def, Real.sq_sqrt (by linarith)]
      ring) (by simpa using mul_pos (inv_pos.2 hs) hY0)
    have hsum := P.value_add_pos hle p
    rw [Wall.value_eq_lorentz, Wall.value_eq_lorentz, hp] at hsum
    simp only [map_smul, smul_eq_mul, lorentz_capFoot_eq_zero hX h0 hi, Y, mul_zero,
      add_zero] at hsum
    exact (pos_of_mul_pos_right (pos_of_mul_pos_right hsum two_pos.le) (inv_pos.2 hs).le).le

/-- **Uniqueness of the decomposition.** A vector nonnegative on `A` plus a nonpositive
combination of pairwise orthogonal planes of `A` on which it vanishes has that combination as
its components. -/
theorem capWeight_eq_of_eq {T : Finset ι} {d : ι → ℝ} {Y : Fin 4 → ℝ}
    (hTA : ↑T ⊆ A) (hd : ∀ i ∈ T, d i ≤ 0)
    (hd' : ∀ i ∉ T, d i = 0) (horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (P.wall i).inner (P.wall j) = 0)
    (hY : ∀ i ∈ T, lorentz (P.wall i).normalVector Y = 0)
    (hpos : ∀ i ∈ A, 0 ≤ lorentz (P.wall i).normalVector Y)
    (hXY : X = Y + ∑ i ∈ T, d i • (P.wall i).normalVector) (hX : lorentz X X = 0) (h0 : 0 < X 0) :
    P.capWeight A X = d ∧ P.capFoot A X = Y := by
  have hval : ∀ i ∈ T, lorentz (P.wall i).normalVector X = d i := fun i hi => by
    rw [hXY, map_add, hY i hi, zero_add, map_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_]
    · rw [map_smul, Wall.lorentz_normalVector_self, smul_eq_mul, mul_one]
    · rw [map_smul, ← Wall.inner_eq_lorentz, horth i hi j hj hji.symm, smul_zero]
  have hw : P.capWeight A X = d := funext fun i => by
    by_cases hiA : i ∈ A
    swap
    · rw [capWeight, indicator_of_notMem hiA, hd' i fun h => hiA (hTA h)]
    rw [capWeight, indicator_of_mem hiA]
    by_cases hi : i ∈ T
    · rw [hval i hi, min_eq_left (hd i hi)]
    rw [hd' i hi, min_eq_right]
    by_contra hneg
    have horth' : ∀ j ∈ T, d j ≠ 0 → (P.wall i).inner (P.wall j) = 0 := fun j hj hdj =>
      P.inner_eq_zero_of_neg (fun e => hi (e ▸ hj)) hX h0 (not_le.1 hneg)
        (by rw [hval j hj]; exact lt_of_le_of_ne (hd j hj) hdj)
    rw [hXY, map_add, map_sum, Finset.sum_eq_zero, add_zero] at hneg
    · exact hneg (hpos i hiA)
    · intro j hj
      rw [map_smul, ← Wall.inner_eq_lorentz, smul_eq_mul, mul_eq_zero]
      exact (eq_or_ne (d j) 0).imp id (horth' j hj)
  refine ⟨hw, ?_⟩
  rw [capFoot_eq_sum (T := T) (fun i hi => by_contra fun h => hi (by rw [hw]; exact hd' i h)),
    hw, hXY, add_sub_cancel_right]

/-- The components of a plane vector are bounded by its product with a future timelike one. -/
theorem _root_.Hyperbolic.Wall.abs_normalVector_le (u : Wall) {v : Fin 4 → ℝ}
    (hv : lorentz v v < 0) (h0 : 0 < v 0) :
    ∃ M : ℝ, 0 ≤ M ∧ M * (v 0 - √(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) =
      √(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) + |lorentz u.normalVector v| ∧
      ∀ k, |u.normalVector k| ≤ 1 + M := by
  set n := u.normalVector
  set S := √(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
  rw [lorentz_apply] at hv
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS : S < v 0 := (Real.sqrt_lt' h0).2 (by nlinarith)
  have hgap : 0 < v 0 - S := sub_pos.2 hS
  have hn : n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 = 1 + n 0 ^ 2 := by
    have := u.lorentz_normalVector_self
    rw [lorentz_apply] at this
    linarith
  have hk : ∀ k, |n k| ≤ 1 + |n 0| := fun k => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    fin_cases k <;> simp <;>
      nlinarith [sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3), abs_nonneg (n 0),
        sq_abs (n 0)]
  have hdot : |n 1 * v 1 + n 2 * v 2 + n 3 * v 3| ≤ (1 + |n 0|) * S := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (n 1 * v 1 + n 2 * v 2 + n 3 * v 3) ^ 2
        ≤ (n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
          linarith [sq_nonneg (n 1 * v 2 - n 2 * v 1), sq_nonneg (n 1 * v 3 - n 3 * v 1),
            sq_nonneg (n 2 * v 3 - n 3 * v 2)]
      _ ≤ (1 + |n 0|) ^ 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [abs_nonneg (n 0), sq_abs (n 0)]
  refine ⟨(S + |lorentz n v|) / (v 0 - S), by positivity, div_mul_cancel₀ _ hgap.ne',
    fun k => (hk k).trans (add_le_add le_rfl ?_)⟩
  rw [le_div_iff₀ hgap]
  have hl : |n 0| * v 0 ≤ |n 1 * v 1 + n 2 * v 2 + n 3 * v 3| + |lorentz n v| := by
    rw [← abs_of_pos h0, ← abs_mul]
    calc |n 0 * v 0| = |(n 1 * v 1 + n 2 * v 2 + n 3 * v 3) - lorentz n v| := by
          rw [lorentz_apply]; congr 1; ring
      _ ≤ _ := abs_sub _ _
  nlinarith

/-- **Near a future timelike vector only finitely many planes are nonpositive.** -/
theorem exists_finite_nonpos (hP : P.IsLocallyFinite) {v : Fin 4 → ℝ} (hv : lorentz v v < 0)
    (h0 : 0 < v 0) :
    ∃ U ∈ 𝓝 v, {i | ∃ w ∈ U, lorentz (P.wall i).normalVector w ≤ 0}.Finite := by
  set s := √(-lorentz v v) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := s⁻¹ • v) (by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [hs_def, Real.sq_sqrt (by linarith)]
    ring) (by simpa using mul_pos (inv_pos.2 hs) h0)
  set S := √(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
  have hgap : 0 < v 0 - S := sub_pos.2 ((Real.sqrt_lt' h0).2 (by
    rw [lorentz_apply] at hv; nlinarith))
  set C := 1 + (S + 1) / (v 0 - S) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨Metric.ball v (1 / (8 * C)), Metric.ball_mem_nhds _ (by positivity),
    (hP p (max (2 / s) (1 + 2 * Real.cosh (2 * dist P.base p)))).subset ?_⟩
  rintro i ⟨w, hw, hwi⟩
  set u := P.wall i
  set t := lorentz u.normalVector v
  obtain ⟨M, hM0, hM, hk⟩ := u.abs_normalVector_le hv h0
  have hd : ∀ k, |w k - v k| ≤ 1 / (8 * C) := fun k => by
    have := (norm_le_pi_norm (w - v) k).trans (le_of_lt (by simpa [dist_eq_norm] using hw))
    simpa using this
  have hlin : |lorentz u.normalVector w - t| ≤ (1 + M) / (2 * C) := by
    have hterm : ∀ k, |u.normalVector k * (w k - v k)| ≤ (1 + M) / (8 * C) := fun k => by
      rw [abs_mul, div_eq_mul_one_div]
      exact mul_le_mul (hk k) (hd k) (abs_nonneg _) (by linarith)
    have e : lorentz u.normalVector w - t = -(u.normalVector 0 * (w 0 - v 0)) +
        u.normalVector 1 * (w 1 - v 1) + u.normalVector 2 * (w 2 - v 2) +
        u.normalVector 3 * (w 3 - v 3) := by
      simp only [t, lorentz_apply]
      ring
    rw [e, show (1 + M) / (2 * C) = 4 * ((1 + M) / (8 * C)) by ring_nf]
    have h0' := abs_le.1 (hterm 0)
    have h1' := abs_le.1 (hterm 1)
    have h2' := abs_le.1 (hterm 2)
    have h3' := abs_le.1 (hterm 3)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hval : u.value p = 2 * (s⁻¹ * t) := by
    rw [Wall.value_eq_lorentz, hp, map_smul, smul_eq_mul]
  show |u.value p| ≤ max (2 / s) _
  rcases le_or_gt t 0 with hneg | hpos
  · refine le_max_of_le_right (u.abs_value_le ?_)
    rw [hval]
    have := P.value_base_pos i
    exact mul_nonpos_of_nonneg_of_nonpos this.le
      (mul_nonpos_of_nonneg_of_nonpos two_pos.le
        (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hs).le hneg))
  refine le_max_of_le_left ?_
  have ht : t ≤ 1 := by
    by_contra ht
    have hMle : 1 + M ≤ C * t := by
      rw [hC, add_mul, one_mul, div_mul_eq_mul_div]
      refine add_le_add (not_le.1 ht).le ?_
      rw [le_div_iff₀ hgap, hM, abs_of_pos hpos]
      nlinarith [Real.sqrt_nonneg (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)]
    have hhalf : (1 + M) / (2 * C) ≤ t / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith [(abs_le.1 hlin).1]
  show |u.value p| ≤ 2 / s
  rw [hval, abs_of_pos (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_pos.2 hs).le ht) two_pos.le

end RightAngledWalls

end Hyperbolic
