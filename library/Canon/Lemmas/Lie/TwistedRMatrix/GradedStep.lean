import Canon.Lemmas.Lie.NormalisedForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley

/-!
# The family of operators of a graded step

Let `L` have a periodic grading with a nondegenerate invariant form. A graded endomorphism `Q` of
the part of positive degree of the loop algebra, whose transpose `S` is an endomorphism of the part
of negative degree, and an operator `F₀` in degree zero that satisfies the equations of a constant
r-matrix and intertwines, give a solution of the equations degree by degree: `(1 - Q)⁻¹` in
positive, `F₀` in zero and `-S (1 - S)⁻¹` in negative degree.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.IsGradedStep`: the data.
* `LieAlgebra.BelavinDrinfeld.stepFamily`: the family of operators.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsGradedStep.isLoopCayley`: the family satisfies the equations.
-/

noncomputable section

open Module

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {N M : ℕ} {V : ℤ → Submodule K L}

/-- Two elements of one degree are equal when they pair equally with the opposite degree. -/
theorem IsPeriodicGrading.eq_of_form (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {n : ℤ}
    {x y : L} (hx : x ∈ V n) (hy : y ∈ V n) (hxy : ∀ z ∈ V (-n), B x z = B y z) : x = y :=
  sub_eq_zero.mp (hV.eq_zero_of_orthogonal hB (sub_mem hx hy) fun z hz ↦ by
    rw [map_sub, LinearMap.sub_apply, hxy z hz, sub_self])

namespace BelavinDrinfeld

/-- An endomorphism `Q` of the part of positive degree of a periodic grading and its transpose `S`,
an endomorphism of the part of negative degree, with an operator `F₀` in degree zero. The `M`-th
power of `Q` is zero, and so is `Q` in high degrees. -/
structure IsGradedStep (B : LinearMap.BilinForm K L) (N : ℕ) (V : ℤ → Submodule K L) (M : ℕ)
    (Q S : ℤ → Module.End K L) (F₀ : Module.End K L) : Prop where
  grading : IsPeriodicGrading B N V
  step_mem : ∀ {n : ℤ} {x : L}, 0 < n → x ∈ V n → Q n x ∈ V n
  back_mem : ∀ {n : ℤ} {x : L}, n < 0 → x ∈ V n → S n x ∈ V n
  middle_mem : ∀ {x : L}, x ∈ V 0 → F₀ x ∈ V 0
  form_step : ∀ {n : ℤ} {x y : L}, 0 < n → x ∈ V n → y ∈ V (-n) → B (Q n x) y = B x (S (-n) y)
  form_middle : ∀ {x y : L}, x ∈ V 0 → y ∈ V 0 → B (F₀ x) y + B x (F₀ y) = B x y
  step_lie : ∀ {m n : ℤ} {x y : L}, 0 < m → 0 < n → x ∈ V m → y ∈ V n →
    Q (m + n) ⁅x, y⁆ = ⁅Q m x, Q n y⁆
  back_lie : ∀ {m n : ℤ} {x y : L}, m < 0 → n < 0 → x ∈ V m → y ∈ V n →
    S (m + n) ⁅x, y⁆ = ⁅S m x, S n y⁆
  middle_lie : ∀ {x y : L}, x ∈ V 0 → y ∈ V 0 →
    F₀ (⁅F₀ x, y⁆ + ⁅x, F₀ y⁆ - ⁅x, y⁆) = ⁅F₀ x, F₀ y⁆
  step_middle_lie : ∀ {n : ℤ} {x y : L}, 0 < n → x ∈ V 0 → y ∈ V n →
    Q n ⁅F₀ x, y⁆ = ⁅F₀ x - x, Q n y⁆
  step_pow : ∀ {n : ℤ} {x : L}, 0 < n → x ∈ V n → (Q n ^ M) x = 0
  eventually : ∃ D : ℕ, ∀ (n : ℤ) (x : L), (D : ℤ) < n → x ∈ V n → Q n x = 0

variable {Q S : ℤ → Module.End K L} {F₀ : Module.End K L}

variable (M Q S F₀) in
/-- The family of operators of a step: `(1 - Q)⁻¹` in positive, `F₀` in zero and `-S (1 - S)⁻¹` in
negative degree. -/
def stepFamily (n : ℤ) : Module.End K L :=
  if 0 < n then ∑ k ∈ Finset.range M, Q n ^ k
  else if n < 0 then -∑ k ∈ Finset.range M, S n ^ (k + 1) else F₀

variable (Q S F₀) in
/-- The pairs of degree `n` of a step. -/
def IsStepPair (n : ℤ) (x y : L) : Prop :=
  (0 < n → y = Q n x) ∧ (n < 0 → x = S n y) ∧ (n = 0 → F₀ (x - y) = x)

theorem IsStepPair.neg {n : ℤ} {x y : L} (h : IsStepPair Q S F₀ n x y) :
    IsStepPair Q S F₀ n (-x) (-y) :=
  ⟨fun hn ↦ by rw [map_neg, ← h.1 hn], fun hn ↦ by rw [map_neg, ← h.2.1 hn],
    fun hn ↦ by rw [← neg_sub', map_neg, h.2.2 hn]⟩

namespace IsGradedStep

variable (h : IsGradedStep B N V M Q S F₀)
include h

/-- The powers of a step preserve the degree. -/
theorem step_pow_mem {n : ℤ} (hn : 0 < n) {x : L} (hx : x ∈ V n) (k : ℕ) : (Q n ^ k) x ∈ V n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h.step_mem hn ih

/-- The powers of a back step preserve the degree. -/
theorem back_pow_mem {n : ℤ} (hn : n < 0) {x : L} (hx : x ∈ V n) (k : ℕ) : (S n ^ k) x ∈ V n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h.back_mem hn ih

/-- The transpose, read from a negative degree. -/
theorem form_back {n : ℤ} (hn : n < 0) {x y : L} (hx : x ∈ V (-n)) (hy : y ∈ V n) :
    B (Q (-n) x) y = B x (S n y) := by
  simpa using h.form_step (by omega) hx (y := y) (by rwa [neg_neg])

/-- The powers of the back step are the transposes of those of the step. -/
theorem form_step_pow {n : ℤ} (hn : 0 < n) {x y : L} (hx : x ∈ V n) (hy : y ∈ V (-n)) (k : ℕ) :
    B ((Q n ^ k) x) y = B x ((S (-n) ^ k) y) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih (h.step_mem hn hx),
      h.form_step hn hx (h.back_pow_mem (by omega) hy k)]

variable (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
include hB hB_symm

/-- The back step is nilpotent as the step is. -/
theorem back_pow {n : ℤ} (hn : n < 0) {x : L} (hx : x ∈ V n) : (S n ^ M) x = 0 := by
  refine h.grading.eq_zero_of_orthogonal hB (h.back_pow_mem hn hx M) fun y hy ↦ ?_
  rw [hB_symm.eq]
  have := h.form_step_pow (n := -n) (by omega) hy (by rwa [neg_neg]) M
  rw [neg_neg] at this
  rw [← this, h.step_pow (by omega) hy, map_zero, LinearMap.zero_apply]

variable (hB_inv : B.lieInvariant L)
include hB_inv

/-- The back step intertwines as the step does. -/
theorem back_middle_lie {n : ℤ} (hn : n < 0) {x y : L} (hx : x ∈ V 0) (hy : y ∈ V n) :
    S n ⁅F₀ x - x, y⁆ = ⁅F₀ x, S n y⁆ := by
  have hx' := h.middle_mem hx
  have h1 : ⁅F₀ x - x, y⁆ ∈ V n := by simpa using h.grading.lie_mem (sub_mem hx' hx) hy
  have h2 : ⁅F₀ x, S n y⁆ ∈ V n := by simpa using h.grading.lie_mem hx' (h.back_mem hn hy)
  refine h.grading.eq_of_form hB (h.back_mem hn h1) h2 fun z hz ↦ ?_
  have hz' : ⁅F₀ x, z⁆ ∈ V (-n) := by simpa using h.grading.lie_mem hx' hz
  rw [hB_symm.eq, ← h.form_back hn hz h1, ← hB_symm.eq, hB_inv, hB_symm.eq y,
    ← h.step_middle_lie (by omega) hx hz, h.form_back hn hz' hy, hB_inv, hB_symm.eq z, neg_neg]

/-- A positive and a negative degree. -/
theorem isStepPair_mixed {m n : ℤ} (hm : 0 < m) (hn : n < 0) {x y : L} (hx : x ∈ V m)
    (hy : y ∈ V n) : IsStepPair Q S F₀ (m + n) ⁅x, S n y⁆ ⁅Q m x, y⁆ := by
  have hQ := h.step_mem hm hx
  have hS := h.back_mem hn hy
  have ha := h.grading.lie_mem hx hS
  have hb := h.grading.lie_mem hQ hy
  have hf := B.lieInvariant_iff_forall_apply_lie.mp hB_inv
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun h0 ↦ ?_⟩
  · refine h.grading.eq_of_form hB hb (h.step_mem hpos ha) fun z hz ↦ ?_
    have hz0 : -(m + n) < 0 := by omega
    have h1 : ⁅y, z⁆ ∈ V (-m) := by
      convert h.grading.lie_mem hy hz using 2; ring
    rw [h.form_step hpos ha hz, hf, hf, h.form_step hm hx h1, ← h.back_lie hn hz0 hy hz]
    congr 3
    ring
  · refine h.grading.eq_of_form hB ha (h.back_mem hneg hb) fun z hz ↦ ?_
    have hz0 : 0 < -(m + n) := by omega
    have h1 : ⁅z, x⁆ ∈ V (-n) := by
      convert h.grading.lie_mem hz hx using 2; ring
    rw [hB_symm.eq, hB_symm.eq _ z, ← h.form_back hneg hz hb, ← hf, ← hf, ← h.form_back hn h1 hy,
      ← h.step_lie hz0 hm hz hx]
    congr 4
    ring
  · rw [h0] at ha hb
    refine h.grading.eq_of_form hB (h.middle_mem (sub_mem ha hb)) ha fun z hz ↦ ?_
    rw [neg_zero] at hz
    have hz' := h.middle_mem hz
    have hm' : n = -m := by omega
    subst hm'
    have h1 : ⁅F₀ z - z, y⁆ ∈ V (-m) := by simpa using h.grading.lie_mem (sub_mem hz' hz) hy
    have key : B ⁅x, S (-m) y⁆ (F₀ z) = B ⁅Q m x, y⁆ (F₀ z - z) := by
      rw [hf, hf, ← lie_skew (S (-m) y), ← lie_skew y, map_neg, map_neg,
        ← h.back_middle_lie hB hB_symm hB_inv hn hz hy, h.form_step hm hx h1]
    have h2 := h.form_middle (sub_mem ha hb) hz
    simp only [map_sub, LinearMap.sub_apply] at h2 key ⊢
    linear_combination h2 - key

/-- The pairs are closed under the bracket. -/
theorem isStepPair_lie {m n : ℤ} {x x' y y' : L} (hx : x ∈ V m) (hx' : x' ∈ V m) (hy : y ∈ V n)
    (hy' : y' ∈ V n) (hp : IsStepPair Q S F₀ m x x') (hp' : IsStepPair Q S F₀ n y y') :
    IsStepPair Q S F₀ (m + n) ⁅x, y⁆ ⁅x', y'⁆ := by
  have hzero : ∀ {n : ℤ} {x x' y y' : L}, x ∈ V 0 → x' ∈ V 0 → y ∈ V n → y' ∈ V n → n ≠ 0 →
      IsStepPair Q S F₀ 0 x x' → IsStepPair Q S F₀ n y y' →
      IsStepPair Q S F₀ n ⁅x, y⁆ ⁅x', y'⁆ := by
    intro n x x' y y' hx hx' hy hy' hn hp hp'
    have h0 := hp.2.2 rfl
    have hd := sub_mem hx hx'
    have hx'eq : x' = F₀ (x - x') - (x - x') := by rw [h0]; abel
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_, fun h ↦ absurd h hn⟩
    · rw [hp'.1 hn, hx'eq, ← h.step_middle_lie hn hd hy, h0]
    · rw [hp'.2.1 hn, hx'eq, h.back_middle_lie hB hB_symm hB_inv hn hd hy', h0]
  rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
  · refine ⟨fun h0 ↦ absurd h0 (by omega), fun _ ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
    rw [h.back_lie hm hn hx' hy', ← hp.2.1 hm, ← hp'.2.1 hn]
  · rw [add_zero, ← lie_skew x y, ← lie_skew x' y']
    exact (hzero hy hy' hx hx' hm.ne hp' hp).neg
  · rw [hp.2.1 hm, hp'.1 hn, ← lie_skew (S m x') y, ← lie_skew x' (Q n y), add_comm]
    exact (h.isStepPair_mixed hB hB_symm hB_inv hn hm hy hx').neg
  · rw [zero_add]
    exact hzero hx hx' hy hy' hn.ne hp hp'
  · refine ⟨fun h0 ↦ absurd h0 (by omega), fun h0 ↦ absurd h0 (by omega), fun _ ↦ ?_⟩
    have h1 := hp.2.2 rfl
    have h2 := hp'.2.2 rfl
    have h3 := h.middle_lie (sub_mem hx hx') (sub_mem hy hy')
    rw [h1, h2] at h3
    conv_rhs => rw [← h3]
    congr 1
    simp only [sub_lie, lie_sub]
    abel
  · rw [zero_add]
    exact hzero hx hx' hy hy' hn.ne' hp hp'
  · rw [hp.1 hm, hp'.2.1 hn]
    exact h.isStepPair_mixed hB hB_symm hB_inv hm hn hx hy'
  · rw [add_zero, ← lie_skew x y, ← lie_skew x' y']
    exact (hzero hy hy' hx hx' hm.ne' hp' hp).neg
  · refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (by omega), fun h0 ↦ absurd h0 (by omega)⟩
    rw [h.step_lie hm hn hx hy, ← hp.1 hm, ← hp'.1 hn]

omit hB hB_symm hB_inv in
/-- The family preserves the degrees. -/
theorem stepFamily_mem {n : ℤ} {x : L} (hx : x ∈ V n) : stepFamily M Q S F₀ n x ∈ V n := by
  unfold stepFamily
  split_ifs with h1 h2
  · rw [LinearMap.sum_apply]
    exact sum_mem fun k _ ↦ h.step_pow_mem h1 hx k
  · rw [LinearMap.neg_apply, LinearMap.sum_apply]
    exact neg_mem (sum_mem fun k _ ↦ h.back_pow_mem h2 hx (k + 1))
  · obtain rfl : n = 0 := by omega
    exact h.middle_mem hx

omit hB_inv in
/-- The value of the family on the difference of a pair. -/
theorem stepFamily_sub {n : ℤ} {x y : L} (hx : x ∈ V n) (hy : y ∈ V n)
    (hp : IsStepPair Q S F₀ n x y) : stepFamily M Q S F₀ n (x - y) = x := by
  unfold stepFamily
  split_ifs with h1 h2
  · rw [hp.1 h1, show x - Q n x = (1 - Q n) x from rfl, ← Module.End.mul_apply, geom_sum_mul_neg,
      LinearMap.sub_apply, h.step_pow h1 hx, sub_zero, Module.End.one_apply]
  · rw [hp.2.1 h2, show S n y - y = -((1 - S n) y) by simp, LinearMap.neg_apply, map_neg, neg_neg,
      ← Module.End.mul_apply, show ∑ k ∈ Finset.range M, S n ^ (k + 1) =
        S n * ∑ k ∈ Finset.range M, S n ^ k by simp [Finset.mul_sum, pow_succ'], mul_assoc,
      geom_sum_mul_neg, Module.End.mul_apply, LinearMap.sub_apply, h.back_pow hB hB_symm h2 hy,
      sub_zero, Module.End.one_apply]
  · exact hp.2.2 (by omega)

omit hB_inv in
/-- The values of the family form a pair. -/
theorem isStepPair_stepFamily {n : ℤ} {x : L} (hx : x ∈ V n) :
    IsStepPair Q S F₀ n (stepFamily M Q S F₀ n x) (stepFamily M Q S F₀ n x - x) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [stepFamily, if_pos h1]
    refine sub_eq_iff_eq_add.mpr ?_
    rw [← Module.End.mul_apply, ← sub_eq_iff_eq_add', ← LinearMap.sub_apply, ← one_sub_mul,
      mul_neg_geom_sum, LinearMap.sub_apply, h.step_pow h1 hx, sub_zero, Module.End.one_apply]
  · have hgs := LinearMap.congr_fun (mul_neg_geom_sum (S n) M) x
    rw [LinearMap.sub_apply, h.back_pow hB hB_symm h2 hx, sub_zero, sub_mul, one_mul,
      LinearMap.sub_apply, sub_eq_iff_eq_add', Module.End.one_apply] at hgs
    rw [stepFamily, if_neg (by omega), if_pos h2, LinearMap.neg_apply,
      show ∑ k ∈ Finset.range M, S n ^ (k + 1) = S n * ∑ k ∈ Finset.range M, S n ^ k by
        simp [Finset.mul_sum, pow_succ'], ← neg_add', map_neg, neg_inj, ← hgs, Module.End.mul_apply]
  · rw [sub_sub_cancel, stepFamily, if_neg (by omega), if_neg (by omega)]

/-- The family of a step satisfies the equations of a trigonometric r-matrix, degree by degree. -/
theorem isLoopCayley : IsLoopCayley B N V (stepFamily M Q S F₀) where
  grading := h.grading
  map_mem hx := h.stepFamily_mem hx
  lie_map {m n x y} hx hy := by
    have hm := h.stepFamily_mem hx
    have hn := h.stepFamily_mem hy
    have hm' := sub_mem hm hx
    have hn' := sub_mem hn hy
    have := h.stepFamily_sub hB hB_symm (h.grading.lie_mem hm hn) (h.grading.lie_mem hm' hn')
      (h.isStepPair_lie hB hB_symm hB_inv hm hm' hn hn' (h.isStepPair_stepFamily hB hB_symm hx)
        (h.isStepPair_stepFamily hB hB_symm hy))
    conv_lhs => rw [← this]
    congr 1
    simp only [sub_lie, lie_sub]
    abel
  form_map {n x y} hx hy := by
    have key : ∀ {n : ℤ} {x y : L}, 0 < n → x ∈ V n → y ∈ V (-n) →
        B (stepFamily M Q S F₀ n x) y + B x (stepFamily M Q S F₀ (-n) y) = B x y := by
      intro n x y hn hx hy
      simp only [stepFamily, if_pos hn, if_neg (show ¬ 0 < -n by omega),
        if_pos (show -n < 0 by omega), LinearMap.neg_apply, LinearMap.sum_apply, map_sum, map_neg,
        h.form_step_pow hn hx hy]
      have h0 : B x ((S (-n) ^ M) y) = 0 := by
        rw [← h.form_step_pow hn hx hy, h.step_pow hn hx, map_zero, LinearMap.zero_apply]
      have h1 := Finset.sum_range_succ' (fun k ↦ B x ((S (-n) ^ k) y)) M
      rw [Finset.sum_range_succ, h0, pow_zero, Module.End.one_apply, add_zero] at h1
      rw [h1]
      ring
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h1 := key (n := -n) (by omega) hy (by rwa [neg_neg])
      rw [neg_neg] at h1
      rw [hB_symm.eq (stepFamily M Q S F₀ n x), hB_symm.eq x, hB_symm.eq x, add_comm]
      exact h1
    · rw [neg_zero] at hy ⊢
      simpa [stepFamily] using h.form_middle hx hy
    · exact key hn hx hy
  eventually := by
    obtain ⟨D, hD⟩ := h.eventually
    refine ⟨D, fun n x hx ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩⟩
    · have h0 : (0 : ℤ) < n := by omega
      have h1 := h.stepFamily_sub hB hB_symm hx (zero_mem _)
        ⟨fun _ ↦ (hD n x hn hx).symm, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
      rwa [sub_zero] at h1
    · have h0 : n < 0 := by omega
      have hS : S n x = 0 := by
        refine h.grading.eq_zero_of_orthogonal hB (h.back_mem h0 hx) fun y hy ↦ ?_
        rw [hB_symm.eq, ← h.form_back h0 hy hx, hD (-n) y (by omega) hy, map_zero,
          LinearMap.zero_apply]
      have h1 := h.stepFamily_sub hB hB_symm (zero_mem _) hx
        ⟨fun h ↦ absurd h (by omega), fun _ ↦ hS.symm, fun h ↦ absurd h (by omega)⟩
      rw [zero_sub, map_neg, neg_eq_zero] at h1
      exact h1

end IsGradedStep

end BelavinDrinfeld

end LieAlgebra
