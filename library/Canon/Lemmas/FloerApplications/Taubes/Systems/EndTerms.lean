/-
Linear equations on a punctured surface with limits at the ends.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SlowPath

/-!
# Linear equations with limits at the ends

The linear equations `dk(Y) + i dk(iY) = B (k, dk)` on a punctured surface with given limits at the
ends are a convex set.  We separate the terms of order one, which tend to zero at the ends.

## Main definitions

* `FarFloer.Taubes.IsEndTerm σ l A B`: the equation has the limits `A`.
* `FarFloer.Taubes.firstOrder B`: the terms of order one.
* `FarFloer.Taubes.principalOperators hY`: the operators of equations without limits.
-/

universe u

open Complex EmbeddedContact MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

variable (σ l) in
/-- A linear equation with small terms of order one that has the loops `A` as limits. -/
structure IsEndTerm (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) :
    Prop where
  isBoundedTerm : IsBoundedTerm v B
  norm_le (z : v.Domain) : z ∈ v.interior → ∀ P : ℂ × ℂ, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖
  hasEndLoops : HasEndLoops σ l A B

/-- The terms of order one. -/
def firstOrder (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (z : v.Domain) : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  (B z).comp ((ContinuousLinearMap.inr ℝ ℂ (ℂ × ℂ)).comp (.snd ℝ ℂ (ℂ × ℂ)))

theorem firstOrder_apply (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (z : v.Domain) (q : ℂ × ℂ × ℂ) :
    firstOrder B z q = B z (0, q.2) := rfl

namespace IsEndTerm

theorem firstOrder (h : IsEndTerm σ l A B) : IsEndTerm σ l 0 (firstOrder B) := by
  obtain ⟨C, hC⟩ := h.isBoundedTerm.exists_norm_le
  have h1 (q : ℂ × ℂ × ℂ) : ‖((0 : ℂ), q.2)‖ ≤ ‖q‖ := by
    rw [Prod.norm_mk, norm_zero]
    exact max_le (norm_nonneg q) (norm_snd_le q)
  refine ⟨⟨h.isBoundedTerm.continuousOn.clm_comp continuousOn_const, C, fun z hz =>
    ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC z hz)) fun q => ?_⟩,
    h.norm_le, fun p hp ε hε => ?_⟩
  · exact (ContinuousLinearMap.le_of_opNorm_le _ (hC z hz) _).trans
      (mul_le_mul_of_nonneg_left (h1 q) ((norm_nonneg _).trans (hC z hz)))
  · filter_upwards [h.hasEndLoops p hp ε hε] with z hz q
    have h2 := hz (0, q.2)
    rw [map_zero, add_zero] at h2
    have h3 : endTurn v p (σ p) (l p) z * Taubes.firstOrder B z q +
        (0 : v.Domain → ℝ → ℂ →L[ℝ] ℂ) p (endCoordinate v p (σ p) z).im q.1 =
          endTurn v p (σ p) (l p) z * B z (0, q.2) := add_zero _
    rw [h3]
    exact h2.trans (mul_le_mul_of_nonneg_left (h1 q) hε.le)

/-- The equations of a segment. -/
theorem segment (h : IsEndTerm σ l A B) (h' : IsEndTerm σ l A B') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsEndTerm σ l A fun z => (1 - t) • B z + t • B' z :=
  ⟨h.isBoundedTerm.segment h'.isBoundedTerm t, fun z hz P => mem_closedBall_zero_iff.1
    (convex_closedBall (0 : ℂ) _ (mem_closedBall_zero_iff.2 (h.norm_le z hz P))
      (mem_closedBall_zero_iff.2 (h'.norm_le z hz P)) (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel 1 t)), h.hasEndLoops.segment h'.hasEndLoops ht⟩

/-- The terms of order one are replaced. -/
theorem replace (h : IsEndTerm σ l A B) (h' : IsEndTerm σ l 0 B') :
    IsEndTerm σ l A fun z => B z - Taubes.firstOrder B z + B' z := by
  obtain ⟨C₁, hC₁⟩ := h.isBoundedTerm.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := h.firstOrder.isBoundedTerm.exists_norm_le
  obtain ⟨C₃, hC₃⟩ := h'.isBoundedTerm.exists_norm_le
  refine ⟨⟨(h.isBoundedTerm.continuousOn.sub h.firstOrder.isBoundedTerm.continuousOn).add
    h'.isBoundedTerm.continuousOn, C₁ + C₂ + C₃, fun z hz => (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hC₁ z hz) (hC₂ z hz))) (hC₃ z hz))⟩,
    fun z hz P => ?_, fun p hp ε hε => ?_⟩
  · have h1 : (B z - Taubes.firstOrder B z + B' z) (0, P) = B' z (0, P) := by
      rw [add_apply, sub_apply, firstOrder_apply, sub_self, zero_add]
    rw [h1]
    exact h'.norm_le z hz P
  · filter_upwards [h.hasEndLoops p hp (ε / 3) (by positivity),
      h.firstOrder.hasEndLoops p hp (ε / 3) (by positivity),
      h'.hasEndLoops p hp (ε / 3) (by positivity)] with z h1 h2 h3 q
    have h2 := h2 q
    have h3 := h3 q
    have h4 : (0 : v.Domain → ℝ → ℂ →L[ℝ] ℂ) p (endCoordinate v p (σ p) z).im q.1 = 0 := rfl
    rw [h4, add_zero] at h2 h3
    have h5 : endTurn v p (σ p) (l p) z * (B z - Taubes.firstOrder B z + B' z) q +
        A p (endCoordinate v p (σ p) z).im q.1 = endTurn v p (σ p) (l p) z * B z q +
          A p (endCoordinate v p (σ p) z).im q.1 -
            endTurn v p (σ p) (l p) z * Taubes.firstOrder B z q +
              endTurn v p (σ p) (l p) z * B' z q := by
      rw [add_apply, sub_apply]
      ring
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (endTurn v p (σ p) (l p) z * B z q +
      A p (endCoordinate v p (σ p) z).im q.1)
        (endTurn v p (σ p) (l p) z * Taubes.firstOrder B z q), h1 q]

end IsEndTerm

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y}

/-- The operator if the terms of order one are replaced. -/
theorem IsEndTerm.termOperator_replace (h : IsEndTerm σ l A B) (h' : IsEndTerm σ l 0 B') :
    termOperator hY (h.replace h').isBoundedTerm = termOperator hY h.isBoundedTerm +
      (termOperator hY h'.isBoundedTerm - termOperator hY h.firstOrder.isBoundedTerm) := by
  refine ContinuousLinearMap.ext fun K => (termOperator_eq_iff _).2 ?_
  filter_upwards [(termOperator_eq_iff h.isBoundedTerm).1
      (rfl : termOperator hY h.isBoundedTerm K = _),
    (termOperator_eq_iff h'.isBoundedTerm).1 (rfl : termOperator hY h'.isBoundedTerm K = _),
    (termOperator_eq_iff h.firstOrder.isBoundedTerm).1
      (rfl : termOperator hY h.firstOrder.isBoundedTerm K = _),
    Lp.coeFn_add (termOperator hY h.isBoundedTerm K) (termOperator hY h'.isBoundedTerm K -
      termOperator hY h.firstOrder.isBoundedTerm K), Lp.coeFn_sub
        (termOperator hY h'.isBoundedTerm K) (termOperator hY h.firstOrder.isBoundedTerm K)]
    with z h1 h2 h3 h4 h5
  have h6 : (termOperator hY h.isBoundedTerm + (termOperator hY h'.isBoundedTerm -
      termOperator hY h.firstOrder.isBoundedTerm)) K z = termOperator hY h.isBoundedTerm K z +
        (termOperator hY h'.isBoundedTerm K z - termOperator hY h.firstOrder.isBoundedTerm K z) :=
    h4.trans (congrArg (termOperator hY h.isBoundedTerm K z + ·) h5)
  rw [h6, add_apply, sub_apply]
  linear_combination h1 + h2 - h3

/-- The operator only depends on the equation on the punctured surface. -/
theorem termOperator_congr (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B')
    (h : ∀ z ∈ v.interior, B z = B' z) : termOperator hY hB = termOperator hY hB' :=
  ContinuousLinearMap.ext fun K => sub_eq_zero.1 (norm_le_zero_iff.1
    ((norm_termOperator_sub_le hB hB' le_rfl (fun z hz => (norm_sub_eq_zero_iff.2 (h z hz)).le)
      K).trans_eq (zero_mul _)))

/-- The operators of a segment. -/
theorem termOperator_segment (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') (t : ℝ) :
    termOperator hY (hB.segment hB' t) =
      (1 - t) • termOperator hY hB + t • termOperator hY hB' := by
  refine ContinuousLinearMap.ext fun K => (termOperator_eq_iff _).2 ?_
  filter_upwards [(termOperator_eq_iff hB).1 (rfl : termOperator hY hB K = _),
    (termOperator_eq_iff hB').1 (rfl : termOperator hY hB' K = _),
    Lp.coeFn_add ((1 - t) • termOperator hY hB K) (t • termOperator hY hB' K),
    Lp.coeFn_smul (1 - t) (termOperator hY hB K), Lp.coeFn_smul t (termOperator hY hB' K)]
    with z h1 h2 h3 h4 h5
  have h6 : ((1 - t) • termOperator hY hB + t • termOperator hY hB') K z =
      (1 - t) • termOperator hY hB K z + t • termOperator hY hB' K z :=
    h3.trans (congrArg₂ (· + ·) h4 h5)
  rw [h6]
  simp only [add_apply, smul_apply, real_smul]
  push_cast
  linear_combination (1 - t : ℂ) * h1 + t * h2

variable (hY) in
/-- The operators of the equations whose terms tend to zero at the punctures. -/
def principalOperators : Set (SobolevField hY →L[ℝ] SquareField hY) :=
  {L | ∃ (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (h : IsEndTerm σ l 0 B),
    L = termOperator hY h.isBoundedTerm}

variable (hY) in
theorem convex_principalOperators : Convex ℝ (principalOperators hY) := by
  refine convex_iff_segment_subset.2 ?_
  rintro _ ⟨B, h, rfl⟩ _ ⟨B', h', rfl⟩
  rw [segment_eq_image]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, h.segment h' ht, (termOperator_segment _ _ t).symm⟩

/-- The operator of the terms of order one. -/
def IsEndTerm.principal (h : IsEndTerm σ l A B) : principalOperators hY :=
  ⟨termOperator hY h.firstOrder.isBoundedTerm, _, h.firstOrder, rfl⟩

theorem IsEndTerm.principal_segment (h : IsEndTerm σ l A B) (h' : IsEndTerm σ l A B')
    (t : unitInterval) : ((h.segment h' t.2).principal (hY := hY)).1 =
      (1 - t.1) • (h.principal (hY := hY)).1 + t.1 • (h'.principal (hY := hY)).1 :=
  (termOperator_congr (h.segment h' t.2).firstOrder.isBoundedTerm
    (h.firstOrder.isBoundedTerm.segment h'.firstOrder.isBoundedTerm t.1) fun _ _ => rfl).trans
      (termOperator_segment h.firstOrder.isBoundedTerm h'.firstOrder.isBoundedTerm t.1)

end FarFloer.Taubes
