/-
Minimal idempotents of a tower and the steps out of them.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Series

/-!
# Minimal idempotents of a tower and their steps

Let `z` be an idempotent of the level `n` whose corner is a line, and let the idempotents `p i`
of the level `n + 1`, with lines as corners and not linked to each other, add up to `incl z`.
What commutes with `incl z` acts by a number on each `p i`; for the Jucys–Murphy element these
are the eigenvalues of the steps, and `cond (p i)` is a multiple of `z`, the weight of the step.
No trace and no hypothesis of generation is used.

* `TubaWenzl.IsLineIdempotent`, `TubaWenzl.Tower.IsSplitting`: the two notions.
* `TubaWenzl.Tower.IsSplitting.back`: the step back along a step has the inverse weight and the
  conjugate eigenvalue; in particular the weight is not zero.
* `TubaWenzl.Tower.IsSplitting.eventually_recursion`: the generating function at the end of a
  step follows from the one at its start.
-/

open Filter

namespace TubaWenzl

universe u v

/-- An idempotent whose corner is a line. -/
structure IsLineIdempotent (k : Type*) [Field k] {B : Type*} [Ring B] [Algebra k B] (z : B) :
    Prop where
  idem : z * z = z
  ne_zero : z ≠ 0
  /-- The corner is a line. -/
  corner : ∀ a : B, ∃ l : k, z * a * z = l • z

namespace IsLineIdempotent

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B] {z : B}

/-- A scalar is determined by the multiple of the idempotent. -/
theorem smul_injective (h : IsLineIdempotent k z) : Function.Injective fun c : k => c • z :=
  smul_left_injective k h.ne_zero

end IsLineIdempotent

namespace Tower

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- The idempotents `p i` with lines as corners split `incl z` and are not linked. -/
structure IsSplitting {n : ℕ} (z : A n) {ι : Type*} [Fintype ι] (p : ι → A (n + 1)) : Prop where
  line : ∀ i, IsLineIdempotent k (p i)
  sum : ∑ i, p i = T.incl n z
  /-- Different summands are not linked. -/
  ortho : ∀ i j, i ≠ j → ∀ a, p i * a * p j = 0

variable {T}

namespace IsSplitting

variable {n : ℕ} {z : A n} {ι : Type*} [Fintype ι] {p : ι → A (n + 1)}

/-- The included idempotent fixes each summand of a splitting from the left. -/
theorem incl_mul (h : T.IsSplitting z p) (i : ι) : T.incl n z * p i = p i := by
  rw [← h.sum, Finset.sum_mul, Finset.sum_eq_single i, (h.line i).idem]
  · exact fun j _ hj => by simpa using h.ortho j i hj 1
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- The included idempotent fixes each summand of a splitting from the right. -/
theorem mul_incl (h : T.IsSplitting z p) (i : ι) : p i * T.incl n z = p i := by
  rw [← h.sum, Finset.mul_sum, Finset.sum_eq_single i, (h.line i).idem]
  · exact fun j _ hj => by simpa using h.ortho i j (Ne.symm hj) 1
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- What commutes with `incl z` acts on each summand by a number, on both sides. -/
theorem exists_scalar (h : T.IsSplitting z p) {c : A (n + 1)} (hc : Commute c (T.incl n z))
    (i : ι) : ∃ v : k, c * p i = v • p i ∧ p i * c = v • p i := by
  obtain ⟨v, hv⟩ := (h.line i).corner c
  refine ⟨v, ?_, ?_⟩
  · calc c * p i = T.incl n z * c * p i := by rw [← hc.eq, mul_assoc, h.incl_mul]
      _ = v • p i := by
          rw [← h.sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single i]
          · exact hv
          · exact fun j _ hj => h.ortho j i hj c
          · exact fun hi => absurd (Finset.mem_univ i) hi
  · calc p i * c = p i * c * T.incl n z := by rw [mul_assoc, hc.eq, ← mul_assoc, h.mul_incl]
      _ = v • p i := by
          rw [← h.sum, Finset.mul_sum, Finset.sum_eq_single i]
          · exact hv
          · exact fun j _ hj => h.ortho i j (Ne.symm hj) c
          · exact fun hi => absurd (Finset.mem_univ i) hi

/-- A number by which the commuting element acts from the left is the one on the right. -/
theorem mul_eq_of_mul_eq (h : T.IsSplitting z p) {c : A (n + 1)}
    (hc : Commute c (T.incl n z)) {i : ι} {v : k} (hv : c * p i = v • p i) :
    p i * c = v • p i := by
  obtain ⟨w, hw, hw'⟩ := h.exists_scalar hc i
  obtain rfl : w = v := (h.line i).smul_injective (hw.symm.trans hv)
  exact hw'

/-- The expectation of a summand is a multiple of `z`: the weight of the step. -/
theorem exists_weight (h : T.IsSplitting z p) (hz : IsLineIdempotent k z) (i : ι) :
    ∃ w : k, T.cond n (p i) = w • z := by
  obtain ⟨w, hw⟩ := hz.corner (T.cond n (p i))
  refine ⟨w, hw ▸ ?_⟩
  rw [← T.cond_mul_left, ← T.cond_mul_right, h.incl_mul, h.mul_incl]

/-- The expectation of the resolvent acts on `z` by the generating function. -/
theorem eventually_cond_resolvent [CharZero k] (h : T.IsSplitting z p) {w v : ι → k}
    (hw : ∀ i, T.cond n (p i) = w i • z) (hv : ∀ i, T.jm n * p i = v i • p i) :
    ∀ᶠ u in cofinite, ∀ R : A (n + 1), R * (u • 1 - T.jm n) = 1 →
      T.cond n R * z = (∑ i, w i / (u - v i)) • z := by
  filter_upwards [eventually_all.2 fun i => Param.eventually_ne_cofinite (v i)] with u hu R hR
  rw [← T.cond_mul_right, ← h.sum, Finset.mul_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [resolvent_mul_eq hR (hv i) (hu i), map_smul, hw, smul_smul, div_eq_inv_mul]

/-- `1 + η v` does not vanish at the eigenvalue of a step. -/
theorem one_add_eta_mul_ne_zero (h : T.IsSplitting z p) {i : ι} {v : k}
    (hv : T.jm n * p i = v • p i) : 1 + P.eta * v ≠ 0 := by
  intro h0
  refine (h.line i).ne_zero ?_
  have e : (T.jmUnit n : A (n + 1)) * p i = 0 := by
    rw [T.coe_jmUnit, add_mul, one_mul, smul_mul_assoc, hv, smul_smul,
      show p i + (P.eta * v) • p i = (1 + P.eta * v) • p i by rw [add_smul, one_smul], h0,
      zero_smul]
  simpa using congrArg ((((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) * ·) e

section Step

variable {κ : Type*} [Fintype κ] {i : ι} {p' : κ → A (n + 2)}

/-- **The recursion along a step.** -/
theorem eventually_recursion [CharZero k] [Module.Finite k (A (n + 1))]
    [Module.Finite k (A (n + 2))] (h : T.IsSplitting z p) (h' : T.IsSplitting (p i) p')
    {w v : ι → k} (hw : ∀ j, T.cond n (p j) = w j • z) (hv : ∀ j, T.jm n * p j = v j • p j)
    {w' v' : κ → k} (hw' : ∀ j, T.cond (n + 1) (p' j) = w' j • p i)
    (hv' : ∀ j, T.jm (n + 1) * p' j = v' j • p' j) :
    ∀ᶠ u in cofinite, ∑ j, w' j / (u - v' j) =
      (∑ j, w j / (u - v j) + P.shift u) * P.factor (v i) u - P.shift u := by
  have hf : ∀ᶠ u in cofinite, ∀ R : A (n + 1), R * (u • 1 - T.jm n) = 1 →
      (u • 1 - T.jm n) * R = 1 →
        T.incl n (T.cond n R) * p i = (∑ j, w j / (u - v j)) • p i := by
    filter_upwards [h.eventually_cond_resolvent hw hv] with u hu R hR _
    rw [← h.incl_mul i, ← mul_assoc, ← map_mul, hu R hR, map_smul, smul_mul_assoc, h.incl_mul]
  filter_upwards [h'.eventually_cond_resolvent hw' hv', eventually_exists_resolvent (T.jm (n + 1)),
    T.eventually_cond_gen n (h.one_add_eta_mul_ne_zero (hv i)) (hv i) hf]
    with u hu ⟨R, hR, hR₂⟩ hgen
  exact (h.line i).smul_injective ((hu R hR).symm.trans (hgen R hR hR₂))

/-- **The step back along a step.** If only the summand `j` of the next splitting meets the cup
over a cap above `z`, its weight is the inverse of that of the step and its eigenvalue the
conjugate; the cup over a cap compressed to the step is the weight times this summand. -/
theorem back (h : T.IsSplitting z p) (h' : T.IsSplitting (p i) p') {j : κ}
    (hsupp : ∀ l, l ≠ j → p' l * (T.e n * T.incl (n + 1) (T.incl n z)) = 0 ∧
      T.e n * T.incl (n + 1) (T.incl n z) * p' l = 0)
    {w v : k} (hw : T.cond n (p i) = w • z) (hv : T.jm n * p i = v • p i)
    (hv₂ : p i * T.jm n = v • p i) :
    (∀ w', T.cond (n + 1) (p' j) = w' • p i → w * w' = 1) ∧ w ≠ 0 ∧
      T.incl (n + 1) (p i) * T.e n * T.incl (n + 1) (p i) = w • p' j ∧
      (Commute (T.jm (n + 1)) (T.incl (n + 1) (p i)) →
        T.jm (n + 1) * p' j = P.conj v • p' j) := by
  set Z := T.incl (n + 1) (T.incl n z)
  set q := T.incl (n + 1) (p i)
  set U := q * T.e n * q with hU
  have hZq : Z * q = q := by rw [← map_mul, h.incl_mul]
  have hZe : T.e n * Z = Z * T.e n := (T.commute_e n z).eq
  have hU' : U = q * (T.e n * Z) * q := by
    rw [hU, mul_assoc q (T.e n * Z), mul_assoc (T.e n) Z, hZq, mul_assoc]
  have hqq : q * q = q := by rw [← map_mul, (h.line i).idem]
  have hsum : ∑ l, p' l = q := h'.sum
  have hql : ∀ l, p' l * q = p' l := h'.mul_incl
  have hlq : ∀ l, q * p' l = p' l := h'.incl_mul
  have hleft : U = p' j * U := by
    calc U = (∑ l, p' l) * U := by
          rw [hsum, hU, ← mul_assoc, ← mul_assoc, hqq]
      _ = p' j * U := by
          rw [Finset.sum_mul, Finset.sum_eq_single j]
          · intro l _ hl
            rw [hU', ← mul_assoc, ← mul_assoc, hql, (hsupp l hl).1, zero_mul]
          · exact fun hj => absurd (Finset.mem_univ j) hj
  have hright : U = U * p' j := by
    calc U = U * ∑ l, p' l := by
          rw [hsum, hU]; simp only [mul_assoc, hqq]
      _ = U * p' j := by
          rw [Finset.mul_sum, Finset.sum_eq_single j]
          · intro l _ hl
            rw [hU', mul_assoc, hlq, mul_assoc, (hsupp l hl).2, mul_zero]
          · exact fun hj => absurd (Finset.mem_univ j) hj
  obtain ⟨c, hc⟩ := (h'.line j).corner U
  have hUc : U = c • p' j := by rw [← hc, ← hleft, ← hright]
  have hcond : T.cond (n + 1) U = p i := by
    rw [hU, T.cond_mul_right, T.cond_mul_left, T.cond_e, mul_one, (h.line i).idem]
  have hc0 : c ≠ 0 := fun h0 => (h.line i).ne_zero (by rw [← hcond, hUc, h0, zero_smul, map_zero])
  have hUU : U * U = w • U := by
    calc U * U = q * (T.e n * T.incl (n + 1) (p i * p i) * T.e n) * q := by
          rw [hU, map_mul]; simp only [q, mul_assoc]
      _ = q * (w • (Z * T.e n)) * q := by
          rw [(h.line i).idem, T.e_mul_mul_e, hw, map_smul, map_smul, smul_mul_assoc]
      _ = w • U := by rw [mul_smul_comm, smul_mul_assoc, ← hZe, ← hU']
  have hcw : c = w := by
    rw [hUc, smul_mul_assoc, mul_smul_comm, (h'.line j).idem, smul_smul, smul_smul] at hUU
    exact mul_right_cancel₀ hc0 ((h'.line j).smul_injective hUU)
  refine ⟨fun w' hw' => ?_, hcw ▸ hc0, hcw ▸ hUc, fun hcomm => ?_⟩
  · have e := hcond
    rw [hUc, map_smul, hw', smul_smul, hcw] at e
    exact (h.line i).smul_injective (e.trans (one_smul k _).symm)
  · have hne := h.one_add_eta_mul_ne_zero hv
    have hinv : p i * (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) =
        (1 + P.eta * v)⁻¹ • p i := by
      rw [eq_inv_smul_iff₀ hne, ← smul_mul_assoc, add_smul, one_smul, ← smul_smul, ← hv₂,
        ← mul_smul_comm]
      nth_rw 1 [← mul_one (p i)]
      rw [← mul_add, ← coe_jmUnit, Units.mul_inv_cancel_right]
    have hcj : p i * T.conjJm n = P.conj v • p i := by
      rw [conjJm, neg_mul, mul_neg, ← mul_assoc, mul_add, mul_smul_comm, mul_one, hv₂,
        ← add_smul, smul_mul_assoc, hinv, smul_smul, ← neg_smul, P.conj_eq, div_eq_mul_inv,
        neg_mul]
    have hyU : T.jm (n + 1) * U = P.conj v • U := by
      calc T.jm (n + 1) * U = q * (T.jm (n + 1) * T.e n) * q := by
            rw [hU, ← mul_assoc, ← mul_assoc, hcomm.eq]; simp only [mul_assoc]
        _ = T.incl (n + 1) (p i * T.conjJm n) * T.e n * q := by
            rw [T.jm_succ_mul_e, map_mul]; simp only [q, mul_assoc]
        _ = P.conj v • U := by rw [hcj, map_smul, smul_mul_assoc, smul_mul_assoc]
    rw [hUc, mul_smul_comm, smul_comm] at hyU
    exact smul_right_injective _ hc0 hyU

end Step

end IsSplitting

end Tower

end TubaWenzl
