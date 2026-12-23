/-
Minimal idempotents with two steps out of them.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Vertex

/-!
# Vertices with two neighbours

If only two steps lead out of the end of a step, namely the step back and one further step, then
the value of the crossing on the latter satisfies a quadratic equation in the parameters.

* `TubaWenzl.Tower.IsSplitting.quadratic`: the equation.
-/

namespace TubaWenzl.Tower.IsSplitting

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] {T : Tower P A} {n : ℕ} {z : A n} {ι : Type*} [Fintype ι]
  {p : ι → A (n + 1)} {κ : Type*} [Fintype κ] {i : ι} {p' : κ → A (n + 2)}

omit [Fintype ι] in
/-- An element compressed to a split idempotent is the sum of its compressions to the summands. -/
theorem compress_eq_sum (h' : T.IsSplitting (p i) p') {a : A (n + 2)} {c : κ → k}
    (hc : ∀ l, p' l * a * p' l = c l • p' l) :
    T.incl (n + 1) (p i) * a * T.incl (n + 1) (p i) = ∑ l, c l • p' l := by
  classical
  rw [← h'.sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single l (fun m _ hm => h'.ortho l m (Ne.symm hm) a)
    fun hl => absurd (Finset.mem_univ l) hl, hc]

/-- **The crossing on the only step onwards.** -/
theorem quadratic (h : T.IsSplitting z p) (h' : T.IsSplitting (p i) p') {j l : κ} (hjl : j ≠ l)
    (huniv : ∀ m, m = j ∨ m = l)
    (hsupp : ∀ l, l ≠ j → p' l * (T.e n * T.incl (n + 1) (T.incl n z)) = 0 ∧
      T.e n * T.incl (n + 1) (T.incl n z) * p' l = 0)
    {w v : k} (hw : T.cond n (p i) = w • z) (hv : T.jm n * p i = v • p i)
    (hv₂ : p i * T.jm n = v • p i) {s G : k} (hs : T.cond (n + 1) (p' l) = s • p i) (hs0 : s ≠ 0)
    (hG : p' l * (T.g n : A (n + 2)) * p' l = G • p' l) :
    P.d * G ^ 2 - (2 * P.r + P.eta) * G + P.eta * P.r = 0 := by
  classical
  obtain ⟨hback, hw0, hU, -⟩ := h.back h' hsupp hw hv hv₂
  have hz : IsLineIdempotent k (p i) := h.line i
  obtain ⟨w', hw'⟩ := h'.exists_weight hz j
  have hww : w * w' = 1 := hback w' hw'
  obtain ⟨B, hB⟩ := (h'.line j).corner (T.g n : A (n + 2))
  have hsum : ∀ f : κ → A (n + 2), ∑ m, f m = f j + f l := fun f =>
    Finset.sum_eq_add j l hjl (fun m _ hm => by rcases huniv m with e | e <;> simp [e] at hm)
      (fun e => absurd (Finset.mem_univ _) e) (fun e => absurd (Finset.mem_univ _) e)
  set q := T.incl (n + 1) (p i) with hq
  have hqq : q * q = q := by rw [hq, ← map_mul, hz.idem]
  have hqs : q = p' j + p' l := by rw [hq, ← h'.sum, hsum]
  -- the compressions of the crossing and of its inverse
  have c1 : q * (T.g n : A (n + 2)) * q = B • p' j + G • p' l := by
    rw [hq, h'.compress_eq_sum (c := fun m => if m = j then B else G), hsum, if_pos rfl,
      if_neg hjl.symm]
    intro m
    rcases huniv m with rfl | rfl
    · rw [if_pos rfl, hB]
    · rw [if_neg hjl.symm, hG]
  have c2 : q * (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * q =
      (B - P.eta + P.eta * w) • p' j + (G - P.eta) • p' l := by
    have e : (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) =
        (T.g n : A (n + 2)) - P.eta • (1 - T.e n) := by
      rw [← T.skein n]; abel
    have hU' : q * T.e n * q = w • p' j := hU
    rw [e, mul_sub, sub_mul, c1, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, hqq, hU',
      hqs]
    module
  -- the expectations
  have e0 : w' + s = P.d := by
    have e := T.cond_incl (n + 1) (p i)
    rw [← hq, hqs, map_add, hw', hs, ← add_smul] at e
    exact hz.smul_injective e
  have e1 : B * w' + G * s = P.r := by
    have e : T.cond (n + 1) (q * (T.g n : A (n + 2)) * q) = (P.r : k) • p i := by
      rw [hq, T.cond_mul_right, T.cond_mul_left, T.cond_g, mul_smul_comm, mul_one, smul_mul_assoc,
        hz.idem]
    rw [c1, map_add, map_smul, map_smul, hw', hs, smul_smul, smul_smul, ← add_smul] at e
    exact hz.smul_injective e
  have e2 : B * (B - P.eta + P.eta * w) * w' + G * (G - P.eta) * s = w := by
    have e : T.cond (n + 1) (q * (T.g n : A (n + 2)) * q *
        (q * (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * q)) = w • p i := by
      have e' : q * (T.g n : A (n + 2)) * q *
          (q * (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) * q) =
          q * ((T.g n : A (n + 2)) * q * (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2))) * q := by
        simp only [mul_assoc]
        rw [← mul_assoc q q, hqq]
      rw [e', hq, T.cond_mul_right, T.cond_mul_left, T.cond_conj, hw, map_smul, mul_smul_comm,
        smul_mul_assoc, h.mul_incl, hz.idem]
    have hj := (h'.line j).idem
    have hl := (h'.line l).idem
    have hjl' : p' j * p' l = 0 := by simpa using h'.ortho j l hjl 1
    have hlj' : p' l * p' j = 0 := by simpa using h'.ortho l j hjl.symm 1
    rw [c1, c2] at e
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hj, hl, hjl', hlj', smul_zero,
      add_zero, zero_add, smul_smul, map_add, map_smul, hw', hs] at e
    rw [← add_smul] at e
    have e' := hz.smul_injective e
    linear_combination e'
  have hr := P.r.ne_zero
  have hsk := P.skein
  have hsk' : (P.r : k) ^ 2 - 1 = P.eta * (P.d - 1) * P.r := by
    rw [Param.eta]
    field_simp at hsk ⊢
    linear_combination hsk
  have hB' : B = w * (P.r - G * s) := by linear_combination w * e1 - B * hww
  have hd : s * w + 1 = P.d * w := by linear_combination w * e0 - hww
  rw [hB'] at e2
  refine mul_left_cancel₀ (mul_ne_zero hs0 hw0) ?_
  linear_combination e2 - w * hsk' + P.eta * P.r * hd - G ^ 2 * s * hd -
    (P.r - G * s) * (w * (P.r - G * s) - P.eta + P.eta * w) * hww

end TubaWenzl.Tower.IsSplitting
