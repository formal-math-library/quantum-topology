/-
Continuous paths of two-forms which begin with convex combinations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuousForms

/-!
# Paths of two-forms which begin straight

Two two-forms on a four-orbifold whose squares are not negative are joined by their convex
combinations if their self-dual parts are the same at each point, in some metric and up to positive
factors.  Then a continuous path from one of them continues one from the other.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsFormPath.exists_of_samePart`
-/

open scoped Manifold Matrix
open Set
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

section Matrices

/-- The triangle inequality for the antiself-dual parts. -/
private theorem sum_mul_le {p₁ p₂ p₃ m₁ m₂ m₃ n₁ n₂ n₃ c : ℝ} (hc : 0 < c)
    (hm : m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 ≤ p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2)
    (hn : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 ≤ c ^ 2 * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2)) :
    m₁ * n₁ + m₂ * n₂ + m₃ * n₃ ≤ c * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) := by
  refine le_of_mul_le_mul_left ?_ hc
  nlinarith [sq_nonneg (c * m₁ - n₁), sq_nonneg (c * m₂ - n₂), sq_nonneg (c * m₃ - n₃),
    mul_le_mul_of_nonneg_left hm (sq_nonneg c)]

variable {A C : Matrix (Fin 4) (Fin 4) ℝ}

/-- Convex combinations of two-forms with the same self-dual part, up to a positive factor: the
square is not negative if those of the two-forms are not. -/
private theorem nonneg_add (hA : Aᵀ = -A) (hC : Cᵀ = -C)
    (hA0 : 0 ≤ A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2)
    (hC0 : 0 ≤ C 0 1 * C 2 3 - C 0 2 * C 1 3 + C 0 3 * C 1 2) {c : ℝ} (hc : 0 < c)
    (h : selfDual C = c • selfDual A) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let B := s • A + t • C
    0 ≤ B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2 := by
  have hA' : A 3 1 = -A 1 3 := by simpa using congrFun (congrFun hA 1) 3
  have hC' : C 3 1 = -C 1 3 := by simpa using congrFun (congrFun hC 1) 3
  have e0 : C 0 1 + C 2 3 = c * (A 0 1 + A 2 3) := congrFun h 0
  have e1 : C 0 2 + C 3 1 = c * (A 0 2 + A 3 1) := congrFun h 1
  have e2 : C 0 3 + C 1 2 = c * (A 0 3 + A 1 2) := congrFun h 2
  rw [hC', hA'] at e1
  have h1 := sum_mul_le (p₁ := A 0 1 + A 2 3) (p₂ := A 0 2 + -A 1 3) (p₃ := A 0 3 + A 1 2)
    (m₁ := A 0 1 - A 2 3) (m₂ := A 0 2 + A 1 3) (m₃ := A 0 3 - A 1 2) (n₁ := C 0 1 - C 2 3)
    (n₂ := C 0 2 + C 1 3) (n₃ := C 0 3 - C 1 2) hc (by nlinarith) (by
      rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← e0, ← e1, ← e2]
      nlinarith)
  have h2 : c * ((A 0 1 + A 2 3) ^ 2 + (A 0 2 + -A 1 3) ^ 2 + (A 0 3 + A 1 2) ^ 2) =
      (C 0 1 + C 2 3) * (A 0 1 + A 2 3) + (C 0 2 + -C 1 3) * (A 0 2 + -A 1 3) +
        (C 0 3 + C 1 2) * (A 0 3 + A 1 2) := by
    rw [e0, e1, e2]
    ring
  rw [h2] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have key : 0 ≤ A 0 1 * C 2 3 + C 0 1 * A 2 3 - A 0 2 * C 1 3 - C 0 2 * A 1 3 + A 0 3 * C 1 2 +
      C 0 3 * A 1 2 := by linarith
  have := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hs hs) hA0)
    (mul_nonneg (mul_nonneg hs ht) key)) (mul_nonneg (mul_nonneg ht ht) hC0)
  linarith

/-- Convex combinations of two-forms whose self-dual parts are the same in another frame, up to a
positive factor. -/
private theorem exists_pos_add (hA : Aᵀ = -A) (hC : Cᵀ = -C)
    (hA0 : 0 ≤ A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2)
    (hC0 : 0 ≤ C 0 1 * C 2 3 - C 0 2 * C 1 3 + C 0 3 * C 1 2) (h0 : A ≠ 0)
    (h : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧ ∃ c > (0 : ℝ),
      selfDual (B * C * Bᵀ) = c • selfDual (B * A * Bᵀ)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : let D := s • A + t • C
    D ≠ 0 ∧ 0 ≤ D 0 1 * D 2 3 - D 0 2 * D 1 3 + D 0 3 * D 1 2 := by
  obtain ⟨B, hB, c, hc, h1⟩ := h
  have hT {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ = -A) : (B * A * Bᵀ)ᵀ = -(B * A * Bᵀ) := by
    simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]
  have hD : (s • A + t • C)ᵀ = -(s • A + t • C) := by
    simp [hA, hC]; abel
  have h2 : B * (s • A + t • C) * Bᵀ = s • (B * A * Bᵀ) + t • (B * C * Bᵀ) := by
    simp [Matrix.mul_add, Matrix.add_mul]
  refine ⟨fun h3 => ?_, ?_⟩
  · have h4 : selfDual (B * (s • A + t • C) * Bᵀ) = (s + t * c) • selfDual (B * A * Bᵀ) := by
      rw [h2, add_smul, mul_smul, ← h1]
      funext i
      simp only [selfDual, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [h3, Matrix.mul_zero, Matrix.zero_mul] at h4
    have h5 : s + t * c ≠ 0 := fun h5 => by nlinarith [mul_nonneg ht hc.le]
    refine selfDual_ne_zero hA hA0 h0 hB ((smul_eq_zero.1 (h4.symm.trans ?_)).resolve_left h5)
    funext i
    simp [selfDual]
  · refine nonneg_of_mul_nonneg_right ?_ hB
    rw [← pfaffian_mul_mul_transpose hD, h2]
    refine nonneg_add (hT hA) (hT hC) ?_ ?_ hc h1 hs ht
    · rw [pfaffian_mul_mul_transpose hA]
      exact mul_nonneg hB.le hA0
    · rw [pfaffian_mul_mul_transpose hC]
      exact mul_nonneg hB.le hC0

end Matrices

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {K : Set M}
  {a : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} {b : M → Matrix (Fin 4) (Fin 4) ℝ}

/-- **A path from `b`** to the begin of the path `a`, if `b` and the end of `a` have the same
self-dual parts in other frames. -/
theorem MetricFrame.IsFormPath.exists_of_samePart (ha : T.IsFormPath K a)
    (haK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, a s x = a 0 x) (hb : T.IsOrientingForm b)
    (h : ∀ x, ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧ ∃ c > (0 : ℝ),
      selfDual (B * a 1 x * Bᵀ) = c • selfDual (B * b x * Bᵀ)) :
    ∃ H, T.IsFormPath K H ∧ H 0 = b ∧ H 1 = a 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set H : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ := fun s x =>
    if s ≤ 1 / 2 then (1 - 2 * s) • b x + (2 * s) • a 1 x else a (2 - 2 * s) x
  have hH {s : ℝ} (hs : s ≤ 1 / 2) (x : M) : H s x = (1 - 2 * s) • b x + (2 * s) • a 1 x :=
    if_pos hs
  have hH' {s : ℝ} (hs : 1 / 2 ≤ s) (x : M) : H s x = a (2 - 2 * s) x := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [hH le_rfl]
      norm_num
    · exact if_neg hs.not_ge
  have hm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : 1 / 2 ≤ s) : 2 - 2 * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.2], by linarith⟩
  have hp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s ≤ 1 / 2) (x : M) := exists_pos_add
    (hb.transpose_eq x) (ha.transpose_eq x h1) (hb.nonneg x) (ha.nonneg x h1) (hb.ne_zero x) (h x)
      (s := 1 - 2 * s) (t := 2 * s) (by linarith) (by linarith [hs.1]) (by ring)
  have h0 : H 0 = b := funext fun x => by simp [H]
  have h2 : H 1 = a 0 := funext fun x => by rw [hH' (by norm_num)]; norm_num
  refine ⟨H, ⟨fun {k s y} hs hy => ?_, fun {s} x hs => ?_, fun {s} x hs => ?_, fun {s} x hs => ?_,
    fun {s x} hs hx => ?_⟩, h0, h2⟩
  · have h3 : Icc (0 : ℝ) 1 ×ˢ (regular : Set (Cover I M)) =
        Icc 0 (1 / 2) ×ˢ regular ∪ Icc (1 / 2) 1 ×ˢ regular := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [h3]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hs' : s ≤ 1 / 2
      · have h4 : ContinuousWithinAt (fun q : ℝ × Cover I M =>
            T.cover.turn k q.2 * a 1 (proj q.2) * (T.cover.turn k q.2)ᵀ)
              (Icc 0 (1 / 2) ×ˢ regular) (s, y) :=
          (ha.continuousWithinAt h1 hy).comp (x := (s, y))
            (f := fun q : ℝ × Cover I M => ((1 : ℝ), q.2)) (by fun_prop) fun q hq => ⟨h1, hq.2⟩
        have h5 : ContinuousWithinAt (fun q : ℝ × Cover I M =>
            T.cover.turn k q.2 * b (proj q.2) * (T.cover.turn k q.2)ᵀ)
              (Icc 0 (1 / 2) ×ˢ regular) (s, y) :=
          ((hb.isFormPath K).continuousWithinAt hs hy).mono
            (prod_mono_left (Icc_subset_Icc_right (by norm_num)))
        have h6 {q : ℝ × Cover I M} (hq : q.1 ≤ 1 / 2) :
            T.cover.turn k q.2 * H q.1 (proj q.2) * (T.cover.turn k q.2)ᵀ =
              (1 - 2 * q.1) • (T.cover.turn k q.2 * b (proj q.2) * (T.cover.turn k q.2)ᵀ) +
                (2 * q.1) • (T.cover.turn k q.2 * a 1 (proj q.2) * (T.cover.turn k q.2)ᵀ) := by
          rw [hH hq]
          simp [Matrix.mul_add, Matrix.add_mul]
        exact (((by fun_prop : ContinuousWithinAt (fun q : ℝ × Cover I M => 1 - 2 * q.1) _ _).smul
          h5).add ((by fun_prop : ContinuousWithinAt (fun q : ℝ × Cover I M => 2 * q.1) _ _).smul
            h4)).congr (fun q hq => h6 hq.1.2) (h6 hs')
      · refine continuousWithinAt_of_notMem_closure fun h => hs' ?_
        rw [closure_prod_eq, isClosed_Icc.closure_eq] at h
        exact h.1.2
    · by_cases hs' : 1 / 2 ≤ s
      · have h4 : ContinuousWithinAt (fun q : ℝ × Cover I M =>
            T.cover.turn k q.2 * a (2 - 2 * q.1) (proj q.2) * (T.cover.turn k q.2)ᵀ)
              (Icc (1 / 2) 1 ×ˢ regular) (s, y) :=
          (ha.continuousWithinAt (hm hs hs') hy).comp (x := (s, y))
            (f := fun q : ℝ × Cover I M => (2 - 2 * q.1, q.2)) (by fun_prop) fun q hq =>
              ⟨hm ⟨by linarith [hq.1.1], hq.1.2⟩ hq.1.1, hq.2⟩
        exact h4.congr (fun q hq => by rw [hH' hq.1.1]) (by rw [hH' hs'])
      · refine continuousWithinAt_of_notMem_closure fun h => hs' ?_
        rw [closure_prod_eq, isClosed_Icc.closure_eq] at h
        exact h.1.1
  · rcases le_total s (1 / 2) with hs' | hs'
    · rw [hH hs']
      simp [hb.transpose_eq, ha.transpose_eq x h1]
      abel
    · rw [hH' hs']
      exact ha.transpose_eq x (hm hs hs')
  · rcases le_total s (1 / 2) with hs' | hs'
    · rw [hH hs']
      exact (hp hs hs' x).2
    · rw [hH' hs']
      exact ha.nonneg x (hm hs hs')
  · rcases le_total s (1 / 2) with hs' | hs'
    · rw [hH hs']
      exact (hp hs hs' x).1
    · rw [hH' hs']
      exact ha.ne_zero x (hm hs hs')
  · rw [h0, h2]
    rcases le_total s (1 / 2) with hs' | hs'
    · rw [hH hs', haK 1 h1 x hx]
      exact ⟨1 - 2 * s, 2 * s, by linarith, by linarith [hs.1], by ring, rfl⟩
    · rw [hH' hs', haK _ (hm hs hs') x hx]
      exact right_mem_segment ℝ _ _

end FurtherProofs.Orbifold
