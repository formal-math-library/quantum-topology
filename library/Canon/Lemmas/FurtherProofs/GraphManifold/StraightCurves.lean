/-
The curves of the words of straight lines.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve
import Canon.Lemmas.FurtherProofs.GraphManifold.WordCount
import Canon.Lemmas.FurtherProofs.GraphManifold.WordRays

/-!
# Curves of straight lines

The vertical steps of a straight line of unit squares are spread evenly over the horizontal ones.
So the curve of its word is freely homotopic to a straight line in the plane that avoids the
lattice, and every reduced word with such a curve is the word of a straight line.

## Main results

* `Words.exists_isFreelyHomotopic_ray`: the curve of the word of a straight line.
* `Words.isStraight_line`: reduced words whose curves are straight lines.
-/

open Set BorderedFloer BorderedFloer.PuncturedTorus BorderedFloer.CurveClassification
  BorderedFloer.CurvePairing

noncomputable section

namespace FurtherProofs.GraphManifold.Words

/-- The step in a direction. -/
theorem stepVector_eq (d : ZMod 4) : stepVector d = ((stepX d : ℝ), (stepY d : ℝ)) := by
  rcases (by revert d; decide : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
    simp +decide [stepVector, stepX, stepY]

/-- The letter after a vertex of the path of a word. -/
theorem wordStep_eq {k : ℕ} (w : Fin (k + 1) → ZMod 4) (n : ℤ) :
    wordStep w n = stepVector (line w n) := by
  rw [wordStep, line]
  congr 2
  refine Fin.ext ?_
  have h₀ := Int.emod_nonneg n (show ((k : ℤ) + 1) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos n (show (0 : ℤ) < k + 1 by omega)
  exact Nat.mod_eq_of_lt (by omega)

/-- The vertices of the path of a word are the squares of its line. -/
theorem wordVertex_eq {k : ℕ} (w : Fin (k + 1) → ZMod 4) (n : ℤ) :
    wordVertex w n = (1 / 2 + (lineX (line w) n : ℝ), 1 / 2 + (lineY (line w) n : ℝ)) := by
  refine congrFun (eq_of_succ_sub_eq (g := fun n : ℤ =>
    (1 / 2 + (lineX (line w) n : ℝ), 1 / 2 + (lineY (line w) n : ℝ))) ?_ fun j => ?_) n
  · rw [wordVertex, Int.zero_emod, Finset.filter_false_of_mem fun i _ => by omega]
    simp [lineX, lineY, primitive]
  · rw [wordVertex_add_one, neg_add_cancel_left, wordStep_eq, stepVector_eq,
      (isWalk_line (line w)).x_succ, (isWalk_line (line w)).y_succ]
    ext <;> simp

/-- The curve of a word joins the vertices by segments. -/
theorem wordCurve_eq {k : ℕ} (w : Fin (k + 1) → ZMod 4) (t : ℝ) :
    wordCurve w t = wordVertex w ⌊(k + 1) * t⌋ + Int.fract ((k + 1) * t) •
      (wordVertex w (⌊(k + 1) * t⌋ + 1) - wordVertex w ⌊(k + 1) * t⌋) := by
  rw [wordVertex_add_one, add_sub_cancel_left]
  rfl

/-- The number of vertical steps of a straight line up to a point between two steps. -/
def rayHeight (v : Fin 2 → ℤ) (s : ℝ) : ℝ :=
  (|v 0| * ⌊s⌋ / (|v 0| + |v 1|) : ℤ) + Int.fract s *
    ((|v 0| * (⌊s⌋ + 1) / (|v 0| + |v 1|) : ℤ) - (|v 0| * ⌊s⌋ / (|v 0| + |v 1|) : ℤ))

section word

variable {v : Fin 2 → ℤ} {k : ℕ} (hk : |v 0| + |v 1| = k + 1)

include hk

/-- The line of the word of a straight line. -/
theorem line_ray : line (fun i : Fin (k + 1) => ray v (i : ℕ)) = ray v := by
  ext1 n
  have hn : ((stepIdx k n : ℕ) : ℤ) = n % (k + 1) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
  rw [line, hn, ray, hk, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ray, hk]

/-- The word of a straight line is reduced. -/
theorem isReducedWord_ray : IsReducedWord fun i : Fin (k + 1) => ray v (i : ℕ) := fun i => by
  have h := isReducedLine_ray v (i : ℕ)
  rw [← line_ray hk, line, line, stepIdx_add_one, stepIdx_val] at h
  exact h

/-- The curve of the word of a straight line in coordinates. -/
theorem wordCurve_ray (t : ℝ) : wordCurve (fun i : Fin (k + 1) => ray v (i : ℕ)) t =
    (1 / 2 + (v 1).sign * ((k + 1) * t - rayHeight v ((k + 1) * t)),
      1 / 2 + (v 0).sign * rayHeight v ((k + 1) * t)) := by
  have hv : v ≠ 0 := fun h => by simp [h] at hk; omega
  have h := Int.floor_add_fract ((k + 1) * t)
  rw [wordCurve_eq, wordVertex_eq, wordVertex_eq, line_ray hk, lineX_ray hv, lineX_ray hv,
    lineY_ray hv, lineY_ray hv, rayHeight]
  ext
  · simp
    linear_combination ((v 1).sign : ℝ) * h
  · simp
    ring

/-- **The curve of the word of a straight line** is freely homotopic to a straight line in the
plane. -/
theorem exists_isFreelyHomotopic_ray : ∃ x : ℝ × ℝ, IsFreelyHomotopic
    (wordCurve fun i : Fin (k + 1) => ray v (i : ℕ)) fun t => x + t • latticePoint (v 1, v 0) := by
  have hN : (0 : ℝ) < k + 1 := by positivity
  have hs : ∀ a : ℤ, (a.sign : ℝ) * |(a : ℝ)| = a := fun a => by exact_mod_cast a.sign_mul_abs
  have hk' : |(v 0 : ℝ)| + |(v 1 : ℝ)| = k + 1 := by exact_mod_cast hk
  set c : ℝ := 1 / (2 * (k + 1)) - 1 / 2 with hc
  refine ⟨(1 / 2 - (v 1).sign * c, 1 / 2 + (v 0).sign * c), isFreelyHomotopic_of_segment
    (p := (v 1, v 0)) (isClosedCurve_wordCurve _).1 (by fun_prop) (fun t => ?_) (fun t => ?_)
      fun t u hu q hq => ?_⟩
  · have h : rayHeight v ((k + 1) * (t + 1)) = rayHeight v ((k + 1) * t) + |(v 0 : ℝ)| := by
      have e : ((k : ℝ) + 1) * (t + 1) = (k + 1) * t + ((k + 1 : ℤ) : ℝ) := by push_cast; ring
      have e' (n : ℤ) : |v 0| * (n + (k + 1)) / (k + 1) = |v 0| * n / (k + 1) + |v 0| := by
        rw [mul_add, Int.add_mul_ediv_right _ _ (by omega)]
      rw [rayHeight, e, Int.floor_add_intCast, Int.fract_add_intCast, add_right_comm, hk, e', e',
        rayHeight, hk]
      push_cast
      ring
    rw [wordCurve_ray hk, wordCurve_ray hk, h]
    ext
    · simp [latticePoint]
      linear_combination hs (v 1) - ((v 1).sign : ℝ) * hk'
    · simp [latticePoint]
      linear_combination hs (v 0)
  · rw [add_smul, one_smul, ← add_assoc]
  · rw [wordCurve_ray hk] at hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, latticePoint] at h1 h2
    set m : ℝ := (1 - u) * rayHeight v ((k + 1) * t) + u * (t * |(v 0 : ℝ)| + c) with hm
    have e1 : (v 1).sign * ((k + 1) * t - m) = (q.1 : ℝ) - 1 / 2 := by
      linear_combination h1 + u * t * hs (v 1) - u * t * (v 1).sign * hk'
    have e2 : (v 0).sign * m = (q.2 : ℝ) - 1 / 2 := by
      linear_combination h2 + u * t * hs (v 0)
    -- a lattice point would be met after a whole number of steps
    have hodd : ∀ z : ℤ, (z : ℝ) - 1 / 2 ≠ 0 := fun z h => by
      have h' : ((2 * z : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
      have h'' := Int.cast_injective h'
      omega
    have hsign : ∀ a : ℤ, ((a.sign : ℝ) ≠ 0) → a.sign = 1 ∨ a.sign = -1 := fun a h => by
      rcases lt_trichotomy a 0 with h0 | rfl | h0
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h0)
      · simp at h
      · exact Or.inl (Int.sign_eq_one_of_pos h0)
    have hs1 := hsign _ (left_ne_zero_of_mul (e1 ▸ hodd q.1))
    have hs0 := hsign _ (left_ne_zero_of_mul (e2 ▸ hodd q.2))
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (k + 1) * t = (z : ℝ) := by
      rcases hs1 with h | h <;> rcases hs0 with h' | h' <;>
        rw [h] at e1 <;> rw [h'] at e2 <;> push_cast at e1 e2
      · exact ⟨q.1 + q.2 - 1, by push_cast; linarith⟩
      · exact ⟨q.1 - q.2, by push_cast; linarith⟩
      · exact ⟨q.2 - q.1, by push_cast; linarith⟩
      · exact ⟨1 - q.1 - q.2, by push_cast; linarith⟩
    have hD : rayHeight v ((k + 1) * t) = (|v 0| * z / (k + 1) : ℤ) := by simp [hz, rayHeight, hk]
    have hr0 := Int.mul_ediv_add_emod (|v 0| * z) (k + 1)
    have hr1 : ((k : ℝ) + 1) * (|v 0| * z / (k + 1) : ℤ) ≤ |(v 0 : ℝ)| * z := by
      have := Int.emod_nonneg (|v 0| * z) (show (k + 1 : ℤ) ≠ 0 by omega)
      exact_mod_cast (by linarith : (k + 1) * (|v 0| * z / (k + 1)) ≤ |v 0| * z)
    have hr2 : |(v 0 : ℝ)| * z ≤ ((k : ℝ) + 1) * (|v 0| * z / (k + 1) : ℤ) + k := by
      have := Int.emod_lt_of_pos (|v 0| * z) (show (0 : ℤ) < k + 1 by omega)
      exact_mod_cast (by linarith : |v 0| * z ≤ (k + 1) * (|v 0| * z / (k + 1)) + k)
    generalize |v 0| * z / (k + 1) = y at hD hr1 hr2
    have hc' : (k + 1) * c = 1 / 2 - (k + 1) / 2 := by rw [hc]; field_simp
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have ha : |t * |(v 0 : ℝ)| + c - y| < 1 / 2 := by
      have e : (k + 1) * (t * |(v 0 : ℝ)| + c - y) =
          |(v 0 : ℝ)| * z - (k + 1) * y + (1 / 2 - (k + 1) / 2) := by
        linear_combination |(v 0 : ℝ)| * hz + hc'
      rw [abs_lt]
      constructor <;> refine lt_of_mul_lt_mul_left ?_ hN.le <;> linarith
    have hmD : |m - y| < 1 / 2 := by
      rw [show m - y = u * (t * |(v 0 : ℝ)| + c - y) by rw [hm, hD]; ring, abs_mul,
        abs_of_nonneg hu.1]
      nlinarith [abs_nonneg (t * |(v 0 : ℝ)| + c - y), hu.2]
    obtain ⟨h3, h4⟩ := abs_lt.1 hmD
    rcases hs0 with h | h <;> rw [h] at e2 <;> push_cast at e2
    · have h5 : ((2 * y : ℤ) : ℝ) < ((2 * q.2 : ℤ) : ℝ) := by push_cast; linarith
      have h6 : ((2 * q.2 - 2 : ℤ) : ℝ) < ((2 * y : ℤ) : ℝ) := by push_cast; linarith
      have h5' := Int.cast_lt.1 h5
      have h6' := Int.cast_lt.1 h6
      omega
    · have h5 : ((-2 * q.2 : ℤ) : ℝ) < ((2 * y : ℤ) : ℝ) := by push_cast; linarith
      have h6 : ((2 * y : ℤ) : ℝ) < ((2 - 2 * q.2 : ℤ) : ℝ) := by push_cast; linarith
      have h5' := Int.cast_lt.1 h5
      have h6' := Int.cast_lt.1 h6
      omega

end word

/-- Parallel straight lines that avoid the lattice are freely homotopic. -/
theorem isFreelyHomotopic_of_parallel {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {x y : ℝ × ℝ}
    (hx : IsClosedCurve fun t : ℝ => x + t • latticePoint p)
    (hy : IsClosedCurve fun t : ℝ => y + t • latticePoint p) :
    IsFreelyHomotopic (fun t => x + t • latticePoint p) fun t => y + t • latticePoint p := by
  obtain ⟨a, b, hab⟩ := hp
  have hab' : (a : ℝ) * p.1 + b * p.2 = 1 := by exact_mod_cast hab
  let h : ℝ × ℝ → ℝ := fun z => p.1 * z.2 - p.2 * z.1
  -- a line meets the lattice if its level is an integer
  have key : ∀ z : ℝ × ℝ, (IsClosedCurve fun t : ℝ => z + t • latticePoint p) →
      ∀ n : ℤ, h z ≠ n := fun z hz n e => by
    simp only [h] at e
    refine hz.2.2 (-(a * (z.1 + n * b) + b * (z.2 - n * a))) (-(n * b), n * a) ?_
    ext
    · simp [latticePoint]
      linear_combination -(z.1 + n * b) * hab' - b * e + n * b * hab'
    · simp [latticePoint]
      linear_combination -(z.2 - n * a) * hab' + a * e - n * a * hab'
  set m : ℤ := ⌊h x⌋ - ⌊h y⌋ with hm
  have hy' : h (y + latticePoint (-(m * b), m * a)) = h y + m := by
    simp only [h, latticePoint, Prod.fst_add, Prod.snd_add]
    push_cast
    linear_combination (m : ℝ) * hab'
  have e := isFreelyHomotopic_symm (isFreelyHomotopic_add hy (-(m * b), m * a))
  refine isFreelyHomotopic_trans (isFreelyHomotopic_of_segment (p := p) (by fun_prop)
    (by fun_prop) (fun t => ?_) (fun t => ?_) fun t u hu q hq => ?_) e
  · rw [add_smul, one_smul, ← add_assoc]
  · rw [add_smul, one_smul]
    abel
  · have hq' : (1 - u) * h x + u * (h y + m) = ((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ) := by
      have h1 := congrArg Prod.fst hq
      have h2 := congrArg Prod.snd hq
      simp only [latticePoint, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at h1 h2
      rw [← hy']
      simp only [h, latticePoint, Prod.fst_add, Prod.snd_add]
      push_cast at h1 h2 ⊢
      linear_combination p.1 * h2 - p.2 * h1
    have h3 : (⌊h x⌋ : ℝ) < h x := (Int.floor_le _).lt_of_ne fun e => key x hx _ e.symm
    have h4 : (⌊h y⌋ : ℝ) < h y := (Int.floor_le _).lt_of_ne fun e => key y hy _ e.symm
    have h5 := Int.lt_floor_add_one (h x)
    have h6 := Int.lt_floor_add_one (h y)
    have h7 : (m : ℝ) = ⌊h x⌋ - ⌊h y⌋ := by rw [hm]; push_cast; ring
    obtain ⟨h8, h9⟩ := convex_Ioo (⌊h x⌋ : ℝ) (⌊h x⌋ + 1) (x := h x) ⟨h3, h5⟩ (y := h y + m)
      ⟨by linarith, by linarith⟩ (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)
    rw [smul_eq_mul, smul_eq_mul, hq'] at h8 h9
    have h8' : ⌊h x⌋ < p.1 * q.2 - p.2 * q.1 := by exact_mod_cast h8
    have h9' : p.1 * q.2 - p.2 * q.1 < ⌊h x⌋ + 1 := by exact_mod_cast h9
    omega

/-- **A reduced word whose curve is freely homotopic to a straight line** in the plane is the word
of a straight line. -/
theorem isStraight_line {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) {k : ℕ}
    {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w) {x : ℝ × ℝ}
    (h : IsFreelyHomotopic (wordCurve w) fun t => x + t • latticePoint (v 1, v 0)) :
    IsStraight v (line w) := by
  have h0 := period_pos (ne_zero_of_isCoprime hv)
  obtain ⟨k', hk⟩ : ∃ k' : ℕ, |v 0| + |v 1| = k' + 1 := ⟨(|v 0| + |v 1| - 1).toNat, by omega⟩
  obtain ⟨y, hy⟩ := exists_isFreelyHomotopic_ray hk
  obtain ⟨rfl, s, hs⟩ := exists_rotation_of_isFreelyHomotopic hw (isReducedWord_ray hk)
    (isFreelyHomotopic_trans h (isFreelyHomotopic_trans (isFreelyHomotopic_of_parallel hv.symm
      (isClosedCurve_of_isFreelyHomotopic h).2 (isClosedCurve_of_isFreelyHomotopic hy).2)
        (isFreelyHomotopic_symm hy)))
  refine ⟨hv, -(s : ℕ), fun n => ?_⟩
  have h1 : stepIdx k n = stepIdx k (n + -(s : ℕ)) + s := by
    refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
    have h2 : ∀ m : ℤ, ((stepIdx k m : ℕ) : ℤ) = m % (k + 1) := fun m =>
      Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    rw [Fin.val_add, Int.natCast_mod, Nat.cast_add, h2, h2, Nat.cast_succ, Int.emod_add_emod,
      neg_add_cancel_right]
  rw [line, h1, ← hs]
  exact congrFun (line_ray hk) _

end FurtherProofs.GraphManifold.Words
