/-
The intersections of families of curves with signed multiplicities, read on their lines.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.CurveCount
import Canon.Lemmas.FurtherProofs.GraphManifold.DirectedLines
import Canon.Lemmas.FurtherProofs.GraphManifold.SignedCurves

/-!
# Intersections and lines

The number of intersections of two families of curves is the number of the passages of their lines,
counted with the ranks of the local systems, and an excess for the common periods.  Without excess
it is the absolute value of the signed number exactly when all passages have one sign.

## Main definitions

* `SignedCurves.excess`: what the common periods of two curves add.
* `SignedCurves.lines`: the lines of the curves, with directions.

## Main results

* `SignedCurves.exists_intersection_eq`: the number of intersections by the signs of the passages.
* `SignedCurves.excess_reflect_ne_zero`: curves round a puncture and their reflections.
* `SignedCurves.eq_natAbs_cross_iff`: the number of intersections and the signed one.
-/

noncomputable section

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.CurvePairing

namespace FurtherProofs.GraphManifold

/-- A matrix over the field of two elements is intertwined with its transpose. -/
theorem exists_mul_eq_mul_transpose {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ u ≠ 0, A * u = u * A.transpose := by
  obtain ⟨S, hS⟩ : ∃ S : (Sym2 (Fin n) → ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2),
      ∀ x i j, S x i j = x s(i, j) :=
    ⟨{ toFun x i j := x s(i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }, fun _ _ _ => rfl⟩
  let f : (Sym2 (Fin n) → ZMod 2) →ₗ[ZMod 2] Sym2 (Fin n) → ZMod 2 :=
    LinearMap.pi fun e => e.lift ⟨fun i j =>
      { toFun x := (A * S x) i j + (A * S x) j i
        map_add' x y := by
          simp only [map_add, Matrix.mul_add, Matrix.add_apply]
          exact add_add_add_comm _ _ _ _
        map_smul' t x := by simp [mul_add] }, fun _ _ => LinearMap.ext fun _ => add_comm _ _⟩
  have hf : ¬ Function.Surjective f := fun h => by
    obtain ⟨x, hx⟩ := h 1
    have h1 := congrFun hx s(⟨0, hn⟩, ⟨0, hn⟩)
    exact absurd ((CharTwo.add_self_eq_zero _).symm.trans h1) zero_ne_one
  rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero] at hf
  push Not at hf
  obtain ⟨x, hx, h0⟩ := hf
  have hT : (S x).transpose = S x := by
    ext i j
    rw [Matrix.transpose_apply, hS, hS, Sym2.eq_swap]
  refine ⟨S x, fun h => h0 (funext fun e => ?_), ?_⟩
  · induction e with
    | _ i j => exact (hS x i j).symm.trans (congrFun (congrFun h i) j)
  · ext i j
    have h1 : (A * S x) i j + (A * S x) j i = 0 := congrFun hx s(i, j)
    rw [CharTwo.add_eq_zero.1 h1, ← Matrix.transpose_apply (A * S x), Matrix.transpose_mul, hT]

namespace Words

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- Opposite letters count with opposite signs. -/
theorem letterSum_add_two (w : Fin (k + 1) → ZMod 4) (d : ZMod 4) :
    letterSum w (d + 2) = -letterSum w d := by
  rw [letterSum, letterSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero, neg_sub]

/-- The width of a word. -/
theorem sum_stepX (w : Fin (k + 1) → ZMod 4) : ∑ i, stepX (w i) = -letterSum w 1 := by
  have key : ∀ d : ZMod 4,
      stepX d = -((if d = 1 then 1 else 0) - if d = 1 + 2 then 1 else 0) := by decide
  rw [letterSum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key _

/-- The height of a word. -/
theorem sum_stepY (w : Fin (k + 1) → ZMod 4) : ∑ i, stepY (w i) = letterSum w 2 := by
  have key : ∀ d : ZMod 4,
      stepY d = (if d = 2 then 1 else 0) - if d = 2 + 2 then 1 else 0 := by decide
  exact Finset.sum_congr rfl fun i _ => key _

/-- The intersection number by the numbers of letters. -/
theorem crossNumber_eq_letterSum (w : Fin (k + 1) → ZMod 4) (w' : Fin (k' + 1) → ZMod 4) :
    crossNumber w w' = letterSum w 1 * letterSum w' 2 - letterSum w 2 * letterSum w' 1 := by
  rw [crossNumber, sum_stepX, sum_stepX, sum_stepY, sum_stepY]
  ring

/-- The numbers of letters of words with a common period. -/
theorem mul_letterSum_eq {g : FreeGroup (Fin 2)} {a b : ℤ}
    (h : periodWord w ^ a * g = g * periodWord w' ^ b) (x : ZMod 4) :
    a * letterSum w x = b * letterSum w' x := by
  let s : ZMod 4 → Fin 2 → ℤ := fun x i =>
    (if PuncturedTorus.dirLetter x = (i, true) then 1 else 0) -
      if PuncturedTorus.dirLetter x = (i, false) then 1 else 0
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (s x i)
  have hf : ∀ {k : ℕ} (w : Fin (k + 1) → ZMod 4),
      Multiplicative.toAdd (f (periodWord w)) = letterSum w x := fun w => by
    have key : ∀ x d : ZMod 4, (if (PuncturedTorus.dirLetter d).2 then
        s x (PuncturedTorus.dirLetter d).1 else -s x (PuncturedTorus.dirLetter d).1) =
        (if d = x then 1 else 0) - if d = x + 2 then 1 else 0 := by decide
    rw [periodWord, PuncturedTorus.wordLetters, FreeGroup.lift_mk, List.map_ofFn, List.prod_ofFn,
      toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← key]
    cases h : (PuncturedTorus.dirLetter (w i)).2 <;> simp [h]
  have h1 := congrArg (fun g => Multiplicative.toAdd (f g)) h
  simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hf, smul_eq_mul] at h1
  linarith

/-- The letters of a word that turns at every step. -/
theorem apply_stepIdx_of_turn {ε : ZMod 4} (h : ∀ i, w (i + 1) = w i + ε) (n : ℤ) :
    w (stepIdx k n) = w 0 + ε * n := by
  have key : ∀ n : ℤ, w (stepIdx k (n + 1)) = w (stepIdx k n) + ε := fun n => by
    rw [stepIdx_add_one, h]
  induction n using Int.induction_on with
  | zero => simpa using congrArg w (stepIdx_val (0 : Fin (k + 1)))
  | succ n ih =>
    rw [key, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := key (-n - 1)
    rw [sub_add_cancel, ih] at h1
    push_cast at h1 ⊢
    linear_combination -h1

/-- A word that turns at every step, read backwards, is its reflection. -/
theorem exists_commonPeriod (h : CurvePairing.IsTurning w) :
    ∃ g, periodWord (fun i => 3 - w i) * g = g * (periodWord w)⁻¹ := by
  obtain ⟨ε, hε, h⟩ := h
  have hε' : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (ε * (1 - 2 * w 0))
  have hj : ∀ t : ℕ, Joined (fun i => 3 - w i) w (0 + t) (m + t * direction false) false :=
      fun t => by
    rw [joined_iff, apply_stepIdx_of_turn h, apply_stepIdx_of_turn h]
    simp only [direction, Bool.false_eq_true, if_false]
    push_cast
    rw [hm]
    linear_combination (2 * w 0 - 1) * hε'
  have h1 := label_run 0 m false (k + 1) fun t _ => hj t
  have h2 := label_add_period (w := fun i => 3 - w i) (w' := w) 0 (m + offset (!false)) 1 (-1)
  refine ⟨_, eq_mul_inv_of_mul_eq (Eq.trans ?_ h1)⟩
  rw [zpow_one, neg_neg, zpow_one] at h2
  rw [← h2]
  congr 1 <;> simp [direction]
  ring

end Words

namespace SignedCurves

open Words

/-- What the common periods of two curves add to the number of their intersections. -/
def excess (W W' : SignedCurves) (c : Fin W.card) (d : Fin W'.card) : ℕ :=
  2 * ∑ᶠ q : {q : PeriodQuotient (W.word c) (W'.word d) //
      ∃ g, periodClass (W.word c) (W'.word d) g = q ∧ HasCommonPeriod (W.word c) (W'.word d) g},
    Module.finrank (ZMod 2)
      (periodicFixed (W.word c) (W'.word d) (W.system c) (W'.system d) q.1.out)

/-- The lines of the curves, with directions. -/
def lines (W : SignedCurves) : Set (ℤ → ZMod 4) :=
  directedLines W.word (fun c => W.rank c) W.mult

/-- The intersections of two families of curves by the signs of the passages. -/
theorem exists_intersection_eq (W W' : SignedCurves) :
    ∃ i : Fin W.card → Fin W'.card → ℕ,
      (∀ c d, ∃ p q : ℕ, i c d = p + q ∧ crossNumber (W.word c) (W'.word d) = p - q ∧
        (0 < p ↔ Passes 1 (line (W.word c)) (line (W'.word d))) ∧
          (0 < q ↔ Passes (-1) (line (W.word c)) (line (W'.word d)))) ∧
      W.intersection W' =
        ∑ c, ∑ d, W.rank c * W'.rank d * i c d + ∑ c, ∑ d, W.excess W' c d := by
  refine ⟨_, fun c d => exists_count (W.isReducedWord c) (W'.isReducedWord d) (W.system c)
    (W'.system d), ?_⟩
  simp only [intersection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [finrank_morphismHomology_words (W.isReducedWord c) (W.system c) (W'.isReducedWord d)
    (W'.system d) _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl, finsum_fixed_eq, mul_comm, excess]

/-- The signed number of intersections. -/
theorem cross_eq (W W' : SignedCurves) :
    W.cross W' = -∑ c, ∑ d, W.mult c * W'.mult d * crossNumber (W.word c) (W'.word d) := by
  simp only [cross, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [crossNumber_eq_letterSum]
  ring

/-- Nothing is added exactly when no common period has fixed values. -/
theorem excess_eq_zero_iff {W W' : SignedCurves} {c : Fin W.card} {d : Fin W'.card} :
    W.excess W' c d = 0 ↔ ∀ g, HasCommonPeriod (W.word c) (W'.word d) g →
      periodicFixed (W.word c) (W'.word d) (W.system c) (W'.system d) g = ⊥ := by
  have hfin : Finite {q : PeriodQuotient (W.word c) (W'.word d) // ∃ g,
      periodClass (W.word c) (W'.word d) g = q ∧ HasCommonPeriod (W.word c) (W'.word d) g} :=
    (finite_labelled_classes (W.word c) (W'.word d)).subset (by
      rintro _ ⟨g, rfl, hg⟩
      obtain ⟨n, m, rfl⟩ :=
        exists_label_of_hasCommonPeriod (W.isReducedWord c) (W'.isReducedWord d) hg
      exact ⟨n, m, rfl⟩)
  have := Fintype.ofFinite {q : PeriodQuotient (W.word c) (W'.word d) // ∃ g,
      periodClass (W.word c) (W'.word d) g = q ∧ HasCommonPeriod (W.word c) (W'.word d) g}
  rw [excess, finsum_eq_sum_of_fintype, mul_eq_zero, or_iff_right two_ne_zero,
    Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_imp_iff, Submodule.finrank_eq_zero]
  constructor
  · intro h g hg
    rw [← h ⟨_, g, rfl, hg⟩]
    exact periodicFixed_eq_of_class (Quotient.out_eq _).symm
  · rintro h ⟨_, g, rfl, hg⟩
    rw [← h g hg]
    exact periodicFixed_eq_of_class (Quotient.out_eq _)

/-- Curves with a common period have parallel classes. -/
theorem exists_smul_eq_of_excess_ne_zero {W W' : SignedCurves} {c : Fin W.card} {d : Fin W'.card}
    (h : W.excess W' c d ≠ 0) : ∃ a b : ℤ, a ≠ 0 ∧
      ∀ x, a * letterSum (W.word c) x = b * letterSum (W'.word d) x := by
  rw [Ne, excess_eq_zero_iff] at h
  push Not at h
  obtain ⟨g, ⟨a, b, ha, hg⟩, -⟩ := h
  exact ⟨a, b, ha, mul_letterSum_eq hg⟩

/-- A curve round a puncture has a common period with its reflection. -/
theorem excess_reflect_ne_zero {W : SignedCurves} {c : Fin W.card}
    (h : CurvePairing.IsTurning (W.word c)) : W.reflect.excess W c c ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_commonPeriod h
  obtain ⟨u, hu, hu'⟩ := exists_mul_eq_mul_transpose (W.rank_pos c) (W.system c).1
  have hper : ∀ a : ℤ, periodWord (fun i => 3 - W.word c i) ^ a * g =
      g * periodWord (W.word c) ^ (-a) := fun a =>
    inv_zpow' (periodWord (W.word c)) a ▸ (SemiconjBy.zpow_right hg.symm a).symm
  have h1 : periodTransport (transposeUnit (W.system c)⁻¹) (W.system c) 1 (-1) u = u := by
    rw [periodTransport, zpow_neg_one, zpow_neg_one]
    show ((W.system c)⁻¹⁻¹).1.transpose.transpose * u * (W.system c)⁻¹.1.transpose = u
    rw [inv_inv, Matrix.transpose_transpose, hu', Matrix.mul_assoc, ← Matrix.transpose_mul,
      Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]
  have h2 : ∀ a : ℤ, periodTransport (transposeUnit (W.system c)⁻¹) (W.system c) a (-a) u = u :=
    fun a => by
    induction a using Int.induction_on with
    | zero => exact periodTransport_zero u
    | succ n ih => rw [neg_add, ← periodTransport_add, h1, ih]
    | pred n ih =>
      conv_lhs => rw [← h1]
      rw [periodTransport_add, sub_add_cancel, neg_sub', sub_neg_eq_add, add_neg_cancel_right, ih]
  intro h0
  have h3 : periodicFixed (fun i => 3 - W.word c i) (W.word c) (transposeUnit (W.system c)⁻¹)
      (W.system c) g = ⊥ := excess_eq_zero_iff.1 h0 g ⟨1, -1, one_ne_zero, hper 1⟩
  refine hu ((Submodule.eq_bot_iff _).1 h3 u fun a b hab => ?_)
  have h4 : b + a = 0 := eq_zero_of_commonPeriod (w := W.word c) (g := 1) (W.isReducedWord c) (by
    rw [zpow_zero, one_mul, one_mul, zpow_add, ← mul_left_cancel ((hper a).symm.trans hab),
      ← zpow_add, neg_add_cancel, zpow_zero])
  rw [eq_neg_of_add_eq_zero_left h4, h2]

/-- The number of intersections is at least the signed one, and it is the same if the passages have
one sign and no common period adds anything. -/
theorem eq_natAbs_cross_iff (W W' : SignedCurves) :
    0 < (W.cross W').natAbs ∧ W.intersection W' = (W.cross W').natAbs ↔
      (∀ c d, W.excess W' c d = 0) ∧ ∃ ε, IsOneWay ε W.lines W'.lines := by
  obtain ⟨i, hi, h⟩ := W.exists_intersection_eq W'
  have h1 := exists_isOneWay_iff (w := W.word) (w' := W'.word)
    (fun c => Int.natCast_pos.2 (W.rank_pos c)) (fun c => Int.natCast_pos.2 (W'.rank_pos c))
    W.abs_mult_le W'.abs_mult_le hi (Int.natCast_nonneg (∑ c, ∑ d, W.excess W' c d))
  rw [Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h1
  simp only [Finset.mem_univ, Finset.sum_eq_zero_iff, true_imp_iff] at h1
  rw [lines, lines, ← h1, and_comm, Int.natAbs_pos, cross_eq, neg_ne_zero, Int.natAbs_neg,
    ← Int.natCast_inj, Int.natCast_natAbs, h]
  push_cast
  rfl

/-- The same for curves with classes that are not zero. -/
theorem eq_natAbs_cross_iff_of_ne_zero {W : SignedCurves} (W' : SignedCurves)
    (h : ∀ c, ∃ x, letterSum (W.word c) x ≠ 0) :
    0 < (W.cross W').natAbs ∧ W.intersection W' = (W.cross W').natAbs ↔
      ∃ ε, IsOneWay ε W.lines W'.lines := by
  rw [eq_natAbs_cross_iff, and_iff_right_iff_imp]
  intro hε
  by_contra! h0
  obtain ⟨c, d, h0⟩ := h0
  obtain ⟨i, hi, -⟩ := W.exists_intersection_eq W'
  have h1 := exists_isOneWay_iff (w := W.word) (w' := W'.word)
    (fun c => Int.natCast_pos.2 (W.rank_pos c)) (fun c => Int.natCast_pos.2 (W'.rank_pos c))
    W.abs_mult_le W'.abs_mult_le hi le_rfl
  refine (h1.2 ⟨rfl, hε⟩).2 (Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun d' _ => ?_)
  obtain ⟨a, b, ha, hab⟩ := exists_smul_eq_of_excess_ne_zero h0
  obtain ⟨p, hp, hW⟩ := W.exists_parallel
  obtain ⟨q, hq, hW'⟩ := W'.exists_parallel
  have key : ∀ {x y s s' t t' : ℚ}, (x ≠ 0 ∨ y ≠ 0) → x * s + y * s' = 0 → x * t + y * t' = 0 →
      s * t' = s' * t := fun {x y s s' t t'} h h1 h2 => by
    rcases h with h | h
    · exact mul_left_cancel₀ h (by linear_combination t' * h1 - s' * h2)
    · exact mul_left_cancel₀ h (by linear_combination s * h2 - t * h1)
  have hne : ∀ {x : Fin 2 → ℚ}, x ≠ 0 → x 0 ≠ 0 ∨ x 1 ≠ 0 := fun {x} hx => by
    by_contra! h
    exact hx (funext fun i => by fin_cases i <;> simp [h])
  have hc : letterSum (W.word c) 1 ≠ 0 ∨ letterSum (W.word c) 2 ≠ 0 := by
    obtain ⟨x, hx⟩ := h c
    by_contra! h
    have hx' : ∀ x : ZMod 4, x = 1 ∨ x = 2 ∨ x = 1 + 2 ∨ x = 2 + 2 := by decide
    rcases hx' x with rfl | rfl | rfl | rfl <;> simp [letterSum_add_two, h] at hx
  have hd : q 0 * letterSum (W.word c) 1 + q 1 * letterSum (W.word c) 2 = 0 := by
    have e1 := congrArg (fun z : ℤ => (z : ℚ)) (hab 1)
    have e2 := congrArg (fun z : ℤ => (z : ℚ)) (hab 2)
    push_cast at e1 e2
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 ha)
      (by linear_combination q 0 * e1 + q 1 * e2 + b * hW' d)
  have h2 := key (hne hp) (hW c) (hW c')
  have h3 := key (hne hq) hd (hW' d')
  have h4 := key (x := letterSum (W.word c) 1) (y := letterSum (W.word c) 2)
    (s := letterSum (W.word c') 2) (s' := -letterSum (W.word c') 1)
    (t := letterSum (W'.word d') 2) (t' := -letterSum (W'.word d') 1) (by exact_mod_cast hc)
    (by linear_combination h2) (by linear_combination h3)
  rw [crossNumber_eq_letterSum, mul_eq_zero]
  right
  have h5 : (letterSum (W.word c') 1 * letterSum (W'.word d') 2 -
      letterSum (W.word c') 2 * letterSum (W'.word d') 1 : ℚ) = 0 := by linear_combination h4
  exact_mod_cast h5

end SignedCurves

end FurtherProofs.GraphManifold
