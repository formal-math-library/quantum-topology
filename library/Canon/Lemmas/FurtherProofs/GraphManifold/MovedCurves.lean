/-
Curves round the puncture and straight lines under changes of the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Simple
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange
import Canon.Lemmas.FurtherProofs.GraphManifold.CurveLines
import Canon.Lemmas.FurtherProofs.GraphManifold.StraightCurves
import Canon.Lemmas.FurtherProofs.GraphManifold.WordClasses

/-!
# Words of curves under changes of the torus

A linear change of the torus with one puncture carries closed curves to closed curves.  The words of
curves round the puncture are those that turn at every step.  These curves are the powers of the
boundary, which the change fixes, and so they stay curves round the puncture.  Straight lines stay
straight lines.

## Main results

* `Words.isTurning_iff_isConj`: the words that turn at every step.
* `Words.isTurning_of_isParallel`: curves round the puncture under changes of the torus.
* `Words.exists_isStraight_of_isParallel`: straight lines under linear changes of the torus.
-/

noncomputable section

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CurveUniqueness
  BorderedFloer.PuncturedTorus
open BorderedFloer.CurvePosition (commutator₀)

namespace FurtherProofs.GraphManifold.Words

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4} {v : Fin 2 → ℤ}

/-- A word turns at every step if its line does. -/
theorem isTurning_line_iff : IsTurning (line w) ↔ CurvePairing.IsTurning w := by
  have h : ∀ ε : ZMod 4,
      (∀ n, line w (n + 1) = line w n + ε) ↔ ∀ i, w (i + 1) = w i + ε := fun ε =>
    ⟨fun h i => by simpa [line, stepIdx_add_one, stepIdx_val] using h (i : ℕ),
      fun h n => by rw [line, line, stepIdx_add_one, h]⟩
  simp only [CurvePairing.IsTurning, exists_eq_or_imp, exists_eq_left, ← h, ← sub_eq_add_neg]
  rfl

/-- The words that turn at every step are powers of the boundary of the punctured torus. -/
theorem isTurning_iff_isConj (hw : IsReducedWord w) :
    CurvePairing.IsTurning w ↔ ∃ n : ℤ, IsConj (periodWord w) (commutator₀ ^ n) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    have h4 : ((k + 1 : ℕ) : ZMod 4) = 0 := by
      have h1 := apply_stepIdx_of_turn h (0 + (k + 1))
      rw [stepIdx_add_period, apply_stepIdx_of_turn h] at h1
      push_cast at h1 ⊢
      rcases hε with rfl | rfl
      · linear_combination -h1
      · linear_combination h1
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h4
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    obtain rfl : k = 4 * m + 3 := by omega
    have hs : w = squareLoop (w 0) ε m := funext fun i => by
      conv_lhs => rw [← stepIdx_val i]
      rw [apply_stepIdx_of_turn h, squareLoop, Int.cast_natCast]
    have key : ∀ b ε : ZMod 4, ε = 1 ∨ ε = -1 → ∃ (x y : ZMod 4) (s t : Bool),
        FreeGroup.mk (if s then [dirLetter x] else [dirLetter x, dirLetter y]) *
          FreeGroup.mk [dirLetter b, dirLetter (b + ε), dirLetter (b + 2 * ε),
            dirLetter (b + 3 * ε)] *
          (FreeGroup.mk (if s then [dirLetter x] else [dirLetter x, dirLetter y]))⁻¹ =
        if t then commutator₀ else commutator₀⁻¹ := by
      decide
    rw [hs, periodWord_squareLoop]
    obtain ⟨x, y, s, t, h⟩ := key (w 0) ε hε
    have h' := (isConj_iff.2 ⟨_, h⟩).pow (m + 1)
    cases t
    · exact ⟨-(m + 1 : ℕ), by rwa [zpow_neg, zpow_natCast, ← inv_pow]⟩
    · exact ⟨(m + 1 : ℕ), by rwa [zpow_natCast]⟩
  · rintro ⟨n, hn⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact periodWord_ne_one hw (isConj_one_left.1 hn)
    rcases lt_or_gt_of_ne hn0 with h | h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m + 1 : ℕ) := ⟨(-n - 1).toNat, by omega⟩
      refine isTurning_of_isConj_squareLoop hw (b := 2) (Or.inl rfl) m ?_
      rw [periodWord_squareLoop]
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
      refine isTurning_of_isConj_squareLoop hw (b := 3) (Or.inr rfl) m ?_
      rw [periodWord_squareLoop]
      rwa [zpow_natCast] at hn

/-- Changes of the torus carry curves round the puncture to such curves. -/
theorem isTurning_of_isParallel {K : ℝ × ℝ ≃ₜ ℝ × ℝ} (hK : IsTorusChange K) (hw : IsReducedWord w)
    (hw' : IsReducedWord w') (h : IsParallel (wordCurve w') fun t => K (wordCurve w t))
    (ht : CurvePairing.IsTurning w) : CurvePairing.IsTurning w' := by
  obtain ⟨u, -, hu⟩ := exists_twistAction_holonomy_torusChange hK
  have key : ∀ {k : ℕ} {w : Fin (k + 1) → ZMod 4}, IsReducedWord w → CurvePairing.IsTurning w →
      IsFreelyHomotopic (wordCurve w') (fun t => K (wordCurve w t)) → CurvePairing.IsTurning w' :=
    fun {k w} hw ht h => by
    obtain ⟨n, hn⟩ := (isTurning_iff_isConj hw).1 ht
    refine (isTurning_iff_isConj hw').2 ⟨n, ?_⟩
    have h1 := holonomy_eq_of_isFreelyHomotopic h
    rw [holonomy_wordCurve, hu _ _ (isClosedCurve_wordCurve w) (holonomy_wordCurve w),
      ConjClasses.mk_eq_mk_iff_isConj] at h1
    have h2 : IsConj (Knot.GenusOneFibred.twistAction u (periodWord w))
        (Knot.GenusOneFibred.twistAction u (commutator₀ ^ n)) :=
      (Knot.GenusOneFibred.twistAction u).toMonoidHom.map_isConj hn
    rw [map_zpow, show Knot.GenusOneFibred.twistAction u commutator₀ = commutator₀ from
      Knot.GenusOneFibred.twistAction_boundaryWord u] at h2
    exact h1.trans h2
  rcases h with h | h
  · exact key hw ht h
  · refine key (isReducedWord_rev hw) ?_ (isFreelyHomotopic_trans h
      (isFreelyHomotopic_torusChange hK (isFreelyHomotopic_wordCurve_reverse w)))
    obtain ⟨ε, hε, h⟩ := ht
    refine ⟨-ε, by rcases hε with rfl | rfl <;> simp, fun i => ?_⟩
    have e : Fin.rev (i + 1) + 1 = Fin.rev i := by
      rw [← Fin.last_sub, ← Fin.last_sub]
      abel
    have h1 := h (Fin.rev (i + 1))
    rw [e] at h1
    show w (Fin.rev (i + 1)) + 2 = w (Fin.rev i) + 2 + -ε
    linear_combination -h1

/-- The letters after a letter. -/
theorem iterate_stepIdx (k : ℕ) (n : ℤ) (j : ℕ) :
    (· + 1)^[j] (stepIdx k n) = stepIdx k (n + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, ← stepIdx_add_one, Nat.cast_succ, add_assoc]

/-- The word of a straight line goes once along it if it is not periodic. -/
theorem IsStraight.length_eq (h : IsStraight v (line w)) (hw : IsReducedWord w)
    (hp : ∀ i, (∀ j : ℕ, w ((· + 1)^[j] 0) = w ((· + 1)^[j] i)) → i = 0) :
    |v 0| + |v 1| = k + 1 := by
  have hv := ne_zero_of_isCoprime h.1
  have h0 := period_pos hv
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hd⟩ := h.exists_eq_smul (isLine_line hw)
    have h1 : ∑ i, stepY (w i) = l * v 0 := congrFun hd 0
    have h2 : ∑ i, stepX (w i) = l * v 1 := congrFun hd 1
    have key : ∀ d : ZMod 4, |stepY d| + |stepX d| = 1 := by decide
    have h3 : |∑ i, stepY (w i)| + |∑ i, stepX (w i)| ≤ k + 1 := by
      refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      simp [← Finset.sum_add_distrib, key]
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos hl, ← mul_add] at h3
    nlinarith
  · obtain ⟨-, m, hm⟩ := h
    have h1 : stepIdx k (|v 0| + |v 1|) = 0 := hp _ fun j => by
      have e : stepIdx k 0 = 0 := by simpa using stepIdx_val (0 : Fin (k + 1))
      rw [← e, iterate_stepIdx, iterate_stepIdx]
      refine (hm _).trans (Eq.trans ?_ (hm _).symm)
      have e' : |v 0| * (|v 0| + |v 1| + j + m) =
          |v 0| * (0 + j + m) + |v 0| * (|v 0| + |v 1|) := by ring
      rw [ray, ray, e', Int.add_mul_emod_self_right]
    have h2 : (|v 0| + |v 1|) % (k + 1) = 0 := by
      have h3 := congrArg (fun i : Fin (k + 1) => ((i : ℕ) : ℤ)) h1
      have h4 := Int.emod_nonneg (|v 0| + |v 1|) (show (k + 1 : ℤ) ≠ 0 by omega)
      simpa [stepIdx, Int.toNat_of_nonneg h4] using h3
    exact Int.le_of_dvd h0 (Int.dvd_of_emod_eq_zero h2)

/-- The curve of a straight word that is not periodic is a straight line in the plane. -/
theorem IsStraight.exists_isFreelyHomotopic (h : IsStraight v (line w)) (hw : IsReducedWord w)
    (hp : ∀ i, (∀ j : ℕ, w ((· + 1)^[j] 0) = w ((· + 1)^[j] i)) → i = 0) :
    ∃ x : ℝ × ℝ, IsFreelyHomotopic (wordCurve w) fun t => x + t • latticePoint (v 1, v 0) := by
  have hk := h.length_eq hw hp
  obtain ⟨x, hx⟩ := exists_isFreelyHomotopic_ray hk
  obtain ⟨-, m, hm⟩ := h
  refine ⟨x, isFreelyHomotopic_trans
    (isFreelyHomotopic_of_iterate_eq rfl (i := stepIdx k 0) (i' := stepIdx k m) fun j => ?_) hx⟩
  rw [iterate_stepIdx, iterate_stepIdx]
  exact (hm _).trans ((congrArg (ray v) (by ring)).trans (congrFun (line_ray hk) (m + j)).symm)

/-- Linear changes of the torus carry straight lines to straight lines. -/
theorem exists_isStraight_of_isParallel {K : ℝ × ℝ ≃ₜ ℝ × ℝ} (hK : IsTorusChange K) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (hKx : ∀ x, K x = ((a : ℝ) * x.1 + b * x.2, (c : ℝ) * x.1 + d * x.2))
    (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (hp : ∀ i, (∀ j : ℕ, w ((· + 1)^[j] 0) = w ((· + 1)^[j] i)) → i = 0)
    (h : IsParallel (wordCurve w') fun t => K (wordCurve w t)) (hs : IsStraight v (line w)) :
    ∃ v, IsStraight v (line w') := by
  obtain ⟨x, hx⟩ := hs.exists_isFreelyHomotopic hw hp
  obtain ⟨p, q, hpq⟩ := hs.1
  have h1 := h.trans (Or.inl (isFreelyHomotopic_torusChange hK hx))
  have e : ∀ t : ℝ, K (x + t • latticePoint (v 1, v 0)) =
      K x + t • latticePoint (a * v 1 + b * v 0, c * v 1 + d * v 0) := fun t => by
    rw [hKx, hKx]
    ext <;> simp [latticePoint] <;> ring
  simp only [e] at h1
  have hv : IsCoprime (c * v 1 + d * v 0) (a * v 1 + b * v 0) :=
    ⟨p * a - q * b, q * d - p * c, by linear_combination hpq + (p * v 0 + q * v 1) * hdet⟩
  rcases h1 with h1 | h1
  · exact ⟨![c * v 1 + d * v 0, a * v 1 + b * v 0], isStraight_line hv hw' h1⟩
  · refine ⟨![-(c * v 1 + d * v 0), -(a * v 1 + b * v 0)],
      isStraight_line hv.neg_neg hw' (x := K x) ?_⟩
    convert h1 using 3 with t
    simp [latticePoint]
    constructor <;> ring

end FurtherProofs.GraphManifold.Words
