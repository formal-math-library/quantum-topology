/-
Counting the passages of two words by their heights.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordCount
import Canon.Lemmas.FurtherProofs.GraphManifold.WordPassages
import Canon.Lemmas.FurtherProofs.GraphManifold.WordSlopes

/-!
# Passages at different heights

A cyclic word passes over another one in one direction at least as often as there are heights, up to
those of a period of the second word, at which its line passes over that of the second word.  This
gives a bound for steep lines.

## Main results

* `Words.card_le_signCount`: passages at different places are different.
* `Words.le_signCount`: the passages over a steep line.
-/

noncomputable section

namespace FurtherProofs.GraphManifold.Words

open BorderedFloer.CurvePairing BorderedFloer.CurveUniqueness BorderedFloer

/-- Two walks along one line differ by a translation. -/
theorem IsWalk.eq_lineY {b : ℤ → ZMod 4} {u v : ℤ → ℤ} (h : IsWalk b u v) (m : ℤ) :
    v m = lineY b m + v 0 := by
  have := congrFun (primitive_eq (f := fun n => stepY (b n)) (g := fun n => v n - v 0) (sub_self _)
    fun n => by rw [h.y_succ]; ring) m
  rw [lineY, this, sub_add_cancel]

/-- **The sides of a steep line**, and of its translates. -/
theorem IsStraight.exists_isSide {v : Fin 2 → ℤ} {b : ℤ → ZMod 4} (h : IsStraight v b)
    (hv : v 1 = 1 ∨ v 1 = -1) : ∃ (c : ℤ → ℤ) (e : ℤ), ∀ t : ℤ, ∃ u : ℤ → ℤ,
      IsSide (-v 1) (edgeSide fun k => c k + t) b u fun m => lineY b m + (e + t) := by
  obtain ⟨-, m, hm⟩ := h
  have hr : IsReducedLine b := fun n => by
    rw [hm, hm, add_right_comm]
    exact isReducedLine_ray v _
  have hw : IsWide b := fun n => by
    have := isWide_ray (v := v) (by omega) (n + m)
    simpa only [hm, add_right_comm, sub_add_eq_add_sub] using this
  rcases hv with hv | hv
  · obtain ⟨c, hc⟩ := exists_isGraph hr hw fun n => by
      rw [hm]
      rcases ray_cases v (n + m) with e | e <;> rw [e]
      · rw [hv]
        decide
      · split_ifs <;> decide
    refine ⟨c, 0, fun t => ⟨lineX b, ?_⟩⟩
    simpa [hv] using (hc.translate 0 t).isSide
  · have hwb : IsWide (backwards b) := fun n => by
      have key : ∀ d, IsLevel (d + 2) ↔ IsLevel d := by unfold IsLevel; decide
      obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := hw (-n)
      refine ⟨⟨e, ?_⟩, ⟨d, ?_⟩⟩ <;> rw [backwards, key]
      · rwa [neg_add, ← sub_eq_add_neg]
      · rwa [neg_sub, sub_eq_add_neg, add_comm]
    obtain ⟨c, hc⟩ := exists_isGraph hr.backwards hwb fun n => by
      rw [backwards, hm]
      rcases ray_cases v (-n + m) with e | e <;> rw [e]
      · rw [hv]
        decide
      · split_ifs <;> decide
    refine ⟨c, lineY (backwards b) 1, fun t => ?_⟩
    have h := (hc.translate 0 t).isSide.backwards
    rw [backwards_backwards] at h
    refine ⟨fun n => lineX (backwards b) (1 - n) - 0, ?_⟩
    convert h using 1
    · simp [hv]
    · simp
    · funext m
      have := h.isWalk.eq_lineY m
      rw [this]
      simp

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4} {r r' : ℕ}
  (hw : IsReducedWord w) (hw' : IsReducedWord w') (Φ : GL (Fin r) (ZMod 2))
  (Φ' : GL (Fin r') (ZMod 2))

/-- **Passages of one sign at different places** are different linked pairs. -/
theorem card_le_signCount {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {A ι : Type*}
    (F : Fin (k + 1) × Fin (k' + 1) → A) {f : ι → A} (hf : Function.Injective f)
    (h : ∀ i, (∃ n m T, IsPassage σ (line w) (line w') n m T ∧
        F (stepIdx k (n + 1), stepIdx k' (m + 1)) = f i) ∨
      ∃ n m T, IsPassage (-σ) (line w) (backwards (line w')) n m T ∧
        F (stepIdx k (n + 1), stepIdx k' (-m)) = f i) :
    Nat.card ι ≤ signCount hw hw' Φ Φ' σ := by
  let G : {P // IsCrossing σ w w' P} ⊕ {x // IsRun hw hw' Φ Φ' σ x} → A :=
    Sum.elim (fun P => F (P.1.1 + 1, P.1.2 + 1)) fun x =>
      F (x.1.1, if x.1.2.2 then x.1.2.1 else x.1.2.1 + 1)
  have hG : ∀ i, ∃ s, G s = f i := fun i => by
    rcases h i with ⟨n, m, T, h, e⟩ | ⟨n, m, T, h, e⟩
    · rcases T with - | T
      · refine ⟨.inl ⟨(stepIdx k n, stepIdx k' m), ?_, ?_⟩, ?_⟩
        · have := h.start
          rwa [line, line, line, stepIdx_add_one] at this
        · have := h.finish
          rwa [Nat.cast_zero, add_zero, add_zero, line, line, line, stepIdx_add_one,
            stepIdx_add_one] at this
        · rwa [stepIdx_add_one, stepIdx_add_one] at e
      · exact ⟨.inr ⟨_, (isRun_true_iff hw hw' Φ Φ' hσ n m).2 ⟨T, h⟩⟩, e⟩
    · have e1 : stepIdx k' (-m - 1) + 1 = stepIdx k' (-m) := by
        rw [← stepIdx_add_one, sub_add_cancel]
      rcases T with - | T
      · refine ⟨.inl ⟨(stepIdx k n, stepIdx k' (-m - 1)), ?_, ?_⟩, ?_⟩
        · have := h.finish
          rw [Nat.cast_zero, add_zero, add_zero, line, line, stepIdx_add_one, backwards,
            show -(m + 1) = -m - 1 by ring] at this
          exact this
        · have := h.start
          rw [line, line, stepIdx_add_one, backwards, add_two_add_two, neg_neg] at this
          show turn (w (stepIdx k n) + 2) (w (stepIdx k n + 1)) (w' (stepIdx k' (-m - 1) + 1)) = σ
          rw [e1]
          exact this
        · show F (stepIdx k n + 1, stepIdx k' (-m - 1) + 1) = f i
          rwa [e1, ← stepIdx_add_one]
      · refine ⟨.inr ⟨_, (isRun_false_iff hw hw' Φ Φ' hσ n m).2 ⟨T, h⟩⟩, ?_⟩
        show F (stepIdx k (n + 1), stepIdx k' (-m - 1) + 1) = f i
        rwa [e1]
  choose s hs using hG
  rw [signCount, ← Nat.card_sum]
  exact Nat.card_le_card_of_injective s fun i j hij => hf (by rw [← hs, hij, hs])

/-- The heights of the places of a cyclic word, up to the height of a period. -/
theorem lineY_stepIdx {w : Fin (k + 1) → ZMod 4} {q : ℕ} (h : (q : ℤ) ∣ lineY (line w) (k + 1))
    (n : ℤ) : (lineY (line w) ((stepIdx k n : ℕ) : ℤ) : ZMod q) = lineY (line w) n := by
  have hp : Function.Periodic (line w) (k + 1 : ℤ) := fun n => congrArg w (stepIdx_add_period n)
  have h1 : ((stepIdx k n : ℕ) : ℤ) = n % (k + 1) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h2 : n = n % (k + 1) + n / (k + 1) * (k + 1) := by
    have := Int.emod_add_mul_ediv n (k + 1)
    linarith
  rw [h1]
  conv_rhs => rw [h2, lineY_add_mul_period hp]
  obtain ⟨c, hc⟩ := h
  rw [hc]
  push_cast
  simp

/-- **Steep lines.**  A line that comes back to the same height in each period and somewhere goes up
or down by `s + 1` in one column passes `s` times over a steep line, in the same direction. -/
theorem le_signCount {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) (hy : lineY (line w) (k + 1) = 0) {s : ℕ}
    (hs : (0, ρ * (s + 1)) ∈ shifts (line w)) {v : Fin 2 → ℤ} (h : IsStraight v (line w'))
    (hv : v 1 = 1 ∨ v 1 = -1) (hsv : s ≤ |v 0|) :
    s ≤ signCount hw hw' Φ Φ' (ρ * v 1) := by
  have hp : Function.Periodic (line w) (k + 1 : ℤ) := fun n => congrArg w (stepIdx_add_period n)
  have hp' : Function.Periodic (line w') (k' + 1 : ℤ) :=
    fun n => congrArg w' (stepIdx_add_period n)
  have hr : IsReducedLine (line w) := fun n => by
    rw [line, line, stepIdx_add_one]
    exact hw _
  have hr' : IsReducedLine (line w') := fun n => by
    rw [line, line, stepIdx_add_one]
    exact hw' _
  obtain ⟨z, hz, e⟩ := h.exists_eq_smul (d := ![lineY (line w') (k' + 1), lineX (line w') (k' + 1)])
    ⟨hr', k' + 1, by positivity, hp', rfl, rfl⟩
  have hdvd : ((v 0).natAbs : ℤ) ∣ lineY (line w') (k' + 1) := by
    rw [Int.natAbs_dvd]
    exact ⟨z, by simpa [mul_comm] using congrFun e 0⟩
  obtain ⟨c, e₀, hside⟩ := h.exists_isSide hv
  obtain ⟨n, n', hn, h1, h2, hs⟩ := hs
  obtain ⟨h3, h4⟩ := Prod.mk.inj hs
  have hσ : ρ * v 1 = 1 ∨ ρ * v 1 = -1 := by
    rcases hρ with rfl | rfl <;> rcases hv with hv | hv <;> rw [hv] <;> decide
  have hκσ : -v 1 * (ρ * v 1) = -ρ := by
    rcases hv with hv | hv <;> rw [hv] <;> ring
  have hedge : ∀ c x y f, edgeSide c x y f = 1 ∨ edgeSide c x y f = -1 ∨ edgeSide c x y f = 0 :=
    fun c x y f => by
      unfold edgeSide
      split_ifs <;> simp
  rw [← Nat.card_fin s]
  refine card_le_signCount hw hw' Φ Φ' hσ
    (fun P => ((lineY (line w) ((P.1 : ℕ) : ℤ) : ZMod (v 0).natAbs) -
      lineY (line w') ((P.2 : ℕ) : ℤ)))
    (f := fun i : Fin s => ((e₀ + (lineY (line w) n + ρ * (i + 1) - c (column (line w) n)) : ℤ) :
      ZMod (v 0).natAbs)) (fun i j hij => ?_) fun i => ?_
  · have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hij
    have h6 := i.2
    have h7 := j.2
    have h8 := Int.eq_zero_of_abs_lt_dvd h5 (by
      rw [Int.natCast_natAbs]
      refine lt_of_lt_of_le ?_ hsv
      rw [abs_lt]
      rcases hρ with rfl | rfl <;> constructor <;> omega)
    apply Fin.ext
    rcases hρ with rfl | rfl <;> omega
  · obtain ⟨u, hS⟩ := hside (lineY (line w) n + ρ * (i + 1) - c (column (line w) n))
    have hi := i.2
    have key := hS.exists_isPassage hσ (by omega) (hedge _) (isWalk_line (line w)) hr hr' hn
      (by
        rw [edgeSide_of_isLevel (isWalk_line _) h1, hκσ, ← column]
        rcases hρ with rfl | rfl <;> split_ifs <;> omega)
      (by
        rw [edgeSide_of_isLevel (isWalk_line _) h2, hκσ, ← column,
          show column (line w) n' = column (line w) n by omega]
        rcases hρ with rfl | rfl <;> split_ifs <;> omega)
    refine key.imp (fun ⟨n, m, T, h5, h6⟩ => ⟨n, m, T, h5, ?_⟩) fun ⟨n, m, T, h5, h6⟩ =>
      ⟨n, m, T, h5, ?_⟩
    · rw [lineY_stepIdx (hy ▸ dvd_zero _), lineY_stepIdx hdvd, h6]
      push_cast
      ring
    · rw [lineY_stepIdx (hy ▸ dvd_zero _), lineY_stepIdx hdvd, h6]
      push_cast
      ring

end FurtherProofs.GraphManifold.Words
