/-
An integrable majorant for the words of chords between a knot and its push-offs.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Guard
import Canon.Lemmas.Analysis.GuardedProduct

/-!
# A majorant for words of chords between a knot and its push-offs

The forms of the chords between a Morse knot and its push-offs are bounded, uniformly in the
push-off, by the weights of the two edges and, for the two edges at a critical point, by the inverse
distance to the critical level.  The last bound is not integrable, but a chord near a critical point
has a guard, unless the chord diagram has an isolated chord.  There are finitely many ways to choose
guards for the chords of a word, and for each of them the product of the bounds is integrable.

## Main results

* `Kontsevich.Pushoff.exists_majorant`: an integrable majorant for the products of the forms of a
  word at the heights at which every chord near a critical point has a guard.
-/

open MeasureTheory Set PowerSingularity

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance Invariance.Picture

variable {m : ℕ} {M : Picture}

/-- The edge of the foot `p` of a word of pairs of edges: `p` names a letter and one of its two
edges. -/
def foot (w : Fin m → Fin M.c × Fin M.c) (p : Fin m × Bool) : Fin M.c :=
  bif p.2 then (w p.1).2 else (w p.1).1

/-- A foot of a word is at a critical point if the other edge of its letter is the next edge. -/
def IsTipFoot (w : Fin m → Fin M.c × Fin M.c) (p : Fin m × Bool) : Prop :=
  foot w (p.1, !p.2) = finRotate M.c (foot w p)

/-- The letter of a foot at a critical point consists of the two edges there. -/
theorem IsTipFoot.isTip {w : Fin m → Fin M.c × Fin M.c} {p : Fin m × Bool} (h : IsTipFoot w p) :
    IsTip M (foot w p) (w p.1) := by
  obtain ⟨j, b⟩ := p
  cases b
  · exact Or.inl (Prod.ext rfl h)
  · exact Or.inr (Prod.ext h rfl)

/-- A majorant for the products of the forms of a word with given guards `g` for a set `Q` of feet
at critical points. -/
theorem exists_majorant_of_guards (hM : M.IsMorseLike) {C : ℝ} (hC : 0 ≤ C)
    (w : Fin m → Fin M.c × Fin M.c) (Q : Fin m × Bool → Prop) [DecidablePred Q]
    (g : Fin m × Bool → Fin m) (hQ : ∀ p, Q p → IsTipFoot w p)
    (hg : ∀ p, Q p → (if M.up (foot w p) then g p < p.1 else p.1 < g p) ∧
      Touches M (foot w p) (w (g p)) ∧ ¬ IsTip M (foot w p) (w (g p))) :
    ∃ Φ : (Fin m → ℝ) → ℝ, IntegrableOn Φ {τ : Fin m → ℝ | StrictAnti τ} ∧ (∀ τ, 0 ≤ Φ τ) ∧
      ∀ τ : Fin m → ℝ, (∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) →
        ∀ f : Fin m → ℝ, (∀ j, 0 ≤ f j) →
          (∀ j, f j ≤ C * (M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j)) +
            (if Q (j, false) then C / |τ j - M.tipLevel (w j).1| else 0) +
            (if Q (j, true) then C / |τ j - M.tipLevel (w j).2| else 0)) →
          ∏ j, f j ≤ Φ τ := by
  classical
  -- a bounded interval with all heights
  have hlo : ∀ e, -(∑ e, |M.lo e|) - 1 < M.lo e := fun e => by
    have h1 := Finset.single_le_sum (f := fun e => |M.lo e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ e)
    have h2 := neg_abs_le (M.lo e)
    linarith
  have hhi : ∀ e, M.hi e < ∑ e, |M.hi e| + 1 := fun e => by
    have h1 := Finset.single_le_sum (f := fun e => |M.hi e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ e)
    have h2 := le_abs_self (M.hi e)
    linarith
  set J : Fin m → Set ℝ := fun i => {t | M.Alive (w i).1 t ∧ M.Alive (w i).2 t} with hJ
  set pts : Fin m → Fin 4 → ℝ := fun i =>
    ![M.lo (w i).1, M.hi (w i).1, M.lo (w i).2, M.hi (w i).2] with hpts
  set lev : {p : Fin m × Bool // Q p} → ℝ := fun p => M.tipLevel (foot w p.1) with hlev
  set letter : {p : Fin m × Bool // Q p} → Fin m := fun p => p.1.1 with hletter
  refine ⟨fun τ => ∏ i, poleBound C (J i) (pts i) lev letter i (τ i), ?_, fun τ =>
    Finset.prod_nonneg fun i _ => poleBound_nonneg hC _ _ _ _ _ _, fun τ hal f hf0 hf => ?_⟩
  · refine integrableOn_prod_poleBound (A := -(∑ e, |M.lo e|) - 1) (B := ∑ e, |M.hi e| + 1)
      (fun i => (M.isOpen_alive _ _).measurableSet)
      (fun i t ht => ⟨(hlo _).trans ht.1.1, ht.1.2.trans (hhi _)⟩) pts
      letter (fun p => g p.1) lev hC (measurableSet_strictAnti m) ?_ ?_
    · intro p τ hτ hal
      obtain ⟨hij, hfoot, -⟩ := hg p.1 p.2
      obtain ⟨g', hg1, hgal⟩ : ∃ g', (g' = foot w p.1 ∨ g' = finRotate M.c (foot w p.1)) ∧
          M.Alive g' (τ (g p.1)) := by
        rcases hfoot with h1 | h1 | h1 | h1
        · exact ⟨_, Or.inl h1, (hal (g p.1)).1⟩
        · exact ⟨_, Or.inl h1, (hal (g p.1)).2⟩
        · exact ⟨_, Or.inr h1, (hal (g p.1)).1⟩
        · exact ⟨_, Or.inr h1, (hal (g p.1)).2⟩
      exact hM.abs_sub_tipLevel_le_of_guard hτ hij hg1 hgal
    · intro p q hq
      obtain ⟨-, hfoot, hnot⟩ := hg p.1 p.2
      have hq' := (hQ q.1 q.2).isTip
      rw [show q.1.1 = g p.1 from hq] at hq'
      exact (hM.tipLevel_ne_of_foot hq' hfoot hnot).symm
  · refine Finset.prod_le_prod (fun j _ => hf0 j) fun j _ => (hf j).trans ?_
    unfold poleBound
    rw [indicator_of_mem (show τ j ∈ J j from hal j)]
    -- the poles of the letter
    have hnn : ∀ p ∈ Finset.univ.filter fun p : {p : Fin m × Bool // Q p} => letter p = j,
        0 ≤ C / |τ j - lev p| := fun p _ => div_nonneg hC (abs_nonneg _)
    have hin : ∀ (b : Bool) (hb : Q (j, b)), (⟨(j, b), hb⟩ : {p : Fin m × Bool // Q p}) ∈
        Finset.univ.filter fun p : {p : Fin m × Bool // Q p} => letter p = j := fun b hb =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hpole : (if Q (j, false) then C / |τ j - M.tipLevel (w j).1| else 0) +
        (if Q (j, true) then C / |τ j - M.tipLevel (w j).2| else 0) ≤
        ∑ p with letter p = j, C / |τ j - lev p| := by
      by_cases hf : Q (j, false) <;> by_cases ht : Q (j, true)
      · rw [if_pos hf, if_pos ht]
        exact Finset.add_le_sum hnn (hin false hf) (hin true ht)
          (fun h => by simpa using congrArg (fun p => p.1.2) h)
      · rw [if_pos hf, if_neg ht, add_zero]
        exact Finset.single_le_sum hnn (hin false hf)
      · rw [if_neg hf, if_pos ht, zero_add]
        exact Finset.single_le_sum hnn (hin true ht)
      · rw [if_neg hf, if_neg ht, add_zero]
        exact Finset.sum_nonneg hnn
    have hsum : ∑ k, |τ j - pts j k| ^ (-(1 / 2) : ℝ) =
        M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j) := by
      rw [edgeWeight_eq_rpow (hal j).1, edgeWeight_eq_rpow (hal j).2, Fin.sum_univ_four]
      simp only [hpts, Matrix.cons_val]
      ring
    rw [hsum]
    linarith

/-- The weight of an edge is bounded from below. -/
theorem one_le_mul_edgeWeight {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    1 ≤ (∑ e, √(M.hi e - M.lo e)) * M.edgeWeight e t := by
  have h1 : 0 < t - M.lo e := sub_pos.2 ht.1
  have h2 : √(M.hi e - M.lo e) ≤ ∑ e, √(M.hi e - M.lo e) :=
    Finset.single_le_sum (f := fun e => √(M.hi e - M.lo e)) (fun e _ => Real.sqrt_nonneg _)
      (Finset.mem_univ e)
  have h3 : (√(t - M.lo e))⁻¹ ≤ M.edgeWeight e t :=
    le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))
  have h4 : 1 ≤ √(M.hi e - M.lo e) * (√(t - M.lo e))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.2 h1)]
    exact Real.sqrt_le_sqrt (by linarith [ht.2])
  exact h4.trans (mul_le_mul h2 h3 (inv_nonneg.2 (Real.sqrt_nonneg _))
    ((Real.sqrt_nonneg _).trans h2))

/-- **A majorant for words with guards near the critical points.**  In the picture of a Morse knot
the products of numbers `f j` with the bounds of the forms of the letters of a word are bounded by
an integrable function of the heights, at those heights at which every letter of the two edges at a
critical point has a guard or lies at the distance at least `δ` from the critical level. -/
theorem exists_majorant (hM : M.IsMorseLike) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (w : Fin m → Fin M.c × Fin M.c) :
    ∃ Φ : (Fin m → ℝ) → ℝ, IntegrableOn Φ {τ : Fin m → ℝ | StrictAnti τ} ∧ (∀ τ, 0 ≤ Φ τ) ∧
      ∀ τ : Fin m → ℝ, (∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) →
        (∀ (e : Fin M.c) (j : Fin m), IsTip M e (w j) → |τ j - M.tipLevel e| < δ →
          ∃ i, (if M.up e then i < j else j < i) ∧ Touches M e (w i) ∧ ¬ IsTip M e (w i)) →
        ∀ f : Fin m → ℝ, (∀ j, 0 ≤ f j) →
          (∀ j, f j ≤ C * (M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j)) +
            (if (w j).2 = finRotate M.c (w j).1 then C / |τ j - M.tipLevel (w j).1| else 0) +
            (if (w j).1 = finRotate M.c (w j).2 then C / |τ j - M.tipLevel (w j).2| else 0)) →
          ∏ j, f j ≤ Φ τ := by
  classical
  have hw : ∀ (e : Fin M.c) (t : ℝ), 0 ≤ M.edgeWeight e t := fun e t =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  set R : ℝ := ∑ e, √(M.hi e - M.lo e) with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun e _ => Real.sqrt_nonneg _
  set C' : ℝ := C + 2 * (C / δ) * R with hC'
  have hCδ : 0 ≤ C / δ := div_nonneg hC hδ.le
  have hCC' : C ≤ C' := le_add_of_nonneg_right (mul_nonneg (by linarith) hR0)
  have hC'0 : 0 ≤ C' := hC.trans hCC'
  -- one majorant for each choice of guards
  have hex : ∀ i : (Fin m × Bool → Bool) × (Fin m × Bool → Fin m), ∃ Φ : (Fin m → ℝ) → ℝ,
      IntegrableOn Φ {τ : Fin m → ℝ | StrictAnti τ} ∧ (∀ τ, 0 ≤ Φ τ) ∧
      ((∀ p, i.1 p = true → IsTipFoot w p) →
        (∀ p, i.1 p = true → (if M.up (foot w p) then i.2 p < p.1 else p.1 < i.2 p) ∧
          Touches M (foot w p) (w (i.2 p)) ∧ ¬ IsTip M (foot w p) (w (i.2 p))) →
        ∀ τ : Fin m → ℝ, (∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) →
          ∀ f : Fin m → ℝ, (∀ j, 0 ≤ f j) →
            (∀ j, f j ≤ C' * (M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j)) +
              (if i.1 (j, false) = true then C' / |τ j - M.tipLevel (w j).1| else 0) +
              (if i.1 (j, true) = true then C' / |τ j - M.tipLevel (w j).2| else 0)) →
            ∏ j, f j ≤ Φ τ) := by
    intro i
    by_cases hi : (∀ p, i.1 p = true → IsTipFoot w p) ∧
        ∀ p, i.1 p = true → (if M.up (foot w p) then i.2 p < p.1 else p.1 < i.2 p) ∧
          Touches M (foot w p) (w (i.2 p)) ∧ ¬ IsTip M (foot w p) (w (i.2 p))
    · obtain ⟨Φ, h1, h2, h3⟩ := exists_majorant_of_guards hM hC'0 w (fun p => i.1 p = true) i.2
        hi.1 hi.2
      exact ⟨Φ, h1, h2, fun _ _ => h3⟩
    · exact ⟨fun _ => 0, integrableOn_zero, fun _ => le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Φ hΦ1 hΦ2 hΦ3 using hex
  refine ⟨fun τ => ∑ i, Φ i τ, integrable_finsetSum _ fun i _ => hΦ1 i,
    fun τ => Finset.sum_nonneg fun i _ => hΦ2 i τ, fun τ hal hguard f hf0 hf => ?_⟩
  -- the guards at the heights `τ`
  set Q : Fin m × Bool → Bool := fun p =>
    decide (IsTipFoot w p ∧ |τ p.1 - M.tipLevel (foot w p)| < δ) with hQ
  have hQ' : ∀ p, Q p = true ↔ IsTipFoot w p ∧ |τ p.1 - M.tipLevel (foot w p)| < δ := fun p => by
    rw [hQ, decide_eq_true_iff]
  have hg : ∀ p : Fin m × Bool, ∃ i : Fin m, Q p = true →
      (if M.up (foot w p) then i < p.1 else p.1 < i) ∧ Touches M (foot w p) (w i) ∧
        ¬ IsTip M (foot w p) (w i) := by
    intro p
    by_cases hp : Q p = true
    · obtain ⟨i, hi⟩ := hguard (foot w p) p.1 ((hQ' p).1 hp).1.isTip ((hQ' p).1 hp).2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨p.1, fun h => absurd h hp⟩
  choose g hg using hg
  refine (hΦ3 (Q, g) (fun p hp => ((hQ' p).1 hp).1) hg τ hal f hf0 fun j => ?_).trans
    (Finset.single_le_sum (f := fun i => Φ i τ) (fun i _ => hΦ2 i τ) (Finset.mem_univ (Q, g)))
  -- a foot at a critical point has a guard or is far from the critical level
  have hslot : ∀ b : Bool,
      (if foot w (j, !b) = finRotate M.c (foot w (j, b)) then
        C / |τ j - M.tipLevel (foot w (j, b))| else 0) ≤
      (if Q (j, b) = true then C' / |τ j - M.tipLevel (foot w (j, b))| else 0) + C / δ := by
    intro b
    by_cases hT : foot w (j, !b) = finRotate M.c (foot w (j, b))
    · rw [if_pos hT]
      by_cases hn : |τ j - M.tipLevel (foot w (j, b))| < δ
      · rw [if_pos ((hQ' (j, b)).2 ⟨hT, hn⟩)]
        have h1 := div_le_div_of_nonneg_right hCC' (abs_nonneg (τ j - M.tipLevel (foot w (j, b))))
        linarith
      · rw [if_neg fun h => hn ((hQ' (j, b)).1 h).2, zero_add]
        exact div_le_div_of_nonneg_left hC hδ (not_lt.1 hn)
    · rw [if_neg hT, if_neg fun h => hT ((hQ' (j, b)).1 h).1, zero_add]
      exact hCδ
  have h0 := hslot false
  have h1 := hslot true
  change (if (w j).2 = finRotate M.c (w j).1 then C / |τ j - M.tipLevel (w j).1| else 0) ≤
    (if Q (j, false) = true then C' / |τ j - M.tipLevel (w j).1| else 0) + C / δ at h0
  change (if (w j).1 = finRotate M.c (w j).2 then C / |τ j - M.tipLevel (w j).2| else 0) ≤
    (if Q (j, true) = true then C' / |τ j - M.tipLevel (w j).2| else 0) + C / δ at h1
  have h2 := one_le_mul_edgeWeight (hal j).1
  have h3 : 2 * (C / δ) ≤ 2 * (C / δ) * R * M.edgeWeight (w j).1 (τ j) := by
    have h := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * (C / δ))
    rwa [mul_one, ← mul_assoc] at h
  have h4 : 0 ≤ 2 * (C / δ) * R * M.edgeWeight (w j).2 (τ j) :=
    mul_nonneg (mul_nonneg (by linarith) hR0) (hw _ _)
  have h5 := hf j
  have h6 : C' * (M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j)) =
      C * (M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j)) +
        2 * (C / δ) * R * M.edgeWeight (w j).1 (τ j) +
        2 * (C / δ) * R * M.edgeWeight (w j).2 (τ j) := by
    rw [hC']
    ring
  change f j ≤ C' * (M.edgeWeight (w j).1 (τ j) + M.edgeWeight (w j).2 (τ j)) +
    (if Q (j, false) = true then C' / |τ j - M.tipLevel (w j).1| else 0) +
    (if Q (j, true) = true then C' / |τ j - M.tipLevel (w j).2| else 0)
  rw [h6]
  linarith

end Pushoff

end Kontsevich

end
