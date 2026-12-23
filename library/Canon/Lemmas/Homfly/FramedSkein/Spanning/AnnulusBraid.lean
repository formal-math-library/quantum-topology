/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.FramedSkein.Spanning.AnnulusKnot
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps

/-!
# The closed braid `σ₁ ⋯ σ_(k-1)` is a standard closed curve of the annulus

In the meridian disc the closed braid of `σ₁ ⋯ σ_(k-1)` goes once along the lower half of a flat
loop during its first turn around the annulus and comes back along the upper half during the
others, so it is isotopic to the standard closed curve which winds `k` times.

## Main results

* `Braid.monotone_re_strand_ascending`: the strands of the ascending word.
* `Homfly.FramedAnnulus.exists_windingCore_of_closure`: the positive winding numbers.
* `Homfly.FramedAnnulus.exists_windingCore_of_closureReversed`: the negative winding numbers.
-/

open Set Function Skein Real
open scoped Manifold ContDiff

noncomputable section

namespace Braid

variable {n : ℕ}

/-- The word of the letters `p, p + 1, …, p + q - 1`, all with positive exponent, in front of the
rest. -/
theorem ofFn_ascending_succ {p q : ℕ} (h : p + (q + 1) ≤ n - 1) :
    (List.ofFn fun i : Fin (q + 1) =>
        ((⟨p + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true)) =
      ((⟨p, by omega⟩ : Fin (n - 1)), true) :: List.ofFn fun i : Fin q =>
        ((⟨p + 1 + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true) := by
  rw [List.ofFn_succ]
  refine congrArg₂ List.cons (by simp) (congrArg List.ofFn (funext fun i => ?_))
  simp only [Fin.val_succ, Prod.mk.injEq, Fin.mk.injEq, and_true]
  omega

/-- The permutation of the strands of the ascending word: the strand at its start goes to its
end and the strands which it passes move one point down. -/
theorem strandPerm_ascending_val {p q : ℕ} (h : p + q ≤ n - 1) (x : Fin n) :
    (strandPerm (List.ofFn fun i : Fin q =>
        ((⟨p + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true)) x).val =
      if x.val = p then p + q else if p < x.val ∧ x.val ≤ p + q then x.val - 1 else x.val := by
  induction q generalizing p x with
  | zero =>
    rw [List.ofFn_zero, strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ q ih =>
    have hv := adjSwap_val (⟨p, by omega⟩ : Fin (n - 1)) x
    simp only at hv
    rw [ofFn_ascending_succ h, strandPerm_cons, Equiv.Perm.mul_apply, ih (by omega), hv]
    split_ifs <;> omega

/-- The first coordinates of the two points which turn in a letter are monotone. -/
theorem monotone_cos_smoothTransition :
    Antitone fun s => Real.cos (π * Real.smoothTransition s) := fun _ _ hs =>
  Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _))
    (mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _))
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hs) Real.pi_pos.le)

/-- In the ascending word the strand which starts at its start moves up on one side, every other
strand moves down on the other side. -/
theorem monotone_re_strand_ascending {p q : ℕ} (h : p + q ≤ n - 1) (x : Fin n) :
    (x.val = p →
      Monotone (fun s => (strand (List.ofFn fun i : Fin q =>
        ((⟨p + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true)) x s).re) ∧
      ∀ s, 0 ≤ (strand (List.ofFn fun i : Fin q =>
        ((⟨p + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true)) x s).im) ∧
    (x.val ≠ p →
      Antitone (fun s => (strand (List.ofFn fun i : Fin q =>
        ((⟨p + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true)) x s).re) ∧
      ∀ s, (strand (List.ofFn fun i : Fin q =>
        ((⟨p + i.val, by have := i.isLt; omega⟩ : Fin (n - 1)), true)) x s).im ≤ 0) := by
  induction q generalizing p x with
  | zero =>
    simp only [List.ofFn_zero, strand_nil, Complex.natCast_re, Complex.natCast_im]
    exact ⟨fun _ => ⟨monotone_const, fun _ => le_rfl⟩, fun _ => ⟨antitone_const, fun _ => le_rfl⟩⟩
  | succ q ih =>
    rw [ofFn_ascending_succ h]
    set a : Fin (n - 1) × Bool := (⟨p, by omega⟩, true) with ha
    have hsub : Monotone fun s : ℝ => s - 1 := fun s s' hs => by simpa using hs
    have hv := adjSwap_val a.1 x
    obtain ⟨ih₁, ih₂⟩ := ih (p := p + 1) (by omega) (BraidGroup.adjSwap n a.1 x)
    simp only [strand_cons_eq_add, Complex.add_re, Complex.sub_re, Complex.natCast_re,
      Complex.add_im, Complex.sub_im, Complex.natCast_im, sub_zero]
    constructor
    · intro hx
      obtain ⟨hm, hi⟩ := ih₁ (by rw [hv, if_pos hx])
      refine ⟨Monotone.add ?_ ((hm.comp hsub).add_const _), fun s => add_nonneg ?_ (hi _)⟩
      · simp only [halfTurn_left_re_eq a hx]
        intro s s' hs
        have := monotone_cos_smoothTransition hs
        linarith
      · rw [halfTurn_left_im a hx, cond_true]
        linarith [crossBump_nonneg s]
    · intro hx
      have hx' : x.val ≠ a.1.val := hx
      obtain ⟨hm, hi⟩ := ih₂ (by
        rw [hv, if_neg hx']
        simp only [ha]
        split_ifs <;> omega)
      by_cases hx1 : x.val = a.1.val + 1
      · refine ⟨Antitone.add ?_ ((hm.comp_monotone hsub).add_const _),
          fun s => add_nonpos ?_ (hi _)⟩
        · simp only [halfTurn_right_re_eq a hx1]
          intro s s' hs
          have := monotone_cos_smoothTransition hs
          linarith
        · rw [halfTurn_right_im a hx1, cond_true]
          linarith [crossBump_nonneg s]
      · refine ⟨Antitone.add ?_ ((hm.comp_monotone hsub).add_const _),
          fun s => add_nonpos ?_ (hi _)⟩
        · simp only [halfTurn_other_re a hx' hx1]
          exact antitone_const
        · rw [halfTurn_other_im a hx' hx1]

/-- The word `σ₁ ⋯ σ_m` on `m + 1` strands. -/
def ascendingWord (m : ℕ) : List (Fin (m + 1 - 1) × Bool) :=
  List.ofFn fun l => (l, true)

/-- The word `σ₁ ⋯ σ_m` starts at the letter `0`. -/
theorem ascendingWord_eq (m : ℕ) :
    ascendingWord m = List.ofFn fun i : Fin (m + 1 - 1) =>
      ((⟨0 + i.val, by have := i.isLt; omega⟩ : Fin (m + 1 - 1)), true) := by
  simp [ascendingWord]

/-- The permutation of the strands of the ascending word on all `m + 1` points. -/
theorem strandPerm_ascendingWord_val (m : ℕ) (x : Fin (m + 1)) :
    (strandPerm (ascendingWord m) x).val = if x.val = 0 then m else x.val - 1 := by
  have hx := x.isLt
  rw [ascendingWord_eq, strandPerm_ascending_val (n := m + 1) (by omega) x]
  split_ifs <;> omega

end Braid

namespace Homfly.FramedAnnulus

open Braid Braid.ClosedBraid
open Skein.Lens (solidCover solidCover_apply)

variable {R : Type*} [CommRing R] {a z δ : R}
  {S : Submodule R (FramedSkeinAlgebra Skein.annulusOrientation a z δ)}

/-- The closed braid of the ascending word has one component, which starts in the slot `0`. -/
theorem cycle_ascending (m : ℕ) :
    numCycles (strandPerm (ascendingWord m)) = 1 ∧
      (∀ c, cycleMin (strandPerm (ascendingWord m)) c = 0) ∧
      (∀ i, 1 ≤ i → i ≤ m + 1 →
        ((strandPerm (ascendingWord m) ^ i) 0).val = m + 1 - i) ∧
      minimalPeriod (strandPerm (ascendingWord m)) 0 = m + 1 := by
  set ρ := strandPerm (ascendingWord m)
  have hpow : ∀ i, 1 ≤ i → i ≤ m + 1 → ((ρ ^ i) 0).val = m + 1 - i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [pow_one, strandPerm_ascendingWord_val]; simp
    | succ i hi ih =>
      intro hle
      rw [pow_succ', Equiv.Perm.mul_apply, strandPerm_ascendingWord_val, ih (by omega)]
      split_ifs <;> omega
  have hsame : ∀ x, ρ.SameCycle 0 x := by
    intro x
    by_cases hx : x.val = 0
    · rw [show x = 0 from Fin.ext hx]
    · refine ⟨(m + 1 - x.val : ℕ), ?_⟩
      rw [zpow_natCast]
      exact Fin.ext (by rw [hpow _ (by omega) (by omega)]; omega)
  have hmins : cycleMins ρ = {0} := by
    ext x
    simp only [cycleMins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => le_antisymm (hx 0 (hsame x).symm) (Fin.zero_le _),
      fun hx j _ => hx ▸ Fin.zero_le _⟩
  refine ⟨by rw [numCycles, hmins, Finset.card_singleton], fun c => ?_, hpow, ?_⟩
  · exact Finset.mem_singleton.1 (hmins ▸ (show cycleMin ρ c ∈ cycleMins ρ from
      Finset.orderEmbOfFin_mem _ _ _))
  · refine le_antisymm (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos m) ?_) (le_of_not_gt fun hlt =>
        ?_)
    · show (⇑ρ)^[m + 1] 0 = 0
      rw [← Equiv.Perm.coe_pow]
      exact Fin.ext (by rw [hpow _ (by omega) le_rfl]; simp)
    · have hpos : 0 < minimalPeriod ρ 0 := ClosedBraidBand.minimalPeriod_pos (ascendingWord m) 0
      have h1 := hpow (minimalPeriod ρ 0) hpos hlt.le
      rw [Equiv.Perm.coe_pow, iterate_minimalPeriod] at h1
      simp only [Fin.val_zero] at h1
      omega

/-- The place in the meridian disc of the point of parameter `t` of the closed braid. -/
def ascPlace (m : ℕ) (t : ℝ) : ℝ × ℝ :=
  (-(strandPos (ascendingWord m) 0 (2 * π * (m + 1 : ℕ) * t)).1,
    (strandPos (ascendingWord m) 0 (2 * π * (m + 1 : ℕ) * t)).2)

/-- The centre line of the closed braid of the ascending word. -/
theorem braidBands_ascending (m : ℕ) (c : Fin (numCycles (strandPerm (ascendingWord m)))) (t : ℝ) :
    braidBands (ascendingWord m) c (t, 0) =
      solidCover (2 * π) !₂[(m + 1 : ℕ) * t, (ascPlace m t).1, (ascPlace m t).2] := by
  obtain ⟨-, hmin, -, hper⟩ := cycle_ascending m
  rw [braidBands, hmin]
  simp [ClosedBraidBand.band, ClosedBraidBand.angle, hper, solidCover_apply, ascPlace, mul_assoc]

/-- The place on the closed turn `q`. -/
theorem ascPlace_eq (m : ℕ) {q : ℕ} {t : ℝ} (h₁ : (q : ℝ) ≤ (m + 1 : ℕ) * t)
    (h₂ : ((m + 1 : ℕ) : ℝ) * t ≤ q + 1) :
    ascPlace m t =
      ((strand (ascendingWord m) ((strandPerm (ascendingWord m) ^ q) 0)
          ((ascendingWord m).length * ((m + 1 : ℕ) * t - q))).re - (m + 1 : ℕ),
        -(strand (ascendingWord m) ((strandPerm (ascendingWord m) ^ q) 0)
          ((ascendingWord m).length * ((m + 1 : ℕ) * t - q))).im) := by
  set w := ascendingWord m
  have harg : 2 * π * (m + 1 : ℕ) * t / (2 * π) = (m + 1 : ℕ) * t := by
    field_simp
  simp only [ascPlace, strandPos, harg, pagePos, neg_sub, sub_left_inj, Prod.mk.injEq]
  rcases h₂.eq_or_lt with he | hlt
  · rw [he, add_sub_cancel_left, mul_one, strand_length,
      show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring, Int.floor_natCast,
          Int.fract_natCast,
      mul_zero, strand_zero, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
    exact ⟨rfl, rfl⟩
  · have hfl : ⌊((m + 1 : ℕ) : ℝ) * t⌋ = (q : ℤ) :=
      Int.floor_eq_iff.2 ⟨by exact_mod_cast h₁, by exact_mod_cast hlt⟩
    rw [Int.fract, hfl, zpow_natCast, Int.cast_natCast]
    exact ⟨rfl, rfl⟩

/-- The place is smooth. -/
theorem contDiff_ascPlace (m : ℕ) : ContDiff ℝ ∞ (ascPlace m) := by
  have h := (contDiff_strandPos (ascendingWord m) 0).comp
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => 2 * π * (m + 1 : ℕ) * t)
  exact h.fst.neg.prodMk h.snd

/-- The place has period one. -/
theorem periodic_ascPlace (m : ℕ) : Periodic (ascPlace m) 1 := fun t => by
  obtain ⟨-, -, -, hper⟩ := cycle_ascending m
  have h := ClosedBraidBand.strandPos_add_turns (ascendingWord m) 0 (2 * π * (m + 1 : ℕ) * t) (m +
      1 : ℕ)
  have h' := ClosedBraidBand.pow_minimalPeriod (ascendingWord m) 0
  rw [hper] at h'
  rw [h', Int.cast_natCast] at h
  simp only [ascPlace, show 2 * π * (m + 1 : ℕ) * (t + 1) =
    2 * π * (m + 1 : ℕ) * t + (m + 1 : ℕ) * (2 * π) by ring, h]

/-- During the first turn the place moves to the right, below. -/
theorem ascPlace_lower (m : ℕ) :
    MonotoneOn (fun t => (ascPlace m t).1) (Icc 0 (1 / (m + 1 : ℕ) : ℝ)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / (m + 1 : ℕ) : ℝ), (ascPlace m t).2 ≤ 0 := by
  have hK : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hasc := (monotone_re_strand_ascending (n := m + 1) (p := 0) (q := m + 1 -
      1) (by omega) 0).1 rfl
  rw [← ascendingWord_eq] at hasc
  have e : ∀ t ∈ Icc (0 : ℝ) (1 / (m + 1 : ℕ) : ℝ), ascPlace m t =
      ((strand (ascendingWord m) 0 ((ascendingWord m).length * ((m + 1 : ℕ) * t))).re - (m + 1 : ℕ),
        -(strand (ascendingWord m) 0 ((ascendingWord m).length * ((m + 1 : ℕ) *
            t))).im) := fun t ht => by
    have h2 := (le_div_iff₀' hK).1 ht.2
    rw [ascPlace_eq m (q := 0) (by simpa using mul_nonneg hK.le ht.1) (by simpa using h2)]
    simp
  refine ⟨fun t ht t' ht' htt => ?_, fun t ht => ?_⟩
  · simp only [e t ht, e t' ht']
    exact sub_le_sub_right (hasc.1 (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htt hK.le) (Nat.cast_nonneg _))) _
  · rw [e t ht]
    exact neg_nonpos.2 (hasc.2 _)

/-- During the other turns the place moves to the left, above. -/
theorem ascPlace_upper (m : ℕ) :
    AntitoneOn (fun t => (ascPlace m t).1) (Icc (1 / (m + 1 : ℕ) : ℝ) 1) ∧
      ∀ t ∈ Icc (1 / (m + 1 : ℕ) : ℝ) 1, 0 ≤ (ascPlace m t).2 := by
  have hK : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  obtain ⟨-, -, hpow, -⟩ := cycle_ascending m
  have key : ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 →
      AntitoneOn (fun t => (ascPlace m t).1) (Icc (1 / (m + 1 : ℕ) : ℝ) (i / (m + 1 : ℕ))) ∧
        ∀ t ∈ Icc (1 / (m + 1 : ℕ) : ℝ) (i / (m + 1 : ℕ)), 0 ≤ (ascPlace m t).2 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      refine ⟨by simp, fun t ht => ?_⟩
      rw [Nat.cast_one, Icc_self, mem_singleton_iff] at ht
      rw [ht, ascPlace_eq m (q := 0) (by simp; positivity)
        (by rw [mul_one_div_cancel hK.ne']; simp)]
      rw [mul_one_div_cancel hK.ne', Nat.cast_zero, sub_zero, mul_one, strand_length]
      simp
    | succ i hi ih =>
      intro hle
      obtain ⟨iha, ihh⟩ := ih (by omega)
      have hasc := (monotone_re_strand_ascending (n := m + 1) (p := 0) (q := m + 1 - 1) (by omega)
        ((strandPerm (ascendingWord m) ^ i) 0)).2 (by rw [hpow i hi (by omega)]; omega)
      rw [← ascendingWord_eq] at hasc
      have e : ∀ t ∈ Icc ((i : ℝ) / (m + 1 : ℕ)) ((i + 1 : ℕ) / (m + 1 : ℕ)), ascPlace m t = _ :=
        fun t ht => ascPlace_eq m (q := i) ((div_le_iff₀' hK).1 ht.1)
          (by simpa using (le_div_iff₀' hK).1 ht.2)
      have hle1 : (1 / (m + 1 : ℕ) : ℝ) ≤ i / (m + 1 : ℕ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hi) hK.le
      have hle2 : (i : ℝ) / (m + 1 : ℕ) ≤ ((i + 1 : ℕ) : ℝ) / (m + 1 : ℕ) :=
        div_le_div_of_nonneg_right (by simp) hK.le
      constructor
      · rw [← Icc_union_Icc_eq_Icc hle1 hle2]
        refine iha.union_right ?_ (isGreatest_Icc hle1) (isLeast_Icc hle2)
        intro t ht t' ht' htt
        simp only [e t ht, e t' ht']
        exact sub_le_sub_right (hasc.1 (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (mul_le_mul_of_nonneg_left htt hK.le) _) (Nat.cast_nonneg _))) _
      · intro t ht
        by_cases hti : (i : ℝ) / (m + 1 : ℕ) ≤ t
        · rw [e t ⟨hti, ht.2⟩]
          exact neg_nonneg.2 (hasc.2 _)
        · exact ihh t ⟨ht.1, (not_le.1 hti).le⟩
  obtain ⟨h1, h2⟩ := key (m + 1) (by omega) le_rfl
  rw [div_self hK.ne'] at h1 h2
  exact ⟨h1, h2⟩

/-- The turning cosine of the flat loop which carries the closed braid on `m + 1` strands. -/
def ascCosine (m : ℕ) : ℝ :=
  if m = 0 then 0 else Real.cos (π / (m + 1 : ℕ))

/-- The flat loop: its point `s` turns at the cosine `c`. -/
def flatLoop (c s : ℝ) : ℝ × ℝ :=
  (descent c s, c - Real.cos (2 * π * s))

/-- The turning cosine lies in `(-1, 1)`. -/
theorem abs_ascCosine_lt (m : ℕ) : |ascCosine m| < 1 := by
  unfold ascCosine
  split
  · simp
  next hm =>
    have hK : (2 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
    have hle : π / (m + 1 : ℕ) ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos hK
    rw [abs_lt, ← Real.cos_pi, ← Real.cos_zero]
    exact ⟨Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by linarith [Real.pi_pos]),
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)⟩

/-- The flat loop moves as the closed braid does. -/
theorem flatLoop_monotone {m : ℕ} (hm : m ≠ 0) :
    (StrictMonoOn (fun t => (flatLoop (ascCosine m) (t - 1 / (2 * (m + 1 : ℕ)))).1)
        (Icc (0 : ℝ) (1 / (m + 1 : ℕ))) ∧
      ∀ t ∈ Ioo (0 : ℝ) (1 / (m + 1 : ℕ)),
        (flatLoop (ascCosine m) (t - 1 / (2 * (m + 1 : ℕ)))).2 < 0) ∧
    (StrictAntiOn (fun t => (flatLoop (ascCosine m) (t - 1 / (2 * (m + 1 : ℕ)))).1)
        (Icc (1 / (m + 1 : ℕ) : ℝ) 1) ∧
      ∀ t ∈ Ioo (1 / (m + 1 : ℕ) : ℝ) 1,
        0 < (flatLoop (ascCosine m) (t - 1 / (2 * (m + 1 : ℕ)))).2) := by
  have hK : (2 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (show 2 ≤ m + 1 by omega)
  set h : ℝ := 1 / (2 * (m + 1 : ℕ)) with hh
  have hh2 : (1 / (m + 1 : ℕ) : ℝ) = 2 * h := by
    rw [hh]
    field_simp
  have hh0 : 0 < h := by
    rw [hh]
    positivity
  have hh4 : h ≤ 1 / 4 := by
    rw [hh]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc : ascCosine m = Real.cos (2 * π * h) := by
    rw [ascCosine, if_neg hm, hh]
    congr 1
    field_simp
  have habs := abs_ascCosine_lt m
  rw [hc] at habs
  have hlow : ∀ t ∈ Ioo (0 : ℝ) (2 * h), Real.cos (2 * π * h) < Real.cos (2 * π * (t - h)) := by
    intro t ht
    rw [← Real.cos_abs (2 * π * (t - h)), abs_mul, abs_of_pos Real.two_pi_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) Real.two_pi_pos)
  have hup : ∀ t ∈ Ioo (2 * h) (1 : ℝ), Real.cos (2 * π * (t - h)) < Real.cos (2 * π * h) := by
    intro t ht
    rcases le_total (t - h) (1 / 2) with hle | hle
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (mul_lt_mul_of_pos_left (by linarith [ht.1]) Real.two_pi_pos)
    · rw [show Real.cos (2 * π * (t - h)) = Real.cos (2 * π * (1 - (t - h))) by
        rw [mul_sub (2 * π) 1, mul_one, Real.cos_two_pi_sub]]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (mul_lt_mul_of_pos_left (by linarith [ht.2]) Real.two_pi_pos)
  have hd : ∀ t, HasDerivAt (fun t => (flatLoop (Real.cos (2 * π * h)) (t - h)).1) _ t := fun t =>
    (hasDerivAt_descent habs (t - h)).comp_sub_const t h
  have hcont : Continuous fun t => (flatLoop (Real.cos (2 * π * h)) (t - h)).1 :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  simp only [hc, hh2]
  refine ⟨⟨?_, fun t ht => sub_neg.2 (hlow t ht)⟩, ⟨?_, fun t ht => sub_pos.2 (hup t ht)⟩⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact div_pos (mul_pos Real.two_pi_pos (sub_pos.2 (hlow t ht)))
      (pow_pos (one_sub_mul_cos_pos habs _) 2)
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.two_pi_pos (sub_neg.2 (hup t ht)))
      (pow_pos (one_sub_mul_cos_pos habs _) 2)

/-- A straight motion of the braid onto the flat loop separates the parameters. -/
theorem eq_of_mix_eq (m : ℕ) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) {t t' : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ht' : t' ∈ Ioc (0 : ℝ) 1) {n : ℤ} (hn : ((m + 1 : ℕ) : ℝ) * t = (m + 1 : ℕ) * t' + n)
    (he : (1 - v) • ascPlace m t + v • flatLoop (ascCosine m) (t - 1 / (2 * (m + 1 : ℕ))) =
      (1 - v) • ascPlace m t' + v • flatLoop (ascCosine m) (t' - 1 / (2 * (m + 1 : ℕ)))) :
    t = t' := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [zero_add, Nat.cast_one, one_mul] at hn
    have : n = 0 := TorusAlgebra.eq_zero_of_abs_cast_lt_one
      (abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)
    rw [hn, this, Int.cast_zero, add_zero]
  obtain ⟨⟨hQ₁, hQ₂⟩, hQ₃, hQ₄⟩ := flatLoop_monotone hm
  set Q : ℝ → ℝ × ℝ := fun t => flatLoop (ascCosine m) (t - 1 / (2 * (m + 1 : ℕ))) with hQ
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at he₁ he₂
  set K : ℝ := ((m + 1 : ℕ) : ℝ) with hKdef
  have hK : 0 < K := by positivity
  have hv' : (0 : ℝ) ≤ 1 - v := sub_nonneg.2 hv.2
  have hup : ∀ a ∈ Icc (1 / K) 1, ∀ b ∈ Icc (1 / K) 1,
      (1 - v) * (ascPlace m a).1 + v * (Q a).1 = (1 - v) * (ascPlace m b).1 + v * (Q b).1 →
      a = b := by
    intro a ha b hb hab
    have hkey : ∀ a ∈ Icc (1 / K) 1, ∀ b ∈ Icc (1 / K) 1, a < b →
        (1 - v) * (ascPlace m b).1 + v * (Q b).1 < (1 - v) * (ascPlace m a).1 + v * (Q a).1 :=
      fun a ha b hb hlt => add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ((ascPlace_upper m).1 ha hb hlt.le) hv')
        (mul_lt_mul_of_pos_left (hQ₃ ha hb hlt) hv.1)
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab.symm (hkey a ha b hb h).ne
    · exact h
    · exact absurd hab (hkey b hb a ha h).ne
  have hone : ∀ a b : ℝ, a ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 → a < 1 / K → ∀ n : ℤ,
      K * b = K * a + n →
      (1 - v) * (ascPlace m a).2 + v * (Q a).2 = (1 - v) * (ascPlace m b).2 + v * (Q b).2 →
      a = b := by
    intro a b ha hb haK n hab h₂
    have hKa : K * a < 1 := by rwa [lt_div_iff₀' hK] at haK
    have hKa0 : 0 < K * a := mul_pos hK ha.1
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [mul_pos hK hb.1]
    · exact (mul_left_cancel₀ hK.ne' (by simpa using hab)).symm
    · exfalso
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have hblt : b < 1 := hb.2.lt_of_ne fun hb1 => by
        rw [hb1, mul_one] at hab
        have h0 : ((m + 1 : ℕ) : ℤ) - n = 0 := TorusAlgebra.eq_zero_of_abs_cast_lt_one (by
          push_cast
          rw [show (m : ℝ) + 1 - n = K *
              a by simp only [hKdef] at hab ⊢; push_cast at hab ⊢; linarith,
            abs_of_pos hKa0]
          exact hKa)
        rw [show (n : ℝ) = K by simp only [hKdef]; exact_mod_cast (sub_eq_zero.1 h0).symm] at hab
        linarith
      have hbK : 1 / K < b := by rw [div_lt_iff₀' hK]; linarith
      have hlo := add_lt_add_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hv'
        ((ascPlace_lower m).2 a ⟨ha.1.le, haK.le⟩)) (mul_neg_of_pos_of_neg hv.1 (hQ₂ a ⟨ha.1, haK⟩))
      have hhi := add_lt_add_of_le_of_lt (mul_nonneg hv' ((ascPlace_upper m).2 b ⟨hbK.le, hblt.le⟩))
        (mul_pos hv.1 (hQ₄ b ⟨hbK, hblt⟩))
      linarith
  rcases lt_or_ge t (1 / K) with htK | htK
  · exact hone t t' ht ht' htK (-n) (by push_cast; linarith) he₂
  rcases lt_or_ge t' (1 / K) with htK' | htK'
  · exact (hone t' t ht' ht htK' n hn he₂.symm).symm
  exact hup t ⟨htK, ht.2⟩ t' ⟨htK', ht'.2⟩ he₁

/-- Every parameter has a representative in `(0, 1]`. -/
theorem exists_mem_Ioc (t : ℝ) : ∃ (l : ℤ) (r : ℝ), r ∈ Ioc (0 : ℝ) 1 ∧ t = r + l :=
  ⟨⌈t⌉ - 1, t - (⌈t⌉ - 1 : ℤ), ⟨by push_cast; linarith [Int.ceil_lt_add_one t],
    by push_cast; linarith [Int.le_ceil t]⟩, by ring⟩

/-- The flat loop has period one. -/
theorem periodic_flatLoop (c : ℝ) : Periodic (flatLoop c) 1 := fun s => by
  simp only [flatLoop, periodic_descent c s, show 2 * π * (s + 1) = 2 * π * s + 2 * π by ring,
    Real.cos_add_two_pi]

/-- The closed braid of the ascending word on `m + 1` strands is joined by two families of core
systems to the standard curve winding `m + 1` times. -/
theorem exists_isCoreFamily_ascending (m : ℕ) :
    ∃ C C' : ℝ → Fin 1 → ℝ → (Circle × ℝ) × ℝ,
      Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) C ∧
      Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) C' ∧
      (∀ c i t, C 0 i t = braidBands (ascendingWord m) c (t, 0)) ∧ C 1 = C' 0 ∧
      ∀ i t, C' 1 i t = windingCore ((m + 1 : ℕ) : ℤ) t := by
  set c₀ := ascCosine m with hc₀def
  have hc₀ := abs_ascCosine_lt m
  set h : ℝ := 1 / (2 * (m + 1 : ℕ)) with hh
  have hK : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu : ContDiff ℝ ∞ fun t : ℝ => ((m + 1 : ℕ) : ℝ) * t := contDiff_const.mul contDiff_id
  have hdu : ∀ t, deriv (fun t : ℝ => ((m + 1 : ℕ) : ℝ) * t) t ≠ 0 := fun t => by
    simpa using hK
  have hflat : ∀ {γ f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ f → (∀ q, |γ q| < 1) →
      ContDiff ℝ ∞ (fun q => (flatLoop (γ q) (f q)).1) ∧
        ContDiff ℝ ∞ fun q => (flatLoop (γ q) (f q)).2 := fun hγ hf hlt =>
    ⟨contDiff_descent_comp hγ hf hlt,
      hγ.sub (Real.contDiff_cos.comp (contDiff_const.mul hf))⟩
  obtain ⟨hc1, hc2⟩ := hflat (γ := fun _ => c₀) (f := fun q => q.2 - h) contDiff_const
    (contDiff_snd.sub contDiff_const) fun _ => hc₀
  set P : ℝ → ℝ → ℝ × ℝ := fun v t => (1 - v) • ascPlace m t + v • flatLoop c₀ (t - h) with hP
  have hPper : ∀ v, Periodic (P v) 1 := fun v t => by
    simp only [hP, periodic_ascPlace m t, add_sub_right_comm, periodic_flatLoop c₀ (t - h)]
  have hsep : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t t' (n : ℤ),
      ((m + 1 : ℕ) : ℝ) * t = (m + 1 : ℕ) * t' + n → (P v t).1 = (P v t').1 →
      (P v t).2 = (P v t').2 → ∃ l : ℤ, t' = t + l := by
    intro v hv t t' n hn h1 h2
    rcases hv.1.eq_or_lt with rfl | hv0
    · simp only [hP, sub_zero, one_smul, zero_smul, add_zero] at h1 h2
      obtain ⟨hnum, -⟩ := cycle_ascending m
      set c : Fin (numCycles (strandPerm (ascendingWord m))) := ⟨0, by omega⟩
      have hb := isBandFamily_braidBands (ascendingWord m)
      refine (hb.2.2.2.1 c c t 0 t' 0 (by norm_num) (by norm_num) ?_).2.2
      rw [braidBands_ascending, braidBands_ascending, h1, h2, solidCover_apply, solidCover_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq,
        Circle.exp_eq_exp, and_true]
      exact ⟨n, by rw [hn]; ring⟩
    obtain ⟨l, r, hr, rfl⟩ := exists_mem_Ioc t
    obtain ⟨l', r', hr', rfl⟩ := exists_mem_Ioc t'
    have hP' : ∀ r (l : ℤ), P v (r + l) = P v r := fun r l => by
      simpa using (hPper v).int_mul l r
    have he : P v r = P v r' := by
      rw [← hP' r l, ← hP' r' l']
      exact Prod.ext h1 h2
    refine ⟨l' - l, ?_⟩
    rw [eq_of_mix_eq m ⟨hv0, hv.2⟩ hr hr' (n := n - (m + 1 : ℕ) * l + (m + 1 : ℕ) * l')
      (by push_cast at hn ⊢; linarith) he]
    push_cast
    ring
  have hC := isCoreFamily_solidCover (k := ((m + 1 : ℕ) : ℤ))
    (U := fun _ t => ((m + 1 : ℕ) : ℝ) * t) (Y := fun v t => (P v t).1) (G := fun v t => (P v t).2)
    (hu.comp contDiff_snd)
    (((contDiff_const.sub contDiff_fst).mul ((contDiff_ascPlace m).fst.comp contDiff_snd)).add
      (contDiff_fst.mul hc1))
    (((contDiff_const.sub contDiff_fst).mul ((contDiff_ascPlace m).snd.comp contDiff_snd)).add
      (contDiff_fst.mul hc2))
    (fun _ t => by push_cast; ring) (fun v t => by simp only [hPper v t])
    (fun v t => by simp only [hPper v t]) (fun _ _ t => Or.inl (hdu t)) hsep
  set γ : ℝ → ℝ := fun v => c₀ * Real.smoothTransition (1 - v) with hγdef
  have hγlt : ∀ v, |γ v| < 1 := fun v => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _))
        hc₀
  set τ : ℝ → ℝ := fun v => (1 - v) * h + v * (-1 / 4) with hτ
  obtain ⟨hd1, hd2⟩ := hflat (γ := fun q => γ q.1) (f := fun q => q.2 - τ q.1)
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).comp contDiff_fst)
    (contDiff_snd.sub (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const))) fun q => hγlt q.1
  have hC' := isCoreFamily_solidCover (k := ((m + 1 : ℕ) : ℤ))
    (U := fun _ t => ((m + 1 : ℕ) : ℝ) * t) (Y := fun v t => (flatLoop (γ v) (t - τ v)).1)
    (G := fun v t => (flatLoop (γ v) (t - τ v)).2) (hu.comp contDiff_snd) hd1 hd2
    (fun _ t => by push_cast; ring)
    (fun v t => by simp only [add_sub_right_comm, periodic_flatLoop (γ v) (t - τ v)])
    (fun v t => by simp only [add_sub_right_comm, periodic_flatLoop (γ v) (t - τ v)])
    (fun _ _ t => Or.inl (hdu t))
    fun v _ t t' _ _ h1 h2 => by
      simp only [flatLoop, sub_right_inj] at h1 h2
      simp only [descent, h2] at h1
      obtain ⟨l, hl⟩ := exists_int_of_cos_eq_of_sin_eq h2
        ((div_left_inj' (one_sub_mul_cos_pos (hγlt v) _).ne').1 h1)
      exact ⟨l, by linarith⟩
  refine ⟨_, _, hC, hC', fun c i t => ?_, ?_, fun i t => ?_⟩
  · simp [braidBands_ascending, P]
  · funext i t
    simp [P, γ, τ, Real.smoothTransition.one]
  · simp only [windingCore, turning, γ, τ, Real.smoothTransition.zero, sub_self, mul_zero,
      zero_mul, zero_add, one_mul, solidCover_apply, flatLoop, descent, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_sub, sub_zero, div_one, if_pos, Int.natCast_nonneg,
      Int.cast_natCast, show 2 * π * (t - -1 / 4) = 2 * π * t + π / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_neg]

/-- A family of core systems, run backwards. -/
theorem isCoreFamily_reverse {n : ℕ} {C : ℝ → Fin n → ℝ → (Circle × ℝ) × ℝ}
    (hC : Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) C) :
    Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun v i t => C v i (-t) := by
  refine ⟨fun i => (hC.1 i).comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff, fun v hv =>
    ⟨fun i => ((hC.2 v hv).1 i).comp contDiff_neg.contMDiff, fun i t => ?_, fun i t => ?_,
      fun i j t t' he => ?_, fun i t => (hC.2 v hv).2.2.2.2 i _⟩⟩
  · have := (hC.2 v hv).2.1 i (-t - 1)
    simp only [sub_add_cancel] at this
    show C v i (-(t + 1)) = C v i (-t)
    rw [neg_add, ← sub_eq_add_neg, ← this]
  · have hd : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have hm := ((((hC.2 v hv).1 i).mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, ℝ) _ (C v i) (-t)).hasMFDerivAt).comp t
        hd.hasFDerivAt.hasMFDerivAt
    show Injective (mfderiv 𝓘(ℝ, ℝ) _ (C v i ∘ fun s => -s) t)
    rw [hm.mfderiv]
    refine ((hC.2 v hv).2.2.1 i (-t)).comp fun (a : ℝ) (b : ℝ) hab => ?_
    have h' : a * (-1 : ℝ) = b * (-1 : ℝ) := hab
    exact mul_left_injective₀ (show (-1 : ℝ) ≠ 0 by norm_num) h'
  · obtain ⟨rfl, l, hl⟩ := (hC.2 v hv).2.2.2.1 i j (-t) (-t') he
    exact ⟨rfl, -l, by push_cast; linarith⟩

/-- Run backwards the standard curve winds the other way. -/
theorem windingCore_neg {k : ℤ} (hk : 0 < k) (t : ℝ) :
    windingCore k (-t) = windingCore (-k) t := by
  simp [windingCore, turning, hk.le, not_le.2 hk]

/-- Links whose cores are joined by two families of core systems are together in a submodule. -/
theorem exists_mem_of_isCoreFamily₂ (ha : IsUnit a) {n : ℕ} {C C' : ℝ → Fin 1 → ℝ →
    (Circle × ℝ) × ℝ}
    (hC : Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) C)
    (hC' : Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) C') (hCC : C 1 = C' 0)
    (hn : n = 1) {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (h0 : ∀ c i t, C 0 i t = b c (t, 0))
    (h : FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b hb ∈ S) :
    ∃ (b' : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb' : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b'),
      (∀ i t, b' i (t, 0) = C' 1 i t) ∧
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b' hb' ∈ S := by
  subst hn
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := by simp
  obtain ⟨b₁, hb₁, hb₁0⟩ :=
    Fibred.IsCoreSystem.exists_isBandFamily hE (hC.2 1 (right_mem_Icc.2 zero_le_one))
  obtain ⟨b₂, hb₂, hb₂0⟩ :=
    Fibred.IsCoreSystem.exists_isBandFamily hE (hC'.2 1 (right_mem_Icc.2 zero_le_one))
  refine ⟨b₂, hb₂, hb₂0, (FramedSkein.mk_mem_iff_of_isCoreFamily (S := S) ha hE hC' hb₁ hb₂
    (fun i t => ?_) hb₂0).1 ((FramedSkein.mk_mem_iff_of_isCoreFamily (S := S) ha hE hC hb hb₁
      (fun i t => (h0 i i t).symm) hb₁0).1 h)⟩
  rw [hb₁0, hCC]

/-- If the closed braid of the ascending word lies in a submodule, so does a link along the
standard curve winding as many times. -/
theorem exists_windingCore_of_closure (ha : IsUnit a) (m : ℕ)
    (h : closure a z δ (ascendingWord m) ∈ S) :
    ∃ (b : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      (∀ i t, b i (t, 0) = windingCore ((m + 1 : ℕ) : ℤ) t) ∧
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b hb ∈ S := by
  obtain ⟨C, C', hC, hC', h0, hCC, h1⟩ := exists_isCoreFamily_ascending m
  obtain ⟨b, hb, hb0, hmem⟩ :=
    exists_mem_of_isCoreFamily₂ ha hC hC' hCC (cycle_ascending m).1 _ h0 h
  exact ⟨b, hb, fun i t => (hb0 i t).trans (h1 i t), hmem⟩

/-- If the reversed closed braid of the ascending word lies in a submodule, so does a link along
the standard curve winding as many times the other way. -/
theorem exists_windingCore_of_closureReversed (ha : IsUnit a) (m : ℕ)
    (h : closureReversed a z δ (ascendingWord m) ∈ S) :
    ∃ (b : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      (∀ i t, b i (t, 0) = windingCore (-((m + 1 : ℕ) : ℤ)) t) ∧
      FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b hb ∈ S := by
  obtain ⟨C, C', hC, hC', h0, hCC, h1⟩ := exists_isCoreFamily_ascending m
  obtain ⟨b, hb, hb0, hmem⟩ := exists_mem_of_isCoreFamily₂ ha (isCoreFamily_reverse hC)
    (isCoreFamily_reverse hC') (by simp only [hCC]) (cycle_ascending m).1 _
    (fun c i t => h0 c i (-t)) h
  exact ⟨b, hb, fun i t => (hb0 i t).trans
    ((h1 i (-t)).trans (windingCore_neg (by positivity) t)), hmem⟩

end Homfly.FramedAnnulus
