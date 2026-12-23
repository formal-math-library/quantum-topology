/-
The sum over the levels of the jumps of the connection, word by word.
-/
import Canon.Lemmas.Analysis.PartialDeriv
import Canon.Lemmas.Kontsevich.Invariance.PictureHolonomy
import Canon.Lemmas.Kontsevich.Invariance.Levels

/-!
# From the levels to the ends of the pairs

The derivative of the holonomy of a regular family of pictures with levels is a sum over the
levels: the holonomy above the level, times the jump of the connection along the level, times
the holonomy below.  The jump at a level is the sum over the pairs of edges that begin or end
there, so that word by word the sum over the levels is the sum of the boundary terms of the
word: for each letter, the term in which its height is at the upper end of the common heights
of its two edges minus the term in which it is at the lower end.

## Main results

* `PictureFamily.IsRegularOn.component_sum_levels`: the part of degree `m` of the sum over the
  levels is the sum over the words of the boundary terms of the word times its chords.
-/

open scoped ContDiff

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ} {n : ℕ} {lev : Fin n → ℝ → ℝ}
  {top bot : Fin Q.c → Fin n}

/-- The first `k` entries of the list of the letters of a word are the letters before the letter
number `k`. -/
theorem _root_.Kontsevich.Invariance.take_ofFn_eq_ofFn_wordBefore {α : Type*} {m : ℕ}
    (w : Fin m → α) (k : Fin m) : (List.ofFn w).take k = List.ofFn (wordBefore w k) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_ofFn, List.length_ofFn]
    exact min_eq_left k.is_lt.le
  · intro i h1 h2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- The entries after the entry number `k` of the list of the letters of a word are the letters
after the letter number `k`. -/
theorem _root_.Kontsevich.Invariance.drop_ofFn_eq_ofFn_wordAfter {α : Type*} {m : ℕ}
    (w : Fin m → α) (k : Fin m) : (List.ofFn w).drop (k + 1) = List.ofFn (wordAfter w k) := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_ofFn, List.length_ofFn]
  · intro i h1 h2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- The coefficient of a word in the product of a series, an element of degree one and a second
series, with the word given by its letters: a sum over the letter that the middle factor
contributes. -/
theorem _root_.Kontsevich.Invariance.insertCoeff_ofFn {P : Type*} [Fintype P]
    (c c' : List P → ℂ) (d : P → ℂ) {m : ℕ} (w : Fin m → P) :
    insertCoeff c d c' (List.ofFn w) =
      ∑ k : Fin m, c (List.ofFn (wordBefore w k)) * d (w k) * c' (List.ofFn (wordAfter w k)) := by
  unfold insertCoeff
  rw [← Fin.sum_congr' _ (List.length_ofFn (f := w)).symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← take_ofFn_eq_ofFn_wordBefore, ← drop_ofFn_eq_ofFn_wordAfter, List.get_ofFn]
  rfl

/-- A sum over the levels in which the level `i` is counted once if `T ≤ i < B` and minus once
if `T < i ≤ B`: only the term of `T` and minus the term of `B` remain if `T < B`, and nothing
remains otherwise. -/
theorem _root_.Kontsevich.Invariance.sum_ite_sub_ite_levels {n : ℕ} (T B : Fin n)
    (X : Fin n → ℂ) :
    ∑ i, ((if T ≤ i ∧ i < B then X i else 0) - if T < i ∧ i ≤ B then X i else 0) =
      if T < B then X T - X B else 0 := by
  by_cases hTB : T < B
  · rw [if_pos hTB]
    have hpt : ∀ i, ((if T ≤ i ∧ i < B then X i else 0) - if T < i ∧ i ≤ B then X i else 0) =
        (if i = T then X i else 0) - if i = B then X i else 0 := by
      intro i
      have hT : i = T ↔ (i : ℕ) = T := Fin.ext_iff
      have hB : i = B ↔ (i : ℕ) = B := Fin.ext_iff
      have hTB' : (T : ℕ) < B := hTB
      simp only [Fin.le_def, Fin.lt_def, hT, hB]
      split_ifs <;> first | (exfalso; omega) | simp
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
  · rw [if_neg hTB]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg fun hi => hTB (lt_of_le_of_lt hi.1 hi.2),
      if_neg fun hi => hTB (lt_of_lt_of_le hi.1 hi.2), sub_zero]

/-- In a family with levels the upper end of the common heights of a pair of edges is the level
whose number is the larger of the numbers of the upper ends of the two edges. -/
theorem HasLevelsOn.pairHi_eq (hl : Q.HasLevelsOn U lev top bot) {x : ℝ} (hx : x ∈ U)
    (q : Fin Q.c × Fin Q.c) : Q.pairHi q x = lev (max (top q.1) (top q.2)) x := by
  rw [pairHi, hl.hi_eq x hx, hl.hi_eq x hx]
  exact ((hl.lev_anti x hx).map_max).symm

/-- In a family with levels the lower end of the common heights of a pair of edges is the level
whose number is the smaller of the numbers of the lower ends of the two edges. -/
theorem HasLevelsOn.pairLo_eq (hl : Q.HasLevelsOn U lev top bot) {x : ℝ} (hx : x ∈ U)
    (q : Fin Q.c × Fin Q.c) : Q.pairLo q x = lev (min (bot q.1) (bot q.2)) x := by
  rw [pairLo, hl.lo_eq x hx, hl.lo_eq x hx]
  exact ((hl.lev_anti x hx).map_min).symm

/-- The coefficient of a pair along a level only depends on the level near the parameter. -/
theorem endCoeff_congr (q : Fin Q.c × Fin Q.c) {a b : ℝ → ℝ} {ξ : ℝ} (hab : a =ᶠ[nhds ξ] b) :
    Q.endCoeff q a ξ = Q.endCoeff q b ξ := by
  unfold endCoeff
  rw [hab.eq_of_nhds]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hab] with x hx
  rw [hx]

/-- Two levels that pass through the same height with the same slope at the parameter `ξ`, the
height lying in the closed intervals of heights of the two edges of a pair, give the pair the
same coefficient at `ξ`. -/
theorem IsRegularOn.endCoeff_eq_of_hasDerivAt (h : Q.IsRegularOn U) {ξ : ℝ} (hξ : ξ ∈ U)
    (q : Fin Q.c × Fin Q.c) {a b : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' ξ)
    (hb : HasDerivAt b a' ξ) (hab : a ξ = b ξ)
    (h1 : a ξ ∈ Set.Icc (Q.lo q.1 ξ) (Q.hi q.1 ξ))
    (h2 : a ξ ∈ Set.Icc (Q.lo q.2 ξ) (Q.hi q.2 ξ)) :
    Q.endCoeff q a ξ = Q.endCoeff q b ξ := by
  have key : ∀ e, a ξ ∈ Set.Icc (Q.lo e ξ) (Q.hi e ξ) →
      HasDerivAt (fun x => Q.pos e x (a x))
        (deriv (fun x' => Q.pos e x' (a ξ)) ξ + a' • deriv (fun y' => Q.pos e ξ y') (a ξ)) ξ ∧
      HasDerivAt (fun x => Q.pos e x (b x))
        (deriv (fun x' => Q.pos e x' (a ξ)) ξ + a' • deriv (fun y' => Q.pos e ξ y') (a ξ)) ξ := by
    intro e he
    obtain ⟨V, hV, hsub, hsm⟩ := h.smooth e
    have hmem : (ξ, a ξ) ∈ V := hsub ⟨hξ, he.1, he.2⟩
    refine ⟨Analysis.hasDerivAt_comp_graph hV hsm ha hmem, ?_⟩
    have hb' := Analysis.hasDerivAt_comp_graph hV hsm hb (hab ▸ hmem)
    rwa [← hab] at hb'
  obtain ⟨k1, k1'⟩ := key q.1 h1
  obtain ⟨k2, k2'⟩ := key q.2 h2
  unfold endCoeff
  rw [(k1.fun_sub k2).deriv, (k1'.fun_sub k2').deriv, hab]

/-- One letter of a word: the sum over the levels of the jump of the coefficient of the pair
across the level, against any function of the height of the level, consists of the term at the
upper end of the common heights of the pair minus the term at the lower end, and vanishes if
the pair has no common heights. -/
theorem IsRegularOn.sum_levels_pair (h : Q.IsRegularOn U) (hl : Q.HasLevelsOn U lev top bot)
    (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ∈ U) (q : Fin Q.c × Fin Q.c) (F : ℝ → ℂ) :
    ∑ i : Fin n,
      ((if (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2 then
          Q.endCoeff q (lev i) ξ else 0) -
        if (top q.1 < i ∧ i ≤ bot q.1) ∧ top q.2 < i ∧ i ≤ bot q.2 then
          Q.endCoeff q (lev i) ξ else 0) * F (lev i ξ) =
      if Q.pairLo q ξ < Q.pairHi q ξ then
        Q.endCoeff q (Q.pairHi q) ξ * F (Q.pairHi q ξ) -
          Q.endCoeff q (Q.pairLo q) ξ * F (Q.pairLo q ξ)
      else 0 := by
  have e1 : ∀ i : Fin n, ((top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2) ↔
      (max (top q.1) (top q.2) ≤ i ∧ i < min (bot q.1) (bot q.2)) := by
    intro i
    rw [max_le_iff, lt_min_iff]
    tauto
  have e2 : ∀ i : Fin n, ((top q.1 < i ∧ i ≤ bot q.1) ∧ top q.2 < i ∧ i ≤ bot q.2) ↔
      (max (top q.1) (top q.2) < i ∧ i ≤ min (bot q.1) (bot q.2)) := by
    intro i
    rw [max_lt_iff, le_min_iff]
    tauto
  have hT1 : top q.1 ≤ max (top q.1) (top q.2) := le_max_left _ _
  have hT2 : top q.2 ≤ max (top q.1) (top q.2) := le_max_right _ _
  have hB1 : min (bot q.1) (bot q.2) ≤ bot q.1 := min_le_left _ _
  have hB2 : min (bot q.1) (bot q.2) ≤ bot q.2 := min_le_right _ _
  have hHi : Q.pairHi q =ᶠ[nhds ξ] lev (max (top q.1) (top q.2)) := by
    filter_upwards [hU.mem_nhds hξ] with x hx using hl.pairHi_eq hx q
  have hLo : Q.pairLo q =ᶠ[nhds ξ] lev (min (bot q.1) (bot q.2)) := by
    filter_upwards [hU.mem_nhds hξ] with x hx using hl.pairLo_eq hx q
  rw [endCoeff_congr q hHi, endCoeff_congr q hLo, hl.pairHi_eq hξ q, hl.pairLo_eq hξ q]
  generalize max (top q.1) (top q.2) = T at *
  generalize min (bot q.1) (bot q.2) = B at *
  have step : ∀ i : Fin n,
      ((if (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2 then
          Q.endCoeff q (lev i) ξ else 0) -
        if (top q.1 < i ∧ i ≤ bot q.1) ∧ top q.2 < i ∧ i ≤ bot q.2 then
          Q.endCoeff q (lev i) ξ else 0) * F (lev i ξ) =
      (if T ≤ i ∧ i < B then Q.endCoeff q (lev i) ξ * F (lev i ξ) else 0) -
        if T < i ∧ i ≤ B then Q.endCoeff q (lev i) ξ * F (lev i ξ) else 0 := by
    intro i
    simp only [e1 i, e2 i]
    rw [sub_mul, ite_mul, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => step i,
    sum_ite_sub_ite_levels T B fun i => Q.endCoeff q (lev i) ξ * F (lev i ξ)]
  by_cases hTB : T < B
  · rw [if_pos hTB]
    by_cases hlt : lev B ξ < lev T ξ
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have heq : lev T ξ = lev B ξ :=
        le_antisymm (not_lt.mp hlt) (hl.lev_anti ξ hξ hTB.le)
      have hmin : IsLocalMin (fun x => lev T x - lev B x) ξ := by
        filter_upwards [hU.mem_nhds hξ] with x hx
        rw [heq, sub_self]
        exact sub_nonneg.mpr (hl.lev_anti x hx hTB.le)
      have dT : DifferentiableAt ℝ (lev T) ξ :=
        ((hl.smooth_lev T).contDiffAt (hU.mem_nhds hξ)).differentiableAt (by simp)
      have dB : DifferentiableAt ℝ (lev B) ξ :=
        ((hl.smooth_lev B).contDiffAt (hU.mem_nhds hξ)).differentiableAt (by simp)
      have hd : deriv (lev T) ξ = deriv (lev B) ξ := by
        have h0 := hmin.deriv_eq_zero
        rw [deriv_fun_sub dT dB] at h0
        exact sub_eq_zero.mp h0
      have hco : Q.endCoeff q (lev T) ξ = Q.endCoeff q (lev B) ξ := by
        refine h.endCoeff_eq_of_hasDerivAt hξ q dT.hasDerivAt (hd ▸ dB.hasDerivAt) heq
          ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · rw [hl.lo_eq ξ hξ]
          exact hl.lev_anti ξ hξ (hTB.le.trans hB1)
        · rw [hl.hi_eq ξ hξ]
          exact hl.lev_anti ξ hξ hT1
        · rw [hl.lo_eq ξ hξ]
          exact hl.lev_anti ξ hξ (hTB.le.trans hB2)
        · rw [hl.hi_eq ξ hξ]
          exact hl.lev_anti ξ hξ hT2
      rw [hco, heq, sub_self]
  · rw [if_neg hTB, if_neg]
    exact not_lt.mpr (hl.lev_anti ξ hξ (not_lt.mp hTB))

/-- The part of degree `m` of a finite sum of products of a series of words, an element of
degree one and a second series of words, word by word. -/
theorem _root_.Kontsevich.Invariance.component_sum_wordSeries_mul {A : Type*} [Ring A]
    [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜] {P : Type*} [Fintype P]
    {ι : Type*} [Fintype ι] (τ : P → 𝒜 1) (c c' : ι → List P → ℂ) (d : ι → P → ℂ) (m : ℕ) :
    GradedCompletion.component 𝒜 m
      (∑ i, wordSeries τ (c i) * GradedCompletion.ofHomogeneous 𝒜 1 (∑ q, d i q • τ q) *
        wordSeries τ (c' i)) =
      ∑ w : Fin m → P,
        (∑ k : Fin m, ∑ i, c i (List.ofFn (wordBefore w k)) * d i (w k) *
          c' i (List.ofFn (wordAfter w k))) • wordProd τ (List.ofFn w) := by
  rw [map_sum]
  simp only [wordSeries_mul_ofHomogeneous_mul, component_wordSeries]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [insertCoeff_ofFn]
  rw [Finset.sum_comm]

/-- The sum over the levels of the jumps of the connection, in words: the part of degree `m` of
the derivative of the holonomy is the sum over the words of the boundary terms of the word times
the product of its chords. -/
theorem IsRegularOn.component_sum_levels (h : Q.IsRegularOn U)
    (hl : Q.HasLevelsOn U lev top bot) (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ∈ U) (m : ℕ) :
    GradedCompletion.component _ m
      (∑ i : Fin n, Q.holAbove ξ (lev i ξ) *
        GradedCompletion.ofHomogeneous _ 1
          (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
        Q.holBelow ξ (lev i ξ)) =
      ∑ w : Fin m → Fin Q.c × Fin Q.c,
        Q.wordVariation w ξ • (wordProd (chordLetter Q.c) (List.ofFn w) :
          StrandChord.ChordAlgebra ℂ (Fin Q.c)) := by
  obtain ⟨cA, hcA⟩ : ∃ cA : Fin n → List (Fin Q.c × Fin Q.c) → ℂ,
      ∀ i, cA i = ((Q.pic ξ).clipBelow (lev i ξ)).listIntegral := ⟨_, fun _ => rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ cB : Fin n → List (Fin Q.c × Fin Q.c) → ℂ,
      ∀ i, cB i = ((Q.pic ξ).clipAbove (lev i ξ)).listIntegral := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Fin Q.c × Fin Q.c → ℂ, ∀ i q, d i q =
      (if (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2 then
          Q.endCoeff q (lev i) ξ else 0) -
        if (top q.1 < i ∧ i ≤ bot q.1) ∧ top q.2 < i ∧ i ≤ bot q.2 then
          Q.endCoeff q (lev i) ξ else 0 := ⟨_, fun _ _ => rfl⟩
  have hterm : ∀ i : Fin n, Q.holAbove ξ (lev i ξ) *
      GradedCompletion.ofHomogeneous _ 1
        (Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ) *
      Q.holBelow ξ (lev i ξ) =
      wordSeries (chordLetter Q.c) (cA i) *
        GradedCompletion.ofHomogeneous _ 1 (∑ q, d i q • chordLetter Q.c q) *
        wordSeries (chordLetter Q.c) (cB i) := by
    intro i
    have hsub : Q.belowTerm lev top bot i ξ - Q.aboveTerm lev top bot i ξ =
        ∑ q, d i q • chordLetter Q.c q := by
      unfold belowTerm aboveTerm
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hd]
      exact (sub_smul _ _ _).symm
    rw [hsub, hcA, hcB]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, component_sum_wordSeries_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  unfold wordVariation
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h.sum_levels_pair hl hU hξ (w k) fun a => (Q.pic ξ).cutIntegral w k a]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Q.pic ξ).cutIntegral w k (lev i ξ) =
      cA i (List.ofFn (wordBefore w k)) * cB i (List.ofFn (wordAfter w k)) := by
    rw [hcA, hcB]
    unfold Picture.cutIntegral
    exact congrArg₂ (· * ·) (Picture.wordIntegral_eq_listIntegral _ _)
      (Picture.wordIntegral_eq_listIntegral _ _)
  rw [e, hd]
  ring

end PictureFamily

end Invariance

end Kontsevich

end
