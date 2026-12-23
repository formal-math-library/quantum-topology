/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.FurtherTheorems.SLnInjective.NestedCups
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Lemmas.Tangle.GraphBraid.Spin

/-!
# Positive braids of permutations

Strands in a box that are graphs over the height are a positive braid if, where two of them pass
over the same point, the one that starts on the left is in front.  Positive braids with the same
ends are isotopic, so for two and for three strands they have the class of the braid of a
permutation.

## Main definitions

* `FurtherTheorems.SLnInjective.IsPositiveBraid`: positive braids of graphs.
* `FurtherTheorems.SLnInjective.IsPositiveClass`: the classes of the positive braids with given ends.

## Main results

* `FurtherTheorems.SLnInjective.IsPositiveBraid.freeEndIsotopic`: positive braids with the same ends
  are isotopic.
* `FurtherTheorems.SLnInjective.IsPositiveClass.comp`: the class of a positive braid that is cut into
  two.
* `FurtherTheorems.SLnInjective.isPositiveClass_permBraid`: the classes of the positive braids of two
  and of three strands.
-/

open scoped ContDiff
open Set TangleB CategoryTheory MonoidalCategory Real

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {W H K : ℝ} {X : Fin n → ℝ} {ρ σ τ : Equiv.Perm (Fin n)}
  {P P' : Fin n → ℝ → ℝ × ℝ}

/-- The graphs of the plane curves `P` over the height form a braid in the box of width `W` and
height `H`, whose `i`-th strand goes from the abscissa `X (ρ i)` to the abscissa `X (σ i)`, and
where two strands pass over the same point the one that starts on the left is in front. -/
structure IsPositiveBraid (W H : ℝ) (X : Fin n → ℝ) (ρ σ : Equiv.Perm (Fin n))
    (P : Fin n → ℝ → ℝ × ℝ) : Prop where
  width_pos : 0 < W
  height_pos : 0 < H
  strictMono : StrictMono X
  contDiff : ∀ i, ContDiff ℝ ∞ (P i)
  mem : ∀ i, ∀ z ∈ Icc (0 : ℝ) H, (P i z).1 ∈ Ioo 0 W ∧ (P i z).2 ∈ Ioo (-1 : ℝ) 1
  bot : ∀ i, P i 0 = (X (ρ i), 0)
  top : ∀ i, P i H = (X (σ i), 0)
  front : ∀ i k, ρ i < ρ k → ∀ z ∈ Ioo (0 : ℝ) H, (P i z).1 = (P k z).1 → (P i z).2 < (P k z).2

/-- The vertical planes of the strands are in the order of the places. -/
theorem depth_lt {i k : Fin n} (hik : i < k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) H) :
    (i : ℝ) / n * (z * (H - z) / H ^ 2) < (k : ℝ) / n * (z * (H - z) / H ^ 2) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
  have hH := hz.1.trans hz.2
  exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hn).2 (Nat.cast_lt.2 hik))
    (div_pos (mul_pos hz.1 (sub_pos.2 hz.2)) (by positivity))

namespace IsPositiveBraid

/-- A positive braid is a braid of graphs. -/
theorem isGraphBraid (h : IsPositiveBraid W H X ρ σ P) : IsGraphBraid W H P where
  width_pos := h.width_pos
  height_pos := h.height_pos
  contDiff := h.contDiff
  mem i z hz := ⟨(h.mem i z hz).1.1, (h.mem i z hz).1.2, (h.mem i z hz).2.1, (h.mem i z hz).2.2⟩
  bot i := by rw [h.bot]
  top i := by rw [h.top]
  inj i k z hz e := by
    obtain rfl | h0 := hz.1.eq_or_lt
    · rw [h.bot, h.bot] at e
      exact ρ.injective (h.strictMono.injective (congrArg Prod.fst e))
    obtain rfl | h1 := hz.2.eq_or_lt
    · rw [h.top, h.top] at e
      exact σ.injective (h.strictMono.injective (congrArg Prod.fst e))
    by_contra hik
    obtain h2 | h2 := lt_or_gt_of_ne (ρ.injective.ne hik)
    · exact (h.front i k h2 z ⟨h0, h1⟩ (congrArg Prod.fst e)).ne (congrArg Prod.snd e)
    · exact (h.front k i h2 z ⟨h0, h1⟩ (congrArg Prod.fst e).symm).ne' (congrArg Prod.snd e)

/-- Positive braids with the same ends are isotopic if they stay positive along the segment between
them. -/
theorem freeEndIsotopic_of_segment (h : IsPositiveBraid W H X ρ σ P)
    (h' : IsPositiveBraid W H X ρ σ P') (hf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i k, ρ i < ρ k →
      ∀ z ∈ Ioo (0 : ℝ) H, ((1 - u) • P i z + u • P' i z).1 = ((1 - u) • P k z + u • P' k z).1 →
        ((1 - u) • P i z + u • P' i z).2 < ((1 - u) • P k z + u • P' k z).2) (d : Fin n → Bool) :
    (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) d).FreeEndIsotopic
      (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) d) := by
  have hQ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      IsPositiveBraid W H X ρ σ fun i z => (1 - u) • P i z + u • P' i z := by
    have h1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    refine ⟨h.width_pos, h.height_pos, h.strictMono,
      fun i => ((h.contDiff i).const_smul _).add ((h'.contDiff i).const_smul _),
      fun i z hz => ⟨convex_Ioo 0 W (h.mem i z hz).1 (h'.mem i z hz).1 h1 hu.1 (by ring),
        convex_Ioo (-1) 1 (h.mem i z hz).2 (h'.mem i z hz).2 h1 hu.1 (by ring)⟩,
      fun i => ?_, fun i => ?_, hf u hu⟩
    · rw [h.bot, h'.bot, ← add_smul, sub_add_cancel, one_smul]
    · rw [h.top, h'.top, ← add_smul, sub_add_cancel, one_smul]
  have e0 : (fun i z => (1 - (0 : ℝ)) • P i z + (0 : ℝ) • P' i z) = P := by simp
  have e1 : (fun i z => (1 - (1 : ℝ)) • P i z + (1 : ℝ) • P' i z) = P' := by simp
  have hm := FramedTangleB.freeEndIsotopic_graphBraid (fun u i z => (1 - u) • P i z + u • P' i z)
    (fun _ _ _ => 0) (fun i => ?_) (fun _ => contDiff_const) (fun u hu => (hQ u hu).isGraphBraid)
    (fun _ _ => isGraphFraming_zero H) d (hQ 0 ⟨le_rfl, zero_le_one⟩).isGraphBraid
    (isGraphFraming_zero H) (hQ 1 ⟨zero_le_one, le_rfl⟩).isGraphBraid (isGraphFraming_zero H)
  · simp only [e0, e1] at hm
    exact hm
  · exact ((contDiff_const.sub contDiff_fst).smul ((h.contDiff i).comp contDiff_snd)).add
      (contDiff_fst.smul ((h'.contDiff i).comp contDiff_snd))

/-- The strands of a positive braid may be put into vertical planes one behind another. -/
theorem flat (h : IsPositiveBraid W H X ρ σ P) :
    IsPositiveBraid W H X ρ σ fun i z => ((P i z).1, (ρ i : ℝ) / n * (z * (H - z) / H ^ 2)) where
  width_pos := h.width_pos
  height_pos := h.height_pos
  strictMono := h.strictMono
  contDiff i := (h.contDiff i).fst.prodMk (contDiff_const.mul
    ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const _))
  mem i z hz := by
    have hH := h.height_pos
    have h1 : 0 ≤ z * (H - z) / H ^ 2 :=
      div_nonneg (mul_nonneg hz.1 (sub_nonneg.2 hz.2)) (by positivity)
    have h2 : z * (H - z) / H ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [hz.1, hz.2]
    have h3 : (ρ i : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (ρ i).2.le) (Nat.cast_nonneg n)
    exact ⟨(h.mem i z hz).1, (by norm_num : (-1 : ℝ) < 0).trans_le (by positivity),
      (mul_le_of_le_one_left h1 h3).trans_lt h2⟩
  bot i := by simp [h.bot]
  top i := by simp [h.top]
  front _ _ hik _ hz _ := depth_lt hik hz

/-- **Positive braids with the same ends are isotopic.** -/
theorem freeEndIsotopic (h : IsPositiveBraid W H X ρ σ P) (h' : IsPositiveBraid W H X ρ σ P')
    (d : Fin n → Bool) :
    (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) d).FreeEndIsotopic
      (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) d) := by
  have key {P : Fin n → ℝ → ℝ × ℝ} (h : IsPositiveBraid W H X ρ σ P) :
      (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) d).FreeEndIsotopic
        (FramedTangleB.graphBraid h.flat.isGraphBraid (isGraphFraming_zero H) d) := by
    refine h.freeEndIsotopic_of_segment h.flat (fun u hu i k hik z hz e => ?_) d
    have e' : (P i z).1 = (P k z).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, sub_add_cancel, one_smul] at e
      exact e
    exact convex_lt hu (h.front i k hik z hz e') (h.flat.front i k hik z hz e')
  refine (key h).trans (FramedTangleB.FreeEndIsotopic.trans ?_ (key h').symm)
  refine h.flat.freeEndIsotopic_of_segment h'.flat (fun u hu i k hik z hz _ => ?_) d
  exact convex_lt hu (depth_lt hik hz) (depth_lt hik hz)

end IsPositiveBraid

/-! ### Braids with one storey and with two storeys -/

/-- The strands that go from the places `ρ` to the places `σ` between the heights `0` and `K`. -/
def storey (K : ℝ) (X : Fin n → ℝ) (ρ σ : Equiv.Perm (Fin n)) (i : Fin n) (z : ℝ) : ℝ × ℝ :=
  (X (ρ i) + smoothTransition (z / K) * (X (σ i) - X (ρ i)),
    (ρ i : ℝ) / n * (smoothTransition (z / K) * (1 - smoothTransition (z / K))))

/-- Below a storey the strands are at their first places. -/
theorem storey_of_le (hK : 0 < K) (X : Fin n → ℝ) (ρ σ : Equiv.Perm (Fin n)) (i : Fin n) {z : ℝ}
    (hz : z ≤ 0) : storey K X ρ σ i z = (X (ρ i), 0) := by
  simp [storey, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hK.le)]

/-- Above a storey the strands are at their last places. -/
theorem storey_of_ge (hK : 0 < K) (X : Fin n → ℝ) (ρ σ : Equiv.Perm (Fin n)) (i : Fin n) {z : ℝ}
    (hz : K ≤ z) : storey K X ρ σ i z = (X (σ i), 0) := by
  simp [storey, smoothTransition.one_of_one_le ((one_le_div hK).2 hz)]

namespace IsPositiveBraid

/-- One storey is a positive braid. -/
theorem isPositiveBraid_storey (h : IsPositiveBraid W H X ρ σ P) (hK : 0 < K)
    (ρ' σ' : Equiv.Perm (Fin n)) : IsPositiveBraid W K X ρ' σ' (storey K X ρ' σ') where
  width_pos := h.width_pos
  height_pos := hK
  strictMono := h.strictMono
  contDiff i := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ => smoothTransition (z / K) :=
      smoothTransition.contDiff.comp (contDiff_id.div_const K)
    exact (contDiff_const.add (h1.mul contDiff_const)).prodMk
      (contDiff_const.mul (h1.mul (contDiff_const.sub h1)))
  mem i z _ := by
    have hX (j : Fin n) : X j ∈ Ioo 0 W := by
      have h1 := h.mem (ρ.symm j) 0 ⟨le_rfl, h.height_pos.le⟩
      rw [h.bot, Equiv.apply_symm_apply] at h1
      exact h1.1
    have h1 := smoothTransition.nonneg (z / K)
    have h2 := smoothTransition.le_one (z / K)
    have h3 : (ρ' i : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 (ρ' i).2.le) (Nat.cast_nonneg n)
    have h4 : 0 ≤ smoothTransition (z / K) * (1 - smoothTransition (z / K)) :=
      mul_nonneg h1 (sub_nonneg.2 h2)
    refine ⟨(convex_Ioo 0 W).add_smul_sub_mem (hX _) (hX _) ⟨h1, h2⟩,
      (by norm_num : (-1 : ℝ) < 0).trans_le (mul_nonneg (by positivity) h4),
      (mul_le_of_le_one_left h4 h3).trans_lt (by nlinarith)⟩
  bot i := storey_of_le hK X _ _ i le_rfl
  top i := storey_of_ge hK X _ _ i le_rfl
  front i k hik z hz _ := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
    exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hn).2 (Nat.cast_lt.2 hik))
      (mul_pos (smoothTransition.pos_of_pos (div_pos hz.1 hK))
        (sub_pos.2 (smoothTransition.lt_one_of_lt_one ((div_lt_one hK).2 hz.2))))

/-- Two storeys on top of each other are a positive braid if no two strands cross in both. -/
theorem isPositiveBraid_storeys (h : IsPositiveBraid W H X ρ τ P) (hK : 0 < K)
    (hστ : ∀ i k, ρ i < ρ k → σ k < σ i → τ k < τ i) : IsPositiveBraid W (K + K) X ρ τ
      fun i z => storey K X ρ σ i z + storey K X σ τ i (z - K) - (X (σ i), 0) := by
  have h1 := h.isPositiveBraid_storey hK ρ σ
  have h2 := h.isPositiveBraid_storey hK σ τ
  have low (i : Fin n) {z : ℝ} (hz : z ≤ K) : storey K X ρ σ i z + storey K X σ τ i (z - K) -
      (X (σ i), 0) = storey K X ρ σ i z := by
    rw [storey_of_le hK X σ τ i (sub_nonpos.2 hz), add_sub_cancel_right]
  have high (i : Fin n) {z : ℝ} (hz : K ≤ z) : storey K X ρ σ i z + storey K X σ τ i (z - K) -
      (X (σ i), 0) = storey K X σ τ i (z - K) := by
    rw [storey_of_ge hK X ρ σ i hz, add_sub_cancel_left]
  refine ⟨h.width_pos, add_pos hK hK, h.strictMono, fun i => ((h1.contDiff i).add
    ((h2.contDiff i).comp (contDiff_id.sub contDiff_const))).sub contDiff_const, fun i z hz => ?_,
    fun i => ?_, fun i => ?_, fun i k hik z hz e => ?_⟩
  · obtain hz' | hz' := le_total z K
    · rw [low i hz']
      exact h1.mem i z ⟨hz.1, hz'⟩
    · rw [high i hz']
      exact h2.mem i _ ⟨sub_nonneg.2 hz', by linarith [hz.2]⟩
  · rw [low i hK.le, h1.bot]
  · rw [high i (by linarith), add_sub_cancel_right, h2.top]
  · obtain hz' | rfl | hz' := lt_trichotomy z K
    · rw [low i hz'.le, low k hz'.le] at e ⊢
      exact h1.front i k hik z ⟨hz.1, hz'⟩ e
    · rw [low i le_rfl, low k le_rfl, h1.top, h1.top] at e
      exact absurd (σ.injective (h.strictMono.injective e)) (by rintro rfl; exact hik.false)
    · rw [high i hz'.le, high k hz'.le] at e ⊢
      have hz2 : z - K ∈ Ioo 0 K := ⟨sub_pos.2 hz', by linarith [hz.2]⟩
      obtain h3 | h3 | h3 := lt_trichotomy (σ i) (σ k)
      · exact h2.front i k h3 _ hz2 e
      · exact absurd (σ.injective h3) (by rintro rfl; exact hik.false)
      · refine absurd e (ne_of_gt ?_)
        have := convex_lt ⟨smoothTransition.nonneg ((z - K) / K), smoothTransition.le_one _⟩
          (h.strictMono h3) (h.strictMono (hστ i k hik h3))
        simp only [storey]
        linarith

end IsPositiveBraid

/-! ### The classes of positive braids -/

/-- The positive braids of strands of the sign `s` from the places `ρ` to the places `σ` are members
of the class `f`. -/
def IsPositiveClass (W : ℝ) (X : Fin n → ℝ) (s : Bool) (ρ σ : Equiv.Perm (Fin n))
    (f : FT.of (List.replicate n s) ⟶ FT.of (List.replicate n s)) : Prop :=
  ∀ ⦃H : ℝ⦄ ⦃P : Fin n → ℝ → ℝ × ℝ⦄ (h : IsPositiveBraid W H X ρ σ P),
    FT.IsMember f (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) fun _ => s)

variable {s : Bool} {f g : FT.of (List.replicate n s) ⟶ FT.of (List.replicate n s)}

/-- **Positive braids on top of each other**: their classes are composed if no two strands cross in
both. -/
theorem IsPositiveClass.comp (hf : IsPositiveClass W X s ρ σ f) (hg : IsPositiveClass W X s σ τ g)
    (hστ : ∀ i k, ρ i < ρ k → σ k < σ i → τ k < τ i) : IsPositiveClass W X s ρ τ (f ≫ g) := by
  intro H P h
  obtain ⟨K, rfl⟩ : ∃ K, H = K + K := ⟨H / 2, by ring⟩
  have hK : 0 < K := by linarith [h.height_pos]
  have h0 := h.isPositiveBraid_storeys hK hστ
  have h1 := h.isPositiveBraid_storey hK ρ σ
  have h2 := h.isPositiveBraid_storey hK σ τ
  have hp := FramedTangleB.isProduct_graphBraid h2.isGraphBraid h1.isGraphBraid h0.isGraphBraid
    (isGraphFraming_zero K) (isGraphFraming_zero K) (isGraphFraming_zero (K + K)) (fun _ => s)
    (fun i z hz => ?_) (fun i z hz => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  · exact (isMember_comp (hf h1) (hg h2) hp).of_freeEndIsotopic (h0.freeEndIsotopic h _)
  · rw [storey_of_le hK X σ τ i (sub_nonpos.2 hz.2), add_sub_cancel_right]
  · rw [storey_of_ge hK X ρ σ i (by linarith [hz.1]), add_sub_cancel_right,
      add_sub_cancel_left]

/-- Vertical strands are the identity. -/
theorem isPositiveClass_id (W : ℝ) (X : Fin n → ℝ) (s : Bool) (ρ : Equiv.Perm (Fin n)) :
    IsPositiveClass W X s ρ ρ (𝟙 _) := by
  intro H P h
  have h0 := h.isPositiveBraid_storey h.height_pos ρ ρ
  have hx (i : Fin n) (z : ℝ) : (storey H X ρ ρ i z).1 = X (ρ i) := by simp [storey]
  have hW : (h0.isGraphBraid.tangle fun _ => s).IsMorseWord [] := by
    refine h0.isGraphBraid.isMorseWord_tangle _ [] List.Pairwise.nil (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) fun z _ _ i k e => ?_
    rw [hx, hx] at e
    exact ρ.injective (h.strictMono.injective e)
  have hb : (h0.isGraphBraid.tangle fun _ => s).botWord = List.replicate n s := by
    refine (h0.isGraphBraid.botWord_tangle _ (σ := (List.finRange n).map ρ.symm) ?_
      fun i => ?_).trans (by simp [Function.comp_def])
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange n).imp fun {i k} hik => ?_
      rw [hx, hx, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h.strictMono hik
    · exact List.mem_map.2 ⟨ρ i, List.mem_finRange _, ρ.symm_apply_apply i⟩
  have h1 := FramedHom.isClassOf_strands_of_isMorseWord_nil
    (FramedTangleB.graphBraid_isBlackboard h0.isGraphBraid fun _ => s) hW
  have h2 : (FramedHom.strands (List.replicate n s)).IsClassOf
    (FramedTangleB.graphBraid h0.isGraphBraid (isGraphFraming_zero H) fun _ => s) := hb ▸ h1
  exact h2.of_freeEndIsotopic (h0.freeEndIsotopic h _)

/-- The word of one crossing of neighbouring strands. -/
theorem isMorseWord_storey_swap {a c : Fin n} {l r : List (Fin n)}
    (hl : List.finRange n = l ++ a :: c :: r)
    (h : IsPositiveBraid W K X ρ (Equiv.swap a c * ρ) (storey K X ρ (Equiv.swap a c * ρ)))
    (s : Bool) : (h.isGraphBraid.tangle fun _ => s).IsMorseWord
      [⟨List.replicate l.length s, .box (true, s, s), List.replicate r.length s⟩] := by
  have hK := h.height_pos
  have hp := List.pairwise_lt_finRange n
  rw [hl, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hp
  obtain ⟨hpl, ⟨hpa, hpc, hpr⟩, hlr⟩ := hp
  have hac : a < c := hpa c List.mem_cons_self
  have hmem (j : Fin n) : j ∈ l ∨ j = a ∨ j = c ∨ j ∈ r := by
    have := List.mem_finRange j
    rw [hl] at this
    simpa using this
  have hout (j : Fin n) (hja : j ≠ a) (hjc : j ≠ c) : j < a ∧ j ∈ l ∨ c < j ∧ j ∈ r := by
    obtain h1 | h1 | h1 | h1 := hmem j
    · exact Or.inl ⟨hlr j h1 a List.mem_cons_self, h1⟩
    · exact absurd h1 hja
    · exact absurd h1 hjc
    · exact Or.inr ⟨hpc j h1, h1⟩
  have hXac : X a < X c := h.strictMono hac
  -- the abscissas of the strands
  have hx (j : Fin n) (z : ℝ) : (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) z).1 =
      X j + smoothTransition (z / K) * (X (Equiv.swap a c j) - X j) := by
    simp [storey]
  have hxa (z : ℝ) : (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm a) z).1 =
      X a + smoothTransition (z / K) * (X c - X a) := by rw [hx, Equiv.swap_apply_left]
  have hxc (z : ℝ) : (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm c) z).1 =
      X c + smoothTransition (z / K) * (X a - X c) := by rw [hx, Equiv.swap_apply_right]
  have hxj (j : Fin n) (hja : j ≠ a) (hjc : j ≠ c) (z : ℝ) :
      (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) z).1 = X j := by
    rw [hx, Equiv.swap_apply_of_ne_of_ne hja hjc, sub_self, mul_zero, add_zero]
  have hS : smoothTransition (K / 2 / K) = 1 / 2 := by
    rw [div_div_cancel_left' hK.ne', ← one_div, GaussLinking.smoothTransition_one_half]
  have hK2 : K / 2 ∈ Ioo 0 K := ⟨half_pos hK, half_lt_self hK⟩
  have hy : (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm a) (K / 2)).2 <
      (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm c) (K / 2)).2 := by
    refine h.front _ _ ?_ _ hK2 ?_
    · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [hxa, hxc, hS]
      ring
  have hside (j : Fin n) :
      ((j ∈ l → (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) (K / 2)).1 = X j) ∧
        (j ∈ l ↔ (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) (K / 2)).1 <
          (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm a) (K / 2)).1)) ∧
      (j ∈ r → (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) (K / 2)).1 = X j) ∧
        (j ∈ r ↔ (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm a) (K / 2)).1 <
          (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) (K / 2)).1) := by
    have hl' (j : Fin n) (hj : j ∈ l) : j < a := hlr j hj a List.mem_cons_self
    by_cases hj : j = a ∨ j = c
    · have h1 : j ∉ l := fun h1 => by
        obtain rfl | rfl := hj
        · exact (hl' _ h1).false
        · exact (hac.trans (hl' _ h1)).false
      have h2 : j ∉ r := fun h2 => by
        obtain rfl | rfl := hj
        · exact (hac.trans (hpc _ h2)).false
        · exact (hpc _ h2).false
      have h3 : (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) (K / 2)).1 =
          (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm a) (K / 2)).1 := by
        obtain rfl | rfl := hj
        · rfl
        · rw [hxa, hxc, hS]
          ring
      rw [h3]
      exact ⟨⟨fun h => absurd h h1, iff_of_false h1 (lt_irrefl _)⟩, fun h => absurd h h2,
        iff_of_false h2 (lt_irrefl _)⟩
    obtain ⟨hja, hjc⟩ := not_or.1 hj
    rw [hxj j hja hjc, hxa, hS]
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hout j hja hjc
    · have h3 : j ∉ r := fun h => ((h1.trans hac).trans (hpc j h)).false
      have h4 := h.strictMono h1
      exact ⟨⟨fun _ => rfl, iff_of_true h2 (by linarith)⟩, fun _ => rfl,
        iff_of_false h3 (by linarith)⟩
    · have h3 : j ∉ l := fun h => ((hac.trans h1).trans (hl' j h)).false
      have h4 := h.strictMono h1
      exact ⟨⟨fun _ => rfl, iff_of_false h3 (by linarith)⟩, fun _ => rfl,
        iff_of_true h2 (by linarith)⟩
  have hm := h.isGraphBraid.isMorseWord_tangle (fun _ => s)
    [⟨K / 2, ρ.symm a, ρ.symm c, l.map ρ.symm, r.map ρ.symm⟩] (List.pairwise_singleton _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [Function.comp_def, hy] using hm
  all_goals simp only [List.mem_singleton, forall_eq]
  · exact hK2
  · rw [hxa, hxc, hS]
    ring
  · exact hy.ne
  · intro i e
    obtain ⟨j, rfl⟩ := ρ.symm.surjective i
    by_cases hja : j = a
    · exact Or.inl (by rw [hja])
    by_cases hjc : j = c
    · exact Or.inr (by rw [hjc])
    rw [hxj j hja hjc, hxa, hS] at e
    obtain ⟨h1, -⟩ | ⟨h1, -⟩ := hout j hja hjc
    · linarith [h.strictMono h1]
    · linarith [h.strictMono h1]
  · obtain ⟨d, hd, hd'⟩ := Curve.exists_pos_hasDerivAt_smoothTransition (x := K / 2 / K)
      (by positivity) ((div_lt_one hK).2 hK2.2)
    have h1 : HasDerivAt (fun z => smoothTransition (z / K)) (d * (1 / K)) (K / 2) :=
      HasDerivAt.comp (h₂ := smoothTransition) (K / 2) hd' ((hasDerivAt_id _).div_const K)
    have h2 (i : Fin n) : HasDerivAt (fun z => (storey K X ρ (Equiv.swap a c * ρ) i z).1)
        (deriv (storey K X ρ (Equiv.swap a c * ρ) i) (K / 2)).1 (K / 2) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
        ((h.contDiff i).differentiable (by simp) (K / 2)).hasDerivAt
    have h3 := h2 (ρ.symm a)
    have h4 := h2 (ρ.symm c)
    simp only [hxa, hxc] at h3 h4
    rw [h3.unique ((h1.mul_const _).const_add _), h4.unique ((h1.mul_const _).const_add _)]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · refine ⟨List.pairwise_map.2 (hpl.imp_of_mem fun {i k} hi hk hik => ?_), fun i => ?_⟩
    · rw [(hside i).1.1 hi, (hside k).1.1 hk]
      exact h.strictMono hik
    · obtain ⟨j, rfl⟩ := ρ.symm.surjective i
      rw [List.mem_map_of_injective ρ.symm.injective, (hside j).1.2]
  · refine ⟨List.pairwise_map.2 (hpr.imp_of_mem fun {i k} hi hk hik => ?_), fun i => ?_⟩
    · rw [(hside i).2.1 hi, (hside k).2.1 hk]
      exact h.strictMono hik
    · obtain ⟨j, rfl⟩ := ρ.symm.surjective i
      rw [List.mem_map_of_injective ρ.symm.injective, (hside j).2.2]
  · intro z hz hzK i k e
    obtain ⟨i, rfl⟩ := ρ.symm.surjective i
    obtain ⟨k, rfl⟩ := ρ.symm.surjective k
    have hS2 : smoothTransition (z / K) ≠ 1 / 2 := fun h1 => hzK (by
      have := GaussLinking.eq_one_half_of_smoothTransition_eq h1
      rw [div_eq_iff hK.ne'] at this
      linarith)
    have hS0 := smoothTransition.nonneg (z / K)
    have hS1 := smoothTransition.le_one (z / K)
    have h1 := mul_nonneg hS0 (sub_pos.2 hXac).le
    have h2 := mul_nonneg (sub_nonneg.2 hS1) (sub_pos.2 hXac).le
    refine congrArg ρ.symm ?_
    by_contra hik
    wlog hlt : i < k generalizing i k
    · exact this k i e.symm (Ne.symm hik) ((not_lt.1 hlt).lt_of_ne (Ne.symm hik))
    have h3 := h.strictMono hlt
    have hin (j : Fin n) (hj : j = a ∨ j = c) :
        (storey K X ρ (Equiv.swap a c * ρ) (ρ.symm j) z).1 ∈ Icc (X a) (X c) := by
      obtain rfl | rfl := hj
      · rw [hxa]
        constructor <;> linarith
      · rw [hxc]
        constructor <;> linarith
    by_cases hi : i = a ∨ i = c <;> by_cases hk : k = a ∨ k = c
    · obtain rfl | rfl := hi <;> obtain rfl | rfl := hk
      · exact hik rfl
      · rw [hxa, hxc] at e
        exact hS2 (mul_right_cancel₀ (sub_pos.2 hXac).ne' (by linarith))
      · exact hlt.not_gt hac
      · exact hik rfl
    · obtain ⟨hka, hkc⟩ := not_or.1 hk
      have h4 := hin i hi
      rw [e, hxj k hka hkc] at h4
      obtain ⟨h5, -⟩ | ⟨h5, -⟩ := hout k hka hkc
      · exact h4.1.not_gt (h.strictMono h5)
      · exact h4.2.not_gt (h.strictMono h5)
    · obtain ⟨hia, hic⟩ := not_or.1 hi
      have h4 := hin k hk
      rw [← e, hxj i hia hic] at h4
      obtain ⟨h5, -⟩ | ⟨h5, -⟩ := hout i hia hic
      · exact h4.1.not_gt (h.strictMono h5)
      · exact h4.2.not_gt (h.strictMono h5)
    · obtain ⟨hia, hic⟩ := not_or.1 hi
      obtain ⟨hka, hkc⟩ := not_or.1 hk
      rw [hxj i hia hic, hxj k hka hkc] at e
      exact h3.ne e

/-- One crossing of neighbouring strands has the class of its slab. -/
theorem isPositiveClass_swap {a c : Fin n} {l r : List (Fin n)}
    (hl : List.finRange n = l ++ a :: c :: r) (hf : ∀ {k m : ℕ} {T : FramedTangleB k m},
      (FramedHom.stacking.slabClass ⟨List.replicate l.length s, .box (true, s, s),
        List.replicate r.length s⟩).IsClassOf T → FT.IsMember f T) :
    IsPositiveClass W X s ρ (Equiv.swap a c * ρ) f := fun H _ h => by
  have h0 := h.isPositiveBraid_storey h.height_pos ρ (Equiv.swap a c * ρ)
  have h1 : FT.IsMember f
      (FramedTangleB.graphBraid h0.isGraphBraid (isGraphFraming_zero H) fun _ => s) :=
    hf (FramedHom.stacking.isClassOf_slabClass (FramedTangleB.graphBraid_isBlackboard _ _)
      (isMorseWord_storey_swap hl h0 s))
  exact h1.of_freeEndIsotopic (h0.freeEndIsotopic h _)

/-- The strands of a storey may also be vertical. -/
theorem isPositiveClass_ite {ρ' : Equiv.Perm (Fin n)} (h : IsPositiveClass W X s ρ (ρ' * ρ) f)
    (p : Prop) [Decidable p] :
    IsPositiveClass W X s ρ ((if p then 1 else ρ') * ρ) (if p then 𝟙 _ else f) := by
  split_ifs
  · rw [one_mul]
    exact isPositiveClass_id W X s ρ
  · exact h

/-- **The classes of positive braids** of two or three strands. -/
theorem isPositiveClass_permBraid (hn : n = 2 ∨ n = 3) (W : ℝ) (X : Fin n → ℝ) (s : Bool)
    (ρ σ : Equiv.Perm (Fin n)) : IsPositiveClass W X s ρ (σ * ρ) (permBraid s σ) := by
  obtain rfl | rfl := hn
  · have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = if σ 0 < σ 1 then 1 else Equiv.swap 0 1 := by decide
    have h : IsPositiveClass W X s ρ (Equiv.swap 0 1 * ρ) (fanCrossing s) := by
      refine isPositiveClass_swap (l := []) (r := []) rfl fun {k m T} hT => ?_
      rw [fanCrossing, ← Homfly.crossing_true_eq_braiding]
      have e : FramedHom.stacking.slabClass ⟨[], .box (true, s, s), []⟩ =
        (FramedHom.crossing true s s : FramedHom [s, s] [s, s]) :=
          (FramedHom.strands_nil_tensor _).trans (eq_of_heq (FramedHom.tensor_strands_nil _))
      exact e ▸ hT
    have h1 := isPositiveClass_ite h (σ 0 < σ 1)
    rwa [← hσ σ] at h1
  have hleft (ρ : Equiv.Perm (Fin 3)) :
      IsPositiveClass W X s ρ (Equiv.swap 0 1 * ρ) (fanCrossing s ▷ FT.of [s]) := by
    refine isPositiveClass_swap (l := []) (r := [2]) rfl fun {k m T} hT => ?_
    rw [fanCrossing, ← Homfly.crossing_true_eq_braiding]
    have e : FramedHom.stacking.slabClass ⟨[], .box (true, s, s), [s]⟩ =
      (FramedHom.crossing true s s : FT.of [s, s] ⟶ FT.of [s, s]) ▷ FT.of [s] :=
        FramedHom.strands_nil_tensor _
    exact e ▸ hT
  have hright (ρ : Equiv.Perm (Fin 3)) :
      IsPositiveClass W X s ρ (Equiv.swap 1 2 * ρ) (FT.of [s] ◁ fanCrossing s) := by
    refine isPositiveClass_swap (l := [0]) (r := []) rfl fun {k m T} hT => ?_
    rw [fanCrossing, ← Homfly.crossing_true_eq_braiding]
    have e : FramedHom.stacking.slabClass ⟨[s], .box (true, s, s), []⟩ =
      FT.of [s] ◁ (FramedHom.crossing true s s : FT.of [s, s] ⟶ FT.of [s, s]) :=
        congrArg (FramedHom.tensor (FramedHom.strands [s]))
          (eq_of_heq (FramedHom.tensor_strands_nil _))
    exact e ▸ hT
  -- the places of the strands above the first and above the second storey
  obtain ⟨σ₁, h1⟩ : ∃ σ₁ : Equiv.Perm (Fin 3), σ₁ = if σ 0 < σ 1 then 1 else Equiv.swap 0 1 :=
    ⟨_, rfl⟩
  obtain ⟨σ₂, h2⟩ : ∃ σ₂ : Equiv.Perm (Fin 3),
    σ₂ = (if max (σ 0) (σ 1) < σ 2 then 1 else Equiv.swap 1 2) * σ₁ := ⟨_, rfl⟩
  have h3 : σ = (if min (σ 0) (σ 1) < σ 2 then 1 else Equiv.swap 0 1) * σ₂ := by
    subst h2 h1
    revert σ
    decide
  have h4 : ∀ i k : Fin 3, i < k → σ₁ k < σ₁ i → σ k < σ i := by
    clear h2 h3
    subst h1
    revert σ
    decide
  have h5 : ∀ i k : Fin 3, σ₁ i < σ₁ k → σ₂ k < σ₂ i → σ k < σ i := by
    clear h3 h4
    subst h2 h1
    revert σ
    decide
  have hA := isPositiveClass_ite (hleft ρ) (σ 0 < σ 1)
  have hB := isPositiveClass_ite (hright (σ₁ * ρ)) (max (σ 0) (σ 1) < σ 2)
  have hC := isPositiveClass_ite (hleft (σ₂ * ρ)) (min (σ 0) (σ 1) < σ 2)
  rw [← h1] at hA
  rw [← mul_assoc, ← h2] at hB
  rw [← mul_assoc, ← h3] at hC
  exact hA.comp (hB.comp hC fun i k => h5 (ρ i) (ρ k)) fun i k => h4 (ρ i) (ρ k)

end FurtherTheorems.SLnInjective
