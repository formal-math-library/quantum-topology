/-
The index of real one-forms with other weights.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SignedTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ShiftFlow

/-!
# The index of real one-forms for other slopes

On a four-manifold with cylindrical ends let the weight of the operator `(d*, d⁺)` on real one-forms
rise slowly in the direction of the time on some of the ends, and not fall.  On each of these the
harmonic functions and one-forms of the slice cross zero between the two weights.  So the index
changes modulo two by the sum of their numbers.

## Main results

* `FurtherProofs.InstantonKnot.HasFormIndex.exists_slopes`: the index for the other slopes.
* `FurtherProofs.InstantonKnot.HasFormIndex.eq_add`: the index modulo two if one end detects
  closed one-forms and the other one closed two-forms.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Set
open FarTopology.InstantonClosed (boundedFlow_self smul_mem_symmOps)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] {κ : Type*} [Fintype κ] {τ : M → ℝ} {Φ : κ → T.End J} {i : ℤ}

/-- **Other slopes.**  If the weight rises slowly in the direction of the time on the ends in `s`,
and falls on the others, then the index of real one-forms is changed modulo two by the numbers of
harmonic forms on the slices of the ends in `s`. -/
theorem HasFormIndex.exists_slopes (hi : HasFormIndex Φ i) (h : IsEndSystem τ Φ) (s : Finset κ)
    [DecidableEq κ] : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ φ (hφ : T.IsExponent φ),
      (∃ R, ∀ k (p : ℝ × (Φ k).Slice), R < (Φ k).sign * p.1 → ∀ j, frameDeriv T.frame j φ
        ((Φ k).map p) = (Pi.single 0 (if k ∈ s then δ else -δ) : Fin 4 → ℝ) j) →
      ((((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
        (T.weightTerm (valueSymbol ℝ) hφ)).toLinearMap.index : ℤ) : ZMod 2) =
          i + ∑ k ∈ s, ((Φ k).frame.harmonicRank : ZMod 2) := by
  obtain ⟨δ₀, hδ₀, hi⟩ := hi
  have hσ (a : PiLp 2 fun _ : Fin 4 => ℝ) :
      (consForm 3 ℝ).symm (valueSymbol ℝ 0 a) = (consForm 3 ℝ).symm a := by
    rw [valueSymbol_zero]
    rfl
  have hs := inner_sliceSymbol isDiracSymbol_valueSymbol hσ consForm_symm_valueSymbol
  have hcl := sliceSymbol_sliceSymbol isDiracSymbol_valueSymbol hσ consForm_symm_valueSymbol
  have hβ (k : κ) := isParallelSymbol_hessianSymbol (trivial (Φ k).frame ℝ)
  have hF (k : κ) := (Φ k).isSliceBundle_forms ((Φ k).isIdentification_trivial ℝ)
  choose m hm hD using fun k => (hβ k).exists_isSliceOperator_add_smul hs hcl
  choose μ hμ hf using fun k => (hβ k).exists_boundedFlow_eq_finrank_ker hs hcl
  obtain ⟨ε, hε, hε0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT
    (lt_min (hm k) (hμ k))).and (Ioo_mem_nhdsGT hδ₀)).exists
  refine ⟨ε, hε0.1, fun δ hδ hδε φ hφ ⟨R, hR⟩ => ?_⟩
  have hδk (k : κ) : δ < min (m k) (μ k) := hδε.trans (hε k).2
  let c (k : κ) : ℝ := if k ∈ s then δ else -δ
  have hc (k : κ) : |c k| = δ := by
    by_cases hk : k ∈ s <;> simp [c, hk, abs_of_pos hδ]
  choose b hb hbD using fun k => hD k (c k) (abs_pos.1 (hδ.trans_eq (hc k).symm))
    ((hc k).trans_lt ((hδk k).trans_le (min_le_left _ _)))
  choose b' hb' hbD' using fun k => hD k (-δ) (neg_ne_zero.2 hδ.ne')
    (((abs_neg δ).trans (abs_of_pos hδ)).trans_lt ((hδk k).trans_le (min_le_left _ _)))
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT
    (lt_min (hb k) (hb' k))).and self_mem_nhdsWithin).exists
  have h1 : 0 < max R 3 := lt_max_of_lt_right three_pos
  have h2 (k : κ) (p : ℝ × (Φ k).Slice) (hp : max R 3 < (Φ k).sign * p.1) (j : Fin 4) :
      frameDeriv T.frame j φ ((Φ k).map p) = (Pi.single 0 (c k) : Fin 4 → ℝ) j :=
    hR k p ((le_max_left _ _).trans_lt hp) j
  have h3 (k : κ) (p : ℝ × (Φ k).Slice) (hp : max R 3 < (Φ k).sign * p.1) (j : Fin 4) :
      frameDeriv T.frame j (fun x => -δ * signedTime τ Φ x) ((Φ k).map p) =
        (Pi.single 0 (-δ) : Fin 4 → ℝ) j := by
    rw [h.isExponent_signedTime.frameDeriv_const_mul,
      h.frameDeriv_signedTime k ((le_max_right _ _).trans_lt hp), ← smul_eq_mul, ← Pi.smul_apply,
      ← Pi.single_smul, smul_eq_mul, mul_one]
  have hψ := h.isExponent_signedTime.const_mul (-δ)
  obtain ⟨-, h4⟩ := hi δ hδ (hδε.trans hε0.2) _ hψ ⟨max R 3, h3⟩
  -- The operators on the slices are `H - δ` and `H + c k`.
  have h5 := (trivial T ℝ).isParallelSymbol_valueSymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_valueSymbol h hF
    (fun k => (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial ℝ)) hσ hβ
    consForm_symm_valueSymbol (T.isLayered_weightTerm hψ _ τ) (T.isLayered_weightTerm hφ _ τ)
    (isEndOperator_weightTerm h h1 hF hσ hβ consForm_symm_valueSymbol hψ (c := fun _ => -δ) h3)
    (isEndOperator_weightTerm h h1 hF hσ hβ consForm_symm_valueSymbol hφ (c := c) h2) h1
    (fun k => (hbD' k).mono (le_of_lt hr0) ((hr k).2.le.trans (min_le_right _ _)))
    (fun k => (hbD k).mono (le_of_lt hr0) ((hr k).2.le.trans (min_le_left _ _))) hr0
    (fun k => (hβ k).isExtension_add_smul (-δ)) fun k => (hβ k).isExtension_add_smul (c k)
  choose σ hσ1 hσ2 using fun k => show ∃ s : ℤ, (s : ℝ) = (Φ k).sign ∧ (s : ZMod 2) = 1 by
    obtain h6 | h6 := mul_self_eq_one_iff.1 (Φ k).sign_mul_self
    · exact ⟨1, by rw [h6, Int.cast_one], Int.cast_one⟩
    · exact ⟨-1, by rw [h6, Int.cast_neg, Int.cast_one], by decide⟩
  have h6 : ((((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
      (T.weightTerm (valueSymbol ℝ) hφ)).toLinearMap.index - i : ℤ) : ℝ) =
        ((∑ k ∈ s, σ k * (Φ k).frame.harmonicRank : ℤ) : ℝ) := by
    rw [← h4, h5, Int.cast_sum, ← Finset.sum_subset s.subset_univ fun k _ hk => ?_]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [show c k = δ from if_pos hk, hf k δ ⟨hδ, ((hδk k).trans_le (min_le_right _ _)).le⟩, ← hσ1]
      exact (Int.cast_mul _ _).symm
    · rw [show c k = -δ from if_neg hk, boundedFlow_self ((hβ k).compactResolvent
        (isDiracSymbol_of_skew hs hcl) hs (B := 0) fun f g => by simp)
          (smul_mem_symmOps (fun _ _ => rfl) _), Int.cast_zero, mul_zero]
  have h7 := congrArg (Int.cast : ℤ → ZMod 2) (Int.cast_injective h6)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, hσ2, one_mul, Int.cast_natCast] at h7
  exact sub_eq_iff_eq_add'.1 h7

/-- **The index of real one-forms** of a manifold with two ends `p`, which detects closed one-forms,
and `q`, which detects closed two-forms: the harmonic forms are counted at `p` if it comes in and at
`q` if it goes out. -/
theorem HasFormIndex.eq_add [ConnectedSpace M] (hi : HasFormIndex Φ i) (h : IsEndSystem τ Φ)
    {p q : κ} (hpq : p ≠ q) (hk : ∀ k, k = p ∨ k = q) (hc : ∀ k, ConnectedSpace (Φ k).Slice)
    (h1 : (Φ p).DetectsOneForms) (h2 : (Φ q).DetectsTwoForms) :
    (i : ZMod 2) = (if (Φ p).sign = -1 then ((Φ p).frame.harmonicRank : ZMod 2) else 0) +
      if (Φ q).sign = 1 then ((Φ q).frame.harmonicRank : ZMod 2) else 0 := by
  classical
  let s : Finset κ := {k | k = p ∧ (Φ k).sign = -1 ∨ k = q ∧ (Φ k).sign = 1}
  obtain ⟨δ₀, hδ₀, h3⟩ := hi.exists_slopes h s
  obtain ⟨δ₁, hδ₁, h4⟩ := h.exists_bijective_weightTerm hpq hk hc h1 h2 ℝ
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ hδ₁)
  have h6 := h3 δ hδ (hδ'.trans_le (min_le_left _ _)) _
    ((h.isExponent_timeDifference p q).const_mul (-δ)) ⟨3, fun k P hP j => by
      rw [(h.isExponent_timeDifference p q).frameDeriv_const_mul,
        h.frameDeriv_timeDifference p q k hP]
      have h5 : (({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k) * (Φ k).sign =
          if k ∈ s then -1 else 1 := by
        rcases hk k with rfl | rfl <;> rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h | h
        all_goals
          simp [s, hpq, hpq.symm, h]
          try norm_num
      rw [h5, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp⟩
  have h7 := h4 δ hδ (hδ'.trans_le (min_le_right _ _))
  have h8 := h6.symm.trans (congrArg (Int.cast : ℤ → ZMod 2)
    (LinearEquiv.index_eq_zero (e := LinearEquiv.ofBijective _ h7)))
  rw [Int.cast_zero] at h8
  rw [CharTwo.add_eq_zero.1 h8, Finset.sum_filter,
    Fintype.sum_eq_add p q hpq fun k hk' => ((hk k).elim hk'.1 hk'.2).elim]
  simp [hpq, hpq.symm]

end FurtherProofs.InstantonKnot
