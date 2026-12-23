/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsCrossing

/-!
# The positive braids of permutations as framed tangles

The pictures of the positive braids of permutations are the pictures of framed tangles. The braids
of two strands are members of the identity and of the braiding.

## Main results

* `FurtherTheorems.SLnInjective.isStrandFamily_permBraid`, `braid_eq_iUnion`: the strands of the braid
  of a permutation.
* `FurtherTheorems.SLnInjective.isMember_permBraid_one`, `isMember_permBraid_swap`: the braids of two
  strands.
-/

open Set Skein TangleB CategoryTheory MonoidalCategory Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The strands of the braid of a permutation. -/
theorem isStrandFamily_permBraid {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStrandFamily (fun k t => WebPicture.strandPos n (Fin.rev k) +
      (WebPicture.strandPos n (σ (Fin.rev k)) - WebPicture.strandPos n (Fin.rev k)) *
        smoothTransition ((t + 1) / 2)) (fun k t => (((Fin.rev k : ℕ) : ℝ) + 1) / n * hill t)
      fun _ _ => 0 := by
  have hpos (i : Fin n) : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hinj : Function.Injective (WebPicture.strandPos n) := fun i j h => by
    have h1 := (div_left_inj' (hpos i).ne').1 h
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  have habs (i : Fin n) : |WebPicture.strandPos n i| ≤ 1 := by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [WebPicture.strandPos, abs_div, abs_of_pos (hpos i), div_le_one (hpos i), abs_le]
    constructor <;> linarith
  refine isStrandFamily_strands (fun k => habs _) (fun k => habs _) (fun k => ?_)
    (hinj.comp Fin.rev_injective) (hinj.comp (σ.injective.comp Fin.rev_injective))
    fun k l hkl e => absurd ?_ hkl
  · have h1 : ((Fin.rev k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (Fin.rev k).2
    rw [abs_of_nonneg (by positivity), div_le_one (hpos k)]
    exact h1
  · have h1 := (div_left_inj' (hpos k).ne').1 e
    exact Fin.rev_injective (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))

/-- The picture of the braid of a permutation. -/
theorem braid_eq_iUnion {n : ℕ} (σ : Equiv.Perm (Fin n)) : WebPicture.braid σ = ⋃ k : Fin n,
    strandPicture (fun t => WebPicture.strandPos n (Fin.rev k) +
      (WebPicture.strandPos n (σ (Fin.rev k)) - WebPicture.strandPos n (Fin.rev k)) *
        smoothTransition ((t + 1) / 2)) (fun t => (((Fin.rev k : ℕ) : ℝ) + 1) / n * hill t)
      fun _ => 0 := by
  simp only [← strand_eq]
  exact (Fin.rev_surjective.iUnion_comp fun i : Fin n => WebPicture.strand
    (WebPicture.strandPos n i) (WebPicture.strandPos n (σ i)) (((i : ℕ) + 1) / n)).symm

/-- The places of two strands. -/
theorem strandPos_two : WebPicture.strandPos 2 0 = -1 / 2 ∧ WebPicture.strandPos 2 1 = 1 / 2 := by
  constructor <;> norm_num [WebPicture.strandPos]

/-- The braid of the identity is a member of the identity. -/
theorem isMember_permBraid_one : FT.IsMember (𝟙 (FT.of [false, false]))
    (isStrandFamily_permBraid (1 : Equiv.Perm (Fin 2))).braid := by
  refine isClassOf_strands_of_lt (isStrandFamily_permBraid (1 : Equiv.Perm (Fin 2)))
    fun k l t hkl => ?_
  fin_cases k <;> fin_cases l <;>
    first | exact absurd hkl (by decide) | norm_num [WebPicture.strandPos, Fin.rev]

/-- The other braid of two strands is a member of the braiding. -/
theorem isMember_permBraid_swap {σ : Equiv.Perm (Fin 2)} (hσ : σ ≠ 1) :
    FT.IsMember (β_ (FT.of [false]) (FT.of [false])).hom (isStrandFamily_permBraid σ).braid := by
  have h0 : σ 0 = 1 ∧ σ 1 = 0 := by
    revert σ
    decide
  have H := isStrandFamily_permBraid σ
  have e0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have e1 : Fin.rev (1 : Fin 2) = 0 := rfl
  obtain ⟨r, hr, hS⟩ := Curve.exists_pos_hasDerivAt_smoothTransition (x := 1 / 2) (by norm_num)
    (by norm_num)
  have hS' : HasDerivAt (fun t : ℝ => smoothTransition ((t + 1) / 2)) (r * (1 / 2)) 0 := by
    refine HasDerivAt.comp (h₂ := smoothTransition) (h := fun t : ℝ => (t + 1) / 2) 0 ?_
      (((hasDerivAt_id (0 : ℝ)).add_const 1).div_const 2)
    norm_num at hS ⊢
    exact hS
  have h2 : smoothTransition ((8 * (1 / 2) - 4 + 1) / 2) = 1 / 2 := by
    have e : (8 * (1 / 2) - 4 + 1) / 2 = (1 / 2 : ℝ) := by norm_num
    rw [e, GaussLinking.smoothTransition_one_half]
  have h := isMorseWord_of_two H.isGraphBraid (fun _ => false) (z₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (fun z _ => ?_) ?_
  · have e : (8 : ℝ) * (1 / 2) - 4 = 0 := by norm_num
    have h3 : (strandCurve (fun t => WebPicture.strandPos 2 (Fin.rev 0) +
        (WebPicture.strandPos 2 (σ (Fin.rev 0)) - WebPicture.strandPos 2 (Fin.rev 0)) *
          smoothTransition ((t + 1) / 2)) (fun t => (((Fin.rev (0 : Fin 2) : ℕ) : ℝ) + 1) / 2 *
            hill t) (1 / 2)).2 < (strandCurve (fun t => WebPicture.strandPos 2 (Fin.rev 1) +
        (WebPicture.strandPos 2 (σ (Fin.rev 1)) - WebPicture.strandPos 2 (Fin.rev 1)) *
          smoothTransition ((t + 1) / 2)) (fun t => (((Fin.rev (1 : Fin 2) : ℕ) : ℝ) + 1) / 2 *
            hill t) (1 / 2)).2 := by
      simp only [strandCurve, e, hill_zero, e0, e1]
      norm_num
    rw [decide_eq_true (by exact_mod_cast h3)] at h
    rw [← Homfly.crossing_true_eq_braiding]
    exact (FramedHom.isBlackboardOn_crossing _ false false).isClassOf fun _ hU bU =>
      FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one bU
        (FramedTangleB.graphBraid_isBlackboard _ _) le_rfl
        (hU ▸ TangleB.isMorseWord_crossing _ false false) h
        fun h => absurd h (List.cons_ne_nil _ _)
  · simp only [strandCurve, e0, e1, h0, strandPos_two]
    constructor
    · intro e
      have := GaussLinking.eq_one_half_of_smoothTransition_eq (x := (8 * z - 4 + 1) / 2)
        (by linarith)
      linarith
    · rintro rfl
      rw [h2]
      norm_num
  · rw [(hasDerivAt_strandCurve (H.contDiff 0).1 (H.contDiff 0).2.1 _).deriv,
      (hasDerivAt_strandCurve (H.contDiff 1).1 (H.contDiff 1).2.1 _).deriv]
    have e : 8 * (1 / 2) - 4 = (0 : ℝ) := by norm_num
    rw [e]
    refine neg_lt_neg ?_
    rw [((hS'.const_mul _).const_add _).deriv, ((hS'.const_mul _).const_add _).deriv]
    simp only [e0, e1, h0, strandPos_two]
    linarith

end FurtherTheorems.SLnInjective
