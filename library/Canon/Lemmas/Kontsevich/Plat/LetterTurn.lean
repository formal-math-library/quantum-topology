/-
The holonomy of the half turn of a letter of a braid word in hierarchical position.
-/
import Canon.Lemmas.Kontsevich.Plat.HalfTurn
import Canon.Lemmas.Kontsevich.Plat.HierParameters
import Canon.Lemmas.Kontsevich.Plat.WordModel

/-!
# The half turn of a letter in hierarchical position

In the middle third of the heights of a letter `(p, b)` of a braid word the strands at the
places `p` and `p + 1` make half a turn about their midpoint (`Kontsevich.Plat.letterMove`).
For the hierarchical parameters `x j = ε ^ (N - 1 - j)`, `δ p = ε ^ (N - p)` the radius of the
turn is `ε ^ 2` times the distance of the midpoint to the origin, and the other strands are at
least half that distance away.  So the holonomy of the middle third is asymptotically equal, as
`ε → 0`, to the exponential of `± π i` times the scaled chord of the two strands.

## Main statements

* `Kontsevich.Plat.hierBase_eq_pow_mul`, `Kontsevich.Plat.hierBase_le_sq_mul_of_lt`,
  `Kontsevich.Plat.hierBase_le_mul_of_lt`: the hierarchical base points compared.
* `Kontsevich.Plat.asympEq_slabHol_letter_turn`: the holonomy of the middle third of a letter.
-/

open MeasureTheory Set Filter Topology KZAssociator StrandChord StrandChord.ChordAlgebra
  StrandChord.CompletedChordAlgebra Braid

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

section Hier

variable {N : ℕ}

/-- A hierarchical base point is a power of `ε` times any later one. -/
theorem hierBase_eq_pow_mul (ε : ℝ) {k j : Fin N} (h : k ≤ j) :
    hierBase N ε k = ε ^ (j.val - k.val) * hierBase N ε j := by
  have hj := j.isLt
  have hk : k.val ≤ j.val := h
  rw [hierBase, hierBase, ← pow_add]
  congr 1
  omega

/-- The hierarchical base points before the place `p` are at most `ε ^ 2` times the base point
of the place `p + 1`. -/
theorem hierBase_le_sq_mul_of_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : Fin (N - 1))
    {k : Fin N} (hk : k.val < p.val) :
    hierBase N ε k ≤ ε ^ 2 * hierBase N ε ⟨p.val + 1, by omega⟩ := by
  rw [hierBase_eq_pow_mul ε (k := k) (j := ⟨p.val + 1, by omega⟩)
    (Fin.le_def.2 (by simp only; omega))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hε.le hε1 (by simp only; omega)) (hierBase_pos hε _).le

/-- The hierarchical base point of the place `p + 1` is at most `ε` times the base points of
the places after it. -/
theorem hierBase_le_mul_of_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : Fin (N - 1))
    {k : Fin N} (hk : p.val + 1 < k.val) :
    hierBase N ε ⟨p.val + 1, by omega⟩ ≤ ε * hierBase N ε k := by
  rw [hierBase_eq_pow_mul ε (k := ⟨p.val + 1, by omega⟩) (j := k)
    (Fin.le_def.2 (by simp only; omega))]
  refine mul_le_mul_of_nonneg_right ?_ (hierBase_pos hε _).le
  calc ε ^ (k.val - (p.val + 1)) ≤ ε ^ 1 :=
        pow_le_pow_of_le_one hε.le hε1 (by omega)
    _ = ε := pow_one ε

end Hier

/-- The sum of the multiples by `c` of the chords of the two orders of a pair of different
edges is the scaled chord joining the two edges. -/
private theorem smul_chordLetter_add_swap (c : ℂ) {n : ℕ} {e f : Fin n} (h : e ≠ f) :
    c • chordLetter n (e, f) + c • chordLetter n (f, e) = chordPart ℂ c e f := by
  rw [← smul_add, chordLetter_add_chordLetter_swap h]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_chordPart, coe_chordPart, one_smul]

/-- **The half turn of a letter.**  Let the strands of a family of pictures be at the places
of the hierarchical configuration, the strand `σ k` at the place `k`, and follow, at the heights
of the middle third of the window `[t₀, t₁]`, the move of the letter `a = (p, b)`.  Then the
holonomy of the middle third, for the chords scaled by `1 / (2 π i)`, is asymptotically equal to
the exponential of `π i`, for `b = true`, or `-π i` times the scaled chord of the strands at
the places `p` and `p + 1`. -/
theorem asympEq_slabHol_letter_turn {N : ℕ} (up : Fin N → Bool) (lo hi : Fin N → ℝ → ℝ)
    (pos : Fin N → ℝ → ℝ → ℂ) (σ : Equiv.Perm (Fin N)) (a : Fin (N - 1) × Bool) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁)
    (hpos : ∀ᶠ ε in 𝓝[>] 0, ∀ k : Fin N,
      ∀ t ∈ Ioo (t₀ + (t₁ - t₀) / 3) (t₁ - (t₁ - t₀) / 3),
        pos (σ k) ε t = letterMove (hierBase N ε) (hierRadius N ε) a
          (BraidGroup.adjSwap N a.1 k) ((t₁ - t) / (t₁ - t₀))) :
    AsympEq (degreePart ℂ (Fin N))
      (slabHol (fun q => kzScalar • chordLetter N q)
        (fun q ε => (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).form q)
        (fun _ => t₁ - (t₁ - t₀) / 3) (fun _ => t₀ + (t₁ - t₀) / 3))
      fun _ => expS (edgePairChord σ a.1)
        (if a.2 then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I)) := by
  obtain ⟨p, b⟩ := a
  have hw : 0 < t₁ - t₀ := sub_pos.2 ht
  -- the local depth and the angle
  have hsc : ContDiff ℝ ∞ fun t : ℝ => (t₁ - t) / (t₁ - t₀) :=
    (contDiff_const.sub contDiff_id).div_const _
  have hθc : ContDiff ℝ ∞ fun t : ℝ => turnAngle b (3 * ((t₁ - t) / (t₁ - t₀)) - 1) :=
    (contDiff_turnAngle b).comp ((contDiff_const.mul hsc).sub contDiff_const)
  set θ : ℝ → ℝ := fun t => turnAngle b (3 * ((t₁ - t) / (t₁ - t₀)) - 1) with hθ
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθc.differentiable (by simp)).differentiableAt.hasDerivAt
  have hθ'c : Continuous (deriv θ) := hθc.continuous_deriv (by simp)
  have hsmono : ∀ {t t' : ℝ}, t ≤ t' → (t₁ - t') / (t₁ - t₀) ≤ (t₁ - t) / (t₁ - t₀) :=
    fun h => div_le_div_of_nonneg_right (by linarith) hw.le
  -- the values of the angle at the two ends
  have hθa : θ (t₁ - (t₁ - t₀) / 3) = 0 := by
    refine turnAngle_of_nonpos b ?_
    have e : (t₁ - (t₁ - (t₁ - t₀) / 3)) / (t₁ - t₀) = 1 / 3 := by
      field_simp
      ring
    rw [e]
    norm_num
  have hθb : θ (t₀ + (t₁ - t₀) / 3) = if b then -Real.pi else Real.pi := by
    have e : (t₁ - (t₀ + (t₁ - t₀) / 3)) / (t₁ - t₀) = 2 / 3 := by
      field_simp
      ring
    have h1 : (1 : ℝ) ≤ 3 * (2 / 3) - 1 := by norm_num
    show turnAngle b (3 * ((t₁ - (t₀ + (t₁ - t₀) / 3)) / (t₁ - t₀)) - 1) = _
    rw [e]
    cases b
    · simpa using turnAngle_false_of_one_le h1
    · simpa using turnAngle_true_of_one_le h1
  have hab : t₀ + (t₁ - t₀) / 3 ≤ t₁ - (t₁ - t₀) / 3 := by linarith
  -- the angle is monotone
  have hsign : (∀ t ∈ Icc (t₀ + (t₁ - t₀) / 3) (t₁ - (t₁ - t₀) / 3), 0 ≤ deriv θ t) ∨
      ∀ t ∈ Icc (t₀ + (t₁ - t₀) / 3) (t₁ - (t₁ - t₀) / 3), deriv θ t ≤ 0 := by
    have hT : ∀ {t t' : ℝ}, t ≤ t' →
        Real.smoothTransition (3 * ((t₁ - t') / (t₁ - t₀)) - 1) ≤
          Real.smoothTransition (3 * ((t₁ - t) / (t₁ - t₀)) - 1) := fun h =>
      Real.smoothTransition.monotone (by linarith [hsmono h])
    cases b
    · refine Or.inr fun t _ => Antitone.deriv_nonpos fun t t' h => ?_
      show turnAngle false _ ≤ turnAngle false _
      simp only [turnAngle, cond_false]
      exact mul_le_mul_of_nonneg_left (hT h) Real.pi_pos.le
    · refine Or.inl fun t _ => Monotone.deriv_nonneg fun t t' h => ?_
      show turnAngle true _ ≤ turnAngle true _
      simp only [turnAngle, cond_true]
      have := mul_le_mul_of_nonneg_left (hT h) Real.pi_pos.le
      linarith
  have hV : ∫ s in (t₀ + (t₁ - t₀) / 3)..(t₁ - (t₁ - t₀) / 3), |deriv θ s| ≤ Real.pi := by
    rw [integral_abs_eq_abs_sub hθd hθ'c hab hsign, hθa, hθb]
    cases b
    · simp [abs_of_pos Real.pi_pos]
    · simp [abs_of_pos Real.pi_pos]
  -- the turn
  have hT : ∀ᶠ ε in 𝓝[>] 0, (PictureFamily.pic ⟨N, up, lo, hi, pos⟩ ε).IsTurnOn
      (σ (lowerPlace p)) (σ (upperPlace p)) (Ioo (t₀ + (t₁ - t₀) / 3) (t₁ - (t₁ - t₀) / 3))
      ((hierBase N ε (upperPlace p) - hierRadius N ε p : ℝ) : ℂ) (hierRadius N ε p : ℂ)
      (-(hierRadius N ε p : ℂ)) θ (deriv θ) (hierRadius N ε p)
      (hierBase N ε (upperPlace p) / 2) := by
    filter_upwards [hpos, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε hε2
    have hε0 : 0 < ε := hε2.1
    have hX : 0 < hierBase N ε (upperPlace p) := hierBase_pos hε0 _
    have hδ : hierRadius N ε p = ε ^ 2 * hierBase N ε (upperPlace p) :=
      hierRadius_eq_mul_succ ε p
    have hδ0 : 0 < hierRadius N ε p := hierRadius_pos hε0 p
    have hsq : ε ^ 2 < 1 / 4 := by nlinarith [hε2.2]
    have hdepth : ∀ t ∈ Ioo (t₀ + (t₁ - t₀) / 3) (t₁ - (t₁ - t₀) / 3),
        1 / 3 ≤ (t₁ - t) / (t₁ - t₀) ∧ (t₁ - t) / (t₁ - t₀) ≤ 2 / 3 := fun t ht' => by
      rw [le_div_iff₀ hw, div_le_iff₀ hw]
      constructor <;> linarith [ht'.1, ht'.2]
    refine
      { isOpen := isOpen_Ioo
        ne := σ.injective.ne (lowerPlace_ne_upperPlace p)
        pos_fst := fun t ht' => ?_
        pos_snd := fun t ht' => ?_
        still := fun (g : Fin N) hge hgf => ?_
        hasDerivAt := hθd
        continuous := hθ'c
        radius_ne := fun h => ?_
        norm_fst_le := ?_
        norm_snd_le := ?_
        radius_lt := ?_ }
    · have hk : BraidGroup.adjSwap N p (lowerPlace p) = upperPlace p := by
        rw [adjSwap_eq_swap, Equiv.swap_apply_left]
      show pos (σ (lowerPlace p)) ε t = _
      rw [hε (lowerPlace p) t ht', hk,
        letterMove_right_of_le_two_thirds _ _ (p, b) (k := upperPlace p) rfl (hdepth t ht').2]
      push_cast
      ring
    · have hk : BraidGroup.adjSwap N p (upperPlace p) = lowerPlace p := by
        rw [adjSwap_eq_swap, Equiv.swap_apply_right]
      have hbase := base_succ_eq_add_slideLength (hierBase N ε) (hierRadius N ε) p
      show pos (σ (upperPlace p)) ε t = _
      rw [hε (upperPlace p) t ht', hk,
        letterMove_left_of_third_le _ _ (p, b) (k := lowerPlace p) rfl (hdepth t ht').1]
      have hbase' : hierBase N ε (upperPlace p) =
          hierBase N ε (lowerPlace p) + slideLength (hierBase N ε) (hierRadius N ε) p +
            2 * hierRadius N ε p := hbase
      rw [hbase']
      push_cast
      ring
    · -- the other strands stand at their places
      have hgl : σ.symm g ≠ lowerPlace p := fun h => hge (by rw [← h, Equiv.apply_symm_apply])
      have hgu : σ.symm g ≠ upperPlace p := fun h => hgf (by rw [← h, Equiv.apply_symm_apply])
      have hvl : (σ.symm g).val ≠ p.val := fun h => hgl (Fin.ext h)
      have hvu : (σ.symm g).val ≠ p.val + 1 := fun h => hgu (Fin.ext h)
      have hk : BraidGroup.adjSwap N p (σ.symm g) = σ.symm g := by
        rw [adjSwap_eq_swap, Equiv.swap_apply_of_ne_of_ne hgl hgu]
      refine ⟨(hierBase N ε (σ.symm g) : ℂ), ?_, fun t ht' => ?_⟩
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rcases Nat.lt_or_gt_of_ne hvl with hlt | hgt
        · have h1 := hierBase_le_sq_mul_of_lt hε0 (by linarith [hε2.2]) p hlt
          have h1' : hierBase N ε (σ.symm g) ≤ ε ^ 2 * hierBase N ε (upperPlace p) := h1
          have h2 : hierBase N ε (upperPlace p) / 2 ≤
              -(hierBase N ε (σ.symm g) - (hierBase N ε (upperPlace p) - hierRadius N ε p)) := by
            rw [hδ]
            nlinarith
          exact h2.trans (neg_le_abs _)
        · have hgt' : p.val + 1 < (σ.symm g).val := by omega
          have h1 := hierBase_le_mul_of_lt hε0 (by linarith [hε2.2]) p hgt'
          have h1' : hierBase N ε (upperPlace p) ≤ ε * hierBase N ε (σ.symm g) := h1
          have hg0 : 0 < hierBase N ε (σ.symm g) := hierBase_pos hε0 _
          have h2 : hierBase N ε (upperPlace p) / 2 ≤
              hierBase N ε (σ.symm g) - (hierBase N ε (upperPlace p) - hierRadius N ε p) := by
            nlinarith [hε2.2]
          exact h2.trans (le_abs_self _)
      · show pos g ε t = _
        have h3 := hε (σ.symm g) t ht'
        rw [Equiv.apply_symm_apply, hk] at h3
        rw [h3, letterMove_other _ _ (p, b) hvl hvu]
    · have h2 := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.neg_re] at h2
      linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    · rw [hδ]
      nlinarith
  -- the ratio of the radius and the distance of the other strands
  have hκ : (fun ε => ((hierRadius N ε p /
      (hierBase N ε (upperPlace p) / 2 - hierRadius N ε p) : ℝ) : ℂ)) ∈ negligible := by
    refine mem_negligible_of_le (α := 2) (C := 4) two_pos ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε2
    have hε0 : 0 < ε := hε2.1
    have hX : 0 < hierBase N ε (upperPlace p) := hierBase_pos hε0 _
    have hδ : hierRadius N ε p = ε ^ 2 * hierBase N ε (upperPlace p) :=
      hierRadius_eq_mul_succ ε p
    have hsq : ε ^ 2 < 1 / 4 := by nlinarith [hε2.2]
    have hE : 0 < ε ^ 2 := pow_pos hε0 2
    have hden : 0 < hierBase N ε (upperPlace p) / 2 - hierRadius N ε p := by
      rw [hδ]
      nlinarith
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hierRadius_pos hε0 p).le hden.le),
      Real.rpow_two, div_le_iff₀ hden, hδ]
    nlinarith [mul_nonneg (mul_nonneg hE.le hX.le) (by linarith : (0 : ℝ) ≤ 1 - 4 * ε ^ 2)]
  have hα : ∀ᶠ ε : ℝ in 𝓝[>] 0, θ (t₁ - (t₁ - t₀) / 3) - θ (t₀ + (t₁ - t₀) / 3) =
      if b then Real.pi else -Real.pi := Eventually.of_forall fun _ => by
    rw [hθa, hθb]
    cases b <;> simp
  have key := asympEq_slabHol_of_isTurnOn_of_angle ⟨N, up, lo, hi, pos⟩
    (fun q => kzScalar • chordLetter N q) (V := fun _ => Real.pi) hT
    (Eventually.of_forall fun _ => ⟨hab, subset_rfl⟩) (Eventually.of_forall fun _ => hV)
    (const_mem_tempered _) hκ hα
  have e1 : kzScalar • chordLetter N (σ (lowerPlace p), σ (upperPlace p)) +
      kzScalar • chordLetter N (σ (upperPlace p), σ (lowerPlace p)) = edgePairChord σ p :=
    smul_chordLetter_add_swap kzScalar (σ.injective.ne (lowerPlace_ne_upperPlace p))
  have e2 : (((if b then Real.pi else -Real.pi : ℝ) : ℂ)) * Complex.I =
      if b then (Real.pi : ℂ) * Complex.I else -((Real.pi : ℂ) * Complex.I) := by
    cases b <;> simp
  rw [e1, e2] at key
  exact key

end Plat

end Kontsevich

end
