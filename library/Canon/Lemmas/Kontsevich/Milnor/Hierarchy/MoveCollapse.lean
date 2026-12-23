/-
The sum over the chords of the kernel of the move of a mark.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MoveKernel
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigMeasurable
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.WordProduct
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.WordSplit
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges

/-!
# The sum of the kernel of the move of a mark

The kernel `StringPicture.moveKernel` of the move of the mark `a` down its edge `e`, integrated
over the decreasing heights of the remaining chords and summed over the remaining words and over
the chords `q` with a foot on `e`, is the integrand of the hierarchy: the sum over the other edge
`f` of the chord of the sign of `f` times the form of `(e, f)` times the difference of the
Kontsevich integrals with the mark `a` and a new mark on `f` at the same height, in the two
orders (`StringPicture.sum_integral_moveKernel`).
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} {N : StringPicture m}

/-- The square of the sign of an edge is one. -/
theorem dir_mul_self (N : StringPicture m) (e : Fin N.c) : N.dir e * N.dir e = 1 := by
  unfold dir
  split_ifs <;> norm_num

/-- The kernel of the move of a mark vanishes at the heights outside the move. -/
theorem moveKernel_of_notMem (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (μ : Fin n → Fin N.c × ℝ)
    (a : Fin n) (e : Fin N.c) {t' t s : ℝ} (hs : s ∉ Ioo t' t) (q : Fin N.c × Fin N.c)
    (w' : Fin d → Fin N.c × Fin N.c) (τ' : Fin d → ℝ) :
    N.moveKernel ℓ μ a e t' t q s w' τ' = 0 := by
  classical
  unfold moveKernel
  by_cases h : q.1 < q.2 ∧ ∀ j, (w' j).1 < (w' j).2
  · have h0 : ∀ β : Bool, ¬ ((bif β then q.2 else q.1) = e ∧ t' < s ∧ s < t) :=
      fun β hβ => hs ⟨hβ.2.1, hβ.2.2⟩
    simp only [h0, if_false, Finset.sum_const_zero, mul_zero, ite_self]
  · rw [if_neg h]

open Classical in
/-- The integral of the kernel of the move of a mark over the decreasing heights of the
remaining chords. -/
theorem setIntegral_moveKernel (hN : N.IsCutOff) (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (e : Fin N.c) {t' t s : ℝ} (hs : s ∈ Ioo t' t)
    {q : Fin N.c × Fin N.c} (hq : q.1 < q.2) {w' : Fin d → Fin N.c × Fin N.c}
    (hw' : ∀ j, (w' j).1 < (w' j).2) :
    ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' =
      N.dir q.1 * N.dir q.2 * ((wordSign N.up w' : ℤ) : ℂ) *
        (if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) *
        ∑ β : Bool, if (bif β then q.2 else q.1) = e then
          -N.dir e *
            ((∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.wordIntegrand w' τ' *
                ℓ (N.cfgClass w' τ' (Fin.insertNth a.succ (bif β then q.1 else q.2, s)
                  (Function.update μ a (e, s))))) -
              ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.wordIntegrand w' τ' *
                ℓ (N.cfgClass w' τ' (Fin.insertNth a.castSucc (bif β then q.1 else q.2, s)
                  (Function.update μ a (e, s)))))
        else 0 := by
  have hWI : IntegrableOn (N.wordIntegrand w') {τ' : Fin d → ℝ | StrictAnti τ'} :=
    (N.integrable_wordIntegrand hN.integrable_form fun j => (hw' j).ne).integrableOn
  have hI : ∀ ν : Fin (n + 1) → Fin N.c × ℝ,
      IntegrableOn (fun τ' => N.wordIntegrand w' τ' * ℓ (N.cfgClass w' τ' ν))
        {τ' : Fin d → ℝ | StrictAnti τ'} :=
    fun ν => N.integrableOn_wordIntegrand_mul_apply_cfgClass ℓ hWI ν
  have hK : ∀ τ', N.moveKernel ℓ μ a e t' t q s w' τ' =
      ∑ β : Bool, if (bif β then q.2 else q.1) = e then
        (N.dir q.1 * N.dir q.2 * ((wordSign N.up w' : ℤ) : ℂ) *
          (if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) * -N.dir e) *
          (N.wordIntegrand w' τ' *
              ℓ (N.cfgClass w' τ' (Fin.insertNth a.succ (bif β then q.1 else q.2, s)
                (Function.update μ a (e, s)))) -
            N.wordIntegrand w' τ' *
              ℓ (N.cfgClass w' τ' (Fin.insertNth a.castSucc (bif β then q.1 else q.2, s)
                (Function.update μ a (e, s)))))
      else 0 := by
    intro τ'
    unfold moveKernel
    have hqw : q.1 < q.2 ∧ ∀ j, (w' j).1 < (w' j).2 := ⟨hq, hw'⟩
    rw [if_pos hqw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : (bif β then q.2 else q.1) = e
    · have hβ' : (bif β then q.2 else q.1) = e ∧ t' < s ∧ s < t := ⟨hβ, hs.1, hs.2⟩
      rw [if_pos hβ', if_pos hβ]
      ring
    · have hβ' : ¬ ((bif β then q.2 else q.1) = e ∧ t' < s ∧ s < t) := fun h => hβ h.1
      rw [if_neg hβ', if_neg hβ, mul_zero]
  simp only [hK]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : (bif β then q.2 else q.1) = e
    · simp only [if_pos hβ]
      rw [integral_const_mul, integral_sub (hI _) (hI _)]
      ring
    · simp only [if_neg hβ, integral_zero, mul_zero]
  · intro β _
    by_cases hβ : (bif β then q.2 else q.1) = e
    · simp only [if_pos hβ]
      exact ((hI _).sub (hI _)).const_mul _
    · simp only [if_neg hβ]
      exact integrable_zero _ _ _

open Classical in
/-- The sum over the chords and the remaining words of the integrals of the kernel of the move
of a mark is the integral of the hierarchy. -/
theorem sum_integral_moveKernel (hN : N.IsCutOff) (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (e : Fin N.c) {t' t : ℝ}
    (ht' : t' ∈ Icc (N.lo e) (N.hi e)) (ht : t ∈ Icc (N.lo e) (N.hi e)) (htt : t' ≤ t)
    (hΨ : ∀ (q : Fin N.c × Fin N.c) (w' : Fin d → Fin N.c × Fin N.c),
      Integrable fun p : ℝ × (Fin d → ℝ) => N.moveKernel ℓ μ a e t' t q p.1 w' p.2) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
        ∑ q : Fin N.c × Fin N.c, ∑ w' : Fin d → Fin N.c × Fin N.c,
          ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' =
      -∫ s in t'..t, ∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f s then
          N.dir f * N.form (e, f) s *
            (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
              N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))))
        else 0 := by
  -- the inner integrals are integrable in the height of the chord
  have hint_s : ∀ (q : Fin N.c × Fin N.c) (w' : Fin d → Fin N.c × Fin N.c),
      Integrable fun s : ℝ =>
        ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' := by
    intro q w'
    have h := (hΨ q w').restrict (s := (univ : Set ℝ) ×ˢ {τ' : Fin d → ℝ | StrictAnti τ'})
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h.integral_prod_left
  -- the value at one height
  have hpt : ∀ s : ℝ, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∑ q : Fin N.c × Fin N.c, ∑ w' : Fin d → Fin N.c × Fin N.c,
        ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' =
      (Ioo t' t).indicator (fun s => -∑ f : Fin N.c,
        if f ≠ e ∧ N.Alive f s then
          N.dir f * N.form (e, f) s *
            (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
              N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))))
        else 0) s := by
    intro s
    by_cases hs : s ∈ Ioo t' t
    · rw [indicator_of_mem hs]
      have hal : N.Alive e s := ⟨lt_of_le_of_lt ht'.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
      -- the difference of the two marked integrals
      have hΔ : ∀ f : Fin N.c,
          N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
            N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))) =
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d * ∑ w' : Fin d → Fin N.c × Fin N.c,
            if ∀ j, (w' j).1 < (w' j).2 then ((wordSign N.up w' : ℤ) : ℂ) *
              ((∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.wordIntegrand w' τ' *
                  ℓ (N.cfgClass w' τ' (Fin.insertNth a.succ (f, s)
                    (Function.update μ a (e, s))))) -
                ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.wordIntegrand w' τ' *
                  ℓ (N.cfgClass w' τ' (Fin.insertNth a.castSucc (f, s)
                    (Function.update μ a (e, s)))))
            else 0 := by
        intro f
        unfold markedFn
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun w' _ => ?_
        split_ifs
        · rw [mul_sub]
        · rw [sub_zero]
      -- the sum over the remaining words, for one chord
      have hq : ∀ q : Fin N.c × Fin N.c, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
          ∑ w' : Fin d → Fin N.c × Fin N.c,
            ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' =
          if q.1 < q.2 then
            ∑ β : Bool, if (bif β then q.2 else q.1) = e then
              N.dir q.1 * N.dir q.2 * (if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) *
                (-N.dir e *
                  (N.markedFn ℓ d (Fin.insertNth a.succ (bif β then q.1 else q.2, s)
                      (Function.update μ a (e, s))) -
                    N.markedFn ℓ d (Fin.insertNth a.castSucc (bif β then q.1 else q.2, s)
                      (Function.update μ a (e, s)))))
            else 0
          else 0 := by
        intro q
        by_cases hq : q.1 < q.2
        · rw [if_pos hq]
          have h1 : ∀ w' : Fin d → Fin N.c × Fin N.c,
              ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' =
              ∑ β : Bool, if (bif β then q.2 else q.1) = e then
                (if ∀ j, (w' j).1 < (w' j).2 then
                  N.dir q.1 * N.dir q.2 *
                    (if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) * -N.dir e *
                    (((wordSign N.up w' : ℤ) : ℂ) *
                      ((∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.wordIntegrand w' τ' *
                          ℓ (N.cfgClass w' τ' (Fin.insertNth a.succ (bif β then q.1 else q.2, s)
                            (Function.update μ a (e, s))))) -
                        ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.wordIntegrand w' τ' *
                          ℓ (N.cfgClass w' τ'
                            (Fin.insertNth a.castSucc (bif β then q.1 else q.2, s)
                              (Function.update μ a (e, s))))))
                else 0)
              else 0 := by
            intro w'
            by_cases hw' : ∀ j, (w' j).1 < (w' j).2
            · rw [setIntegral_moveKernel hN ℓ μ a e hs hq hw', Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              by_cases hβ : (bif β then q.2 else q.1) = e
              · rw [if_pos hβ, if_pos hβ, if_pos hw']
                ring
              · rw [if_neg hβ, if_neg hβ, mul_zero]
            · have h0 : ∀ τ', N.moveKernel ℓ μ a e t' t q s w' τ' = 0 := by
                intro τ'
                unfold moveKernel
                have hqw : ¬ (q.1 < q.2 ∧ ∀ j, (w' j).1 < (w' j).2) := fun h => hw' h.2
                rw [if_neg hqw]
              simp only [h0, integral_zero, if_neg hw', ite_self, Finset.sum_const_zero]
          simp only [h1]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          by_cases hβ : (bif β then q.2 else q.1) = e
          · simp only [if_pos hβ]
            rw [hΔ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w' _ => ?_
            by_cases hw' : ∀ j, (w' j).1 < (w' j).2
            · rw [if_pos hw', if_pos hw']
              ring
            · rw [if_neg hw', if_neg hw']
              simp only [mul_zero]
          · simp only [if_neg hβ, Finset.sum_const_zero, mul_zero]
        · rw [if_neg hq]
          have h0 : ∀ (w' : Fin d → Fin N.c × Fin N.c) (τ' : Fin d → ℝ),
              N.moveKernel ℓ μ a e t' t q s w' τ' = 0 := by
            intro w' τ'
            unfold moveKernel
            have hqw : ¬ (q.1 < q.2 ∧ ∀ j, (w' j).1 < (w' j).2) := fun h => hq h.1
            rw [if_neg hqw]
          simp only [h0, integral_zero, Finset.sum_const_zero, mul_zero]
      rw [Finset.mul_sum]
      simp only [hq]
      rw [sum_pairs_sum_foot_eq_sum_ne (fun q f =>
        N.dir q.1 * N.dir q.2 * (if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) *
          (-N.dir e *
            (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
              N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))))))
        e, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : f = e
      · have h1 : ¬ (f ≠ e) := not_not.2 hf
        have h2 : ¬ (f ≠ e ∧ N.Alive f s) := fun h => h.1 hf
        rw [if_neg h1, if_neg h2, neg_zero]
      · have h1 : f ≠ e := hf
        rw [if_pos h1]
        have hd := N.dir_mul_self e
        by_cases hef : e < f
        · rw [if_pos hef]
          dsimp only
          by_cases hfa : N.Alive f s
          · have h2 : f ≠ e ∧ N.Alive f s := ⟨hf, hfa⟩
            have h3 : N.Alive e s ∧ N.Alive f s := ⟨hal, hfa⟩
            rw [if_pos h2, if_pos h3]
            linear_combination (-(N.dir f * N.form (e, f) s *
              (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
                N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s)
                  (Function.update μ a (e, s)))))) * hd
          · have h2 : ¬ (f ≠ e ∧ N.Alive f s) := fun h => hfa h.2
            have h3 : ¬ (N.Alive e s ∧ N.Alive f s) := fun h => hfa h.2
            rw [if_neg h2, if_neg h3, mul_zero, zero_mul, neg_zero]
        · rw [if_neg hef]
          dsimp only
          by_cases hfa : N.Alive f s
          · have h2 : f ≠ e ∧ N.Alive f s := ⟨hf, hfa⟩
            have h3 : N.Alive f s ∧ N.Alive e s := ⟨hfa, hal⟩
            rw [if_pos h2, if_pos h3, N.form_swap e f s]
            linear_combination (-(N.dir f * N.form (e, f) s *
              (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
                N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s)
                  (Function.update μ a (e, s)))))) * hd
          · have h2 : ¬ (f ≠ e ∧ N.Alive f s) := fun h => hfa h.2
            have h3 : ¬ (N.Alive f s ∧ N.Alive e s) := fun h => hfa h.1
            rw [if_neg h2, if_neg h3, mul_zero, zero_mul, neg_zero]
    · rw [indicator_of_notMem hs]
      simp only [moveKernel_of_notMem ℓ μ a e hs, integral_zero, Finset.sum_const_zero, mul_zero]
  calc ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
        ∑ q : Fin N.c × Fin N.c, ∑ w' : Fin d → Fin N.c × Fin N.c,
          ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ'
      = ∫ s, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
          ∑ q : Fin N.c × Fin N.c, ∑ w' : Fin d → Fin N.c × Fin N.c,
            ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, N.moveKernel ℓ μ a e t' t q s w' τ' := by
        rw [integral_const_mul]
        congr 1
        rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun w' _ => hint_s q w']
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_finsetSum _ fun w' _ => hint_s q w']
    _ = ∫ s, (Ioo t' t).indicator (fun s => -∑ f : Fin N.c,
          if f ≠ e ∧ N.Alive f s then
            N.dir f * N.form (e, f) s *
              (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
                N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))))
          else 0) s := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = -∫ s in t'..t, ∑ f : Fin N.c,
          if f ≠ e ∧ N.Alive f s then
            N.dir f * N.form (e, f) s *
              (N.markedFn ℓ d (Fin.insertNth a.succ (f, s) (Function.update μ a (e, s))) -
                N.markedFn ℓ d (Fin.insertNth a.castSucc (f, s) (Function.update μ a (e, s))))
          else 0 := by
        rw [integral_indicator measurableSet_Ioo, integral_neg,
          intervalIntegral.integral_of_le htt, integral_Ioc_eq_integral_Ioo]

end StringPicture

end Milnor

end Kontsevich

end
