/-
Lemmas only: the values of the turns along a strand and the place of values near the quarter.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.QuarterTurn
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The values along a strand

A periodic logarithm along a lower circle and a logarithm in the coordinates differ by one
constant along a strand.  A twist within a bound of a quarter of its turns has climbed less than
the depth of the spirals.

## Main results

* `FloerTheory.NegativeDefinite.strandValue_sub_eq`: the constant.
* `FloerTheory.NegativeDefinite.mem_Ioo_of_step`: the place.
-/

open scoped Manifold ContDiff Real
open Set Function Manifold Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- **One constant along a strand.** -/
theorem strandValue_sub_eq (F : TriangleFrame S t) (f : C(S, Circle)) {k : Fin (t + 1)}
    {L : C(ℝ, ℝ)} (hLe : ∀ s, Circle.exp (L s) = f (F.lower k (Circle.exp s)))
    (hLp : Periodic L (2 * π)) {γ : ℝ → ℝ} {w W₁ : ℝ} (hγ : ContinuousOn γ (Icc 0 w))
    (hwW : w ≤ W₁) (hW₁ : W₁ < F.radius) {U : ℝ × ℝ → ℝ}
    (hUc : ContinuousOn U {x | |x.2| ≤ W₁})
    (hUe : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x))
    (hmem : ∀ y ∈ Icc 0 w, F.torus (γ y, y) ∈ range (F.lower k)) {y s s₀ : ℝ}
    (hy : y ∈ Icc 0 w) (hs : F.lower k (Circle.exp s) = F.torus (γ y, y))
    (hs₀ : F.lower k (Circle.exp s₀) = F.torus (γ 0, 0)) :
    L s - U (γ y, y) = L s₀ - U (γ 0, 0) := by
  have hemb := (F.lower_isSmoothEmbedding k).isEmbedding
  have hℓ : Continuous (circleDescent (L : ℝ → ℝ)) :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 (by
      rw [show circleDescent (L : ℝ → ℝ) ∘ Circle.exp = L from funext (circleDescent_exp hLp)]
      exact L.continuous)
  have habs : ∀ y' ∈ Icc 0 w, |y'| ≤ W₁ := fun y' hy' => by
    rw [abs_of_nonneg hy'.1]
    exact hy'.2.trans hwW
  choose! z hz using hmem
  have hzc : ContinuousOn z (Icc 0 w) := by
    rw [continuousOn_iff_continuous_domRestrict, hemb.continuous_iff]
    have hT : ContinuousOn (fun y' => F.torus (γ y', y')) (Icc 0 w) := fun y' hy' =>
      ContinuousAt.comp_continuousWithinAt (g := F.torus) (f := fun y' => (γ y', y'))
        (F.torus_isLocalDiffeomorphAt _ (mem_cross.2 (Or.inr ⟨0, by
          simpa using (habs y' hy').trans_lt hW₁⟩))).contMDiffAt.continuousAt
        ((hγ y' hy').prodMk continuousWithinAt_id)
    exact (continuousOn_iff_continuous_domRestrict.1 hT).congr fun y' => (hz _ y'.2).symm
  have hexp : ∀ z, Circle.exp (circleDescent (L : ℝ → ℝ) z) = f (F.lower k z) := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [circleDescent_exp hLp, hLe]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (((hLe s₀).trans (congrArg f hs₀)).trans
    (hUe (γ 0, 0) (habs 0 ⟨le_rfl, hy.1.trans hy.2⟩)).symm)
  have key := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (isPreconnected_Icc (a := 0) (b := w))
    (g₁ := fun y' => circleDescent (L : ℝ → ℝ) (z y'))
    (g₂ := fun y' => U (γ y', y') + n * (2 * π)) (hℓ.comp_continuousOn hzc)
    ((hUc.comp (hγ.prodMk continuousOn_id) habs).add continuousOn_const) (fun y' hy' => ?_)
    (⟨le_rfl, hy.1.trans hy.2⟩ : (0 : ℝ) ∈ Icc 0 w) ?_ hy
  · have e : z y = Circle.exp s := hemb.injective ((hz y hy).trans hs.symm)
    simp only [e, circleDescent_exp hLp] at key
    linarith
  · simp only [comp_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hexp, hz y' hy',
      hUe (γ y', y') (habs y' hy')]
  · have e : z 0 = Circle.exp s₀ :=
      hemb.injective ((hz 0 ⟨le_rfl, hy.1.trans hy.2⟩).trans hs₀.symm)
    simp only [e, circleDescent_exp hLp, hn]

/-- **Values near the quarter are taken on the climb.**  If all levels within `B + 2` of a quarter
of the turns are between the twist at the meridian and at the depth `w`, then at a twist within `B`
of the quarter the step has climbed less than `w`. -/
theorem mem_Ioo_of_step {W w B : ℝ} {N : ℤ} (hW : 0 < W) (hW2 : W < 1 / 2) (hw : 0 < w)
    (hw2 : w ≤ 1 / 2) (hN : N < 0) (hB : 0 ≤ B) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hlev : ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ B + 4 →
      (j : ℝ) ∈ Ioo (e + N * Real.periodicStep 0 (2 * W) id 0)
        (e + N * Real.periodicStep 0 (2 * W) id (-w)))
    {u : ℝ} (hu : |u| ≤ 1 / 2)
    (hval : |N * Real.periodicStep 0 (2 * W) id u - N / 4| ≤ B) : u ∈ Ioo (-w) 0 := by
  obtain ⟨v1, v2⟩ := abs_le.1 hval
  have hN' : (N : ℝ) < 0 := by exact_mod_cast hN
  have hmono : ∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → x ≤ y →
      Real.periodicStep 0 (2 * W) id x ≤ Real.periodicStep 0 (2 * W) id y := fun x y hx hy hxy => by
    rw [periodicStep_id_eq hW hW2 0 (u := x) (by simpa using hx.trans (by linarith)),
      periodicStep_id_eq hW hW2 0 (u := y) (by simpa using hy.trans (by linarith))]
    simp only [Int.cast_zero, sub_zero, zero_add, Real.smoothStep]
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have h1 := hlev ⌈(N : ℝ) / 4 + B + 1⌉ (by
    obtain ⟨a1, a2⟩ := Int.ceil_lt_add_one ((N : ℝ) / 4 + B + 1), Int.le_ceil ((N : ℝ) / 4 + B + 1)
    rw [abs_le]
    constructor <;> linarith)
  have h2 := hlev ⌊(N : ℝ) / 4 - B⌋ (by
    obtain ⟨a1, a2⟩ := Int.lt_floor_add_one ((N : ℝ) / 4 - B), Int.floor_le ((N : ℝ) / 4 - B)
    rw [abs_le]
    constructor <;> linarith)
  have h1' : (N : ℝ) / 4 + B < N * Real.periodicStep 0 (2 * W) id (-w) := by
    linarith [h1.2, Int.le_ceil ((N : ℝ) / 4 + B + 1)]
  have h2' : N * Real.periodicStep 0 (2 * W) id 0 < (N : ℝ) / 4 - B := by
    linarith [h2.1, Int.floor_le ((N : ℝ) / 4 - B)]
  refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
  · have := hmono u (-w) hu (by rw [abs_neg, abs_of_pos hw]; exact hw2) hle
    nlinarith [mul_le_mul_of_nonpos_left this hN'.le]
  · have := hmono 0 u (by simp) hu hle
    nlinarith [mul_le_mul_of_nonpos_left this hN'.le]

end FloerTheory.NegativeDefinite

end
