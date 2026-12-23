/-
The fundamental solutions of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Annihilator
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Symmetry
import Canon.Lemmas.FurtherTheorems.StateIntegral.ScaledPair
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightAngleValues
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightShapes

/-!
# The fundamental solutions of the figure-eight knot

The q-series `G⁰` and `G¹` extend to fundamental solutions of the linear q-difference equations of
the state integral of the figure-eight knot.  Multiplied by `1 - 2 q` they are still a basis of the
solutions, but the state integral does not factorise through them.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.FigureEight.solutions_eq`
* `FurtherTheorems.NeumannZagierIntegral.FigureEight.isFundamentalPair_and_factorizesThrough`
* `FurtherTheorems.NeumannZagierIntegral.FigureEight.exists_isFundamentalPair`
* `FurtherTheorems.NeumannZagierIntegral.FigureEight.exists_not_factorizesThrough_smul`
-/

noncomputable section

open Complex

open scoped Real

namespace FurtherTheorems.NeumannZagierIntegral.FigureEight

open StateIntegral.FigureEight

variable {D : NeumannZagierDatum Bool}

/-- The explicit equations have the same solutions. -/
theorem solutions_eq (hD : HasMatrices D) {K : Type*} [Field K] [Algebra ℂ K] {q : K}
    (hq : q ≠ 0) : StateIntegral.solutions D q = solutions D q := by
  ext y
  rw [mem_solutions_iff hD hq, StateIntegral.FigureEight.mem_solutions_iff hD hq]

/-- Fundamental solutions of the explicit equations are fundamental solutions, and the state
integral over the shapes factorises through them too. -/
theorem isFundamentalPair_and_factorizesThrough (hD : HasMatrices D) {r : ℕ}
    {W W' : Fin r → (Bool → ℤ) → LaurentSeries ℂ} (h : StateIntegral.IsFundamentalPair D W W') :
    IsFundamentalPair D W W' ∧ FactorizesThrough D W W' := by
  have hq : (HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  obtain ⟨hB, hW, hW', a, n, n', x, y, ha, h⟩ := h
  rw [solutions_eq hD hq] at hW
  rw [solutions_eq hD (inv_ne_zero hq)] at hW'
  refine ⟨⟨hW, hW'⟩, factorizesThrough_iff.2 ?_⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨c, x₀, hc, hp⟩ := exists_prefactor_eq hB
  have hc' : c * (4 * π ^ 2) ≠ 0 := mul_ne_zero hc (by simp [hπ])
  refine ⟨(c * (4 * π ^ 2)) • a, fun i => n i - 3, n', fun i => x i + x₀, fun j => y j - x₀,
    (Units.mk0 _ hc' • ha.unit).isUnit, fun τ b l m v hb hv => ?_⟩
  rw [one_smul, ← pow_two] at hb
  have hb₀ : b ≠ 0 := ne_zero_of_re_pos hv.1
  obtain ⟨w, w', hw, hw', e⟩ := h b l m _ (by rw [hb]; exact τ.im_pos)
    ((hasStateIntegral_datum_iff hD).2 (hasStateIntegral_of_hasShapeIntegral hD
      (hasStateIntegral_iff.1 hv)))
  rw [← hb]
  refine ⟨fun i => exp (2 * π * I * b ^ 2 * x₀) * w i,
    fun j => exp (-(2 * π * I) / b ^ 2 * (-x₀ : ℚ)) * w' j, fun i => ?_, fun j => ?_, ?_⟩
  · refine ((hw i).mul_left _).congr_fun fun k => ?_
    rw [mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  · refine ((hw' j).mul_left _).congr_fun fun k => ?_
    rw [mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  · have e := mul_left_cancel₀ (exp_ne_zero _) e
    rw [div_div, div_eq_iff (mul_ne_zero (prefactor_ne_zero hb₀ hB) (by simp [hπ])), hp b hb₀] at e
    rw [e]
    simp only [Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show n i - 3 + n' j = n i + n' j + -3 by ring, zpow_add₀ hb₀ _ (-3)]
    ring

open FigureEightDescendant (gZero gOne)

/-- **The two fundamental solutions of the figure-eight knot**: both in `q` and in `q⁻¹` they extend
the series `G⁰` and `G¹`, and the state integral factorises through them. -/
theorem exists_isFundamentalPair (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      IsFundamentalPair D W W' ∧ FactorizesThrough D W W' ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ (k : ℤ) (i : Fin 2),
        HasSum (fun n : ℤ => (W i (pair k 0)).coeff n * q ^ n) (![gZero q k, gOne q k] i) ∧
        HasSum (fun n : ℤ => (W' i (pair (-k) 0)).coeff n * q ^ n)
          (![gZero q k, gOne q k] i) := by
  obtain ⟨W, W', h, hv⟩ := StateIntegral.FigureEight.exists_isFundamentalPair hD
  obtain ⟨h₁, h₂⟩ := isFundamentalPair_and_factorizesThrough hD h
  exact ⟨W, W', h₁, h₂, hv⟩

/-- **The factorisation restricts the fundamental solutions**: multiplied by `1 - 2 q`, those of the
figure-eight knot are still fundamental solutions, but the state integral does not factorise through
them. -/
theorem exists_not_factorizesThrough_smul (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      let c : LaurentSeries ℂ := 1 - 2 * HahnSeries.single 1 1
      (IsFundamentalPair D W W' ∧ FactorizesThrough D W W') ∧
        IsFundamentalPair D (c • W) W' ∧ ¬ FactorizesThrough D (c • W) W' := by
  obtain ⟨W, W', h₁, h₂, hv⟩ := exists_isFundamentalPair hD
  have hc : (1 - 2 * HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := fun h => by
    simpa [two_mul] using congrArg (fun x => HahnSeries.coeff x 0) h
  refine ⟨W, W', ⟨h₁, h₂⟩, ⟨⟨h₁.1.1.units_smul fun _ => Units.mk0 _ hc, ?_⟩, h₁.2⟩,
    fun ⟨⟨a, n, n', x, y, _, h⟩, _⟩ => ?_⟩
  · exact (congrArg _ (Set.range_smul _ _)).trans
      ((Submodule.span_smul_eq_of_isUnit _ _ hc.isUnit).trans h₁.1.2)
  have hB : D.B.det ≠ 0 := by rw [hD.B]; decide
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨b, k, hb, hb', hq, hk, h0⟩ := exists_sub_ne_zero
  have hb₀ : b ≠ 0 := ne_zero_of_re_pos hb
  obtain ⟨w, w', hw, -, e⟩ := h ⟨b ^ 2, hb'⟩ b _ _ _ (by rw [one_smul, ← pow_two])
    ((hasStateIntegral_prefactor_mul_iff hb₀ hB).2 (hasShapeIntegral_pair hD hb hb' (k := k)
      (k' := 0) hk))
  have hw0 (i : Fin 2) : w i = 0 :=
    eq_zero_of_hasSum_mul hq (hv (1 / 2) (by norm_num) (by norm_num) k i).1 (hw i)
  rw [hq] at e
  simp only [hw0, mul_zero, zero_mul, Finset.sum_const_zero] at e
  exact h0 (by simpa [exp_ne_zero, prefactor_ne_zero hb₀ hB, hπ] using e)

end FurtherTheorems.NeumannZagierIntegral.FigureEight

end
