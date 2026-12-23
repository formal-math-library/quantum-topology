/-
The two fundamental solutions of the figure-eight knot in Laurent series.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEight
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightSeriesValue

/-!
# The two fundamental solutions of the figure-eight knot

The q-series `G⁰` and `G¹` extend to a basis of the solutions of the q-difference equations of the
state integral of the figure-eight knot.  The same series at the negative parameter extend to a
basis of the solutions at `q⁻¹`.  All these Laurent series converge for `0 < |q| < 1`.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.exists_bases_and_values`: the two bases and their values.
-/

noncomputable section

open scoped Matrix

namespace FurtherTheorems.StateIntegral.FigureEight

variable {K : Type*} [Field K] {q : K} {D : NeumannZagierDatum Bool}

/-- Two solutions with a non-zero Casoratian are a basis. -/
theorem linearIndependent_and_span_eq (hD : HasMatrices D) (hq : q ≠ 0)
    {y : Fin 2 → (Bool → ℤ) → K} (hy : ∀ i, y i ∈ solutions D q) (m : ℤ)
    (h : y 0 (pair m 0) * y 1 (pair (m + 1) 0) -
      y 0 (pair (m + 1) 0) * y 1 (pair m 0) ≠ 0) :
    LinearIndependent K y ∧ Submodule.span K (Set.range y) = solutions D q := by
  have hi : LinearIndependent K y := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_two] at hg
    have e (k : ℤ) : g 0 * y 0 (pair k 0) + g 1 * y 1 (pair k 0) = 0 :=
      congrFun hg (pair k 0)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> refine (mul_eq_zero.1 ?_).resolve_right h
    · linear_combination y 1 (pair (m + 1) 0) * e m - y 1 (pair m 0) * e (m + 1)
    · linear_combination y 0 (pair m 0) * e (m + 1) - y 0 (pair (m + 1) 0) * e m
  refine ⟨hi, ?_⟩
  have hf := finrank_solutions hD hq
  have : Module.Finite K (solutions D q) := Module.finite_of_finrank_pos (by rw [hf]; exact two_pos)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hy i
  · rw [finrank_span_eq_card hi, hf, Fintype.card_fin]

theorem casoratian_ne_zero : seriesZero (-1) * seriesOne 0 - seriesZero 0 * seriesOne (-1) ≠ 0 := by
  obtain ⟨w, hw, hw₀⟩ := exists_map_eq_fundamentalMatrix
  have h : seriesZero (-1) * seriesOne 0 - seriesZero 0 * seriesOne (-1) =
      HahnSeries.ofPowerSeries ℤ ℂ w.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hw, fundamentalMatrix, Matrix.det_fin_two_of]
    simp only [Int.reduceNeg, neg_add_cancel]
    ring
  rw [h, Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  intro h0
  have := congrArg PowerSeries.constantCoeff h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hw₀, Matrix.det_fin_two_of, map_zero] at this
  norm_num at this

/-- The solutions at `q⁻¹` are those at `q` at the negative parameters, times a power of `q`. -/
theorem eq_mul_of_line (hD : HasMatrices D) (hq : q ≠ 0) {y y' : (Bool → ℤ) → K}
    (hy : y ∈ solutions D q) (hy' : y' ∈ solutions D q⁻¹)
    (h : ∀ m, y' (pair (-m) 0) = y (pair m 0)) (l : Bool → ℤ) :
    y' (-l) = q ^ (l false * l true) * y l := by
  obtain ⟨h2, h3⟩ := (mem_solutions_iff hD hq).1 hy
  obtain ⟨h2', h3'⟩ := (mem_solutions_iff hD (inv_ne_zero hq)).1 hy'
  have key : ∀ b a, y' (pair (-a) (-b)) = q ^ (a * b) * y (pair a b) := by
    refine int_induction (fun a => ?_) (fun b ih a => ?_) fun b ih a => ?_
    · rw [neg_zero, h, mul_zero, zpow_zero, one_mul]
    · have e1 := h3' (-a) (-(b + 1))
      have e2 := h2 (a - 1) b
      rw [show -(b + 1) + 1 = -b by ring, show -a + 1 = -(a - 1) by ring, ih, ih, inv_zpow,
        zpow_neg, inv_inv] at e1
      rw [sub_add_cancel] at e2
      rw [mul_add, mul_one, zpow_add₀ hq]
      have e3 : q ^ b * q ^ ((a - 1) * b) = q ^ (a * b) := by
        rw [← zpow_add₀ hq]
        ring_nf
      linear_combination e1 - q ^ (a * b) * e2 - y (pair (a - 1) b) * e3
    · have e1 := h2' (-(a + 1)) (-(b + 1))
      have e2 := h3 a b
      rw [show -(b + 1) + 1 = -b by ring, show -(a + 1) + 1 = -a by ring, ih, ih, inv_zpow,
        zpow_neg, inv_inv] at e1
      refine mul_left_cancel₀ (zpow_ne_zero a hq) ?_
      have e3 : q ^ a * q ^ (a * b) = q ^ (a * (b + 1)) := by
        rw [← zpow_add₀ hq]
        ring_nf
      have e4 : q ^ ((a + 1) * (b + 1)) = q ^ (a * (b + 1)) * q ^ (b + 1) := by
        rw [← zpow_add₀ hq]
        ring_nf
      rw [← mul_assoc, e3]
      rw [e4] at e1
      linear_combination e1 - q ^ (a * (b + 1)) * e2
  have e : -l = pair (-l false) (-l true) := by
    funext j
    cases j <;> rfl
  rw [e, key, pair_eta]

/-- **The series `G⁰` and `G¹` extend to bases of the solutions** at `q` and at `q⁻¹`. -/
theorem exists_bases (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      let q : LaurentSeries ℂ := HahnSeries.single 1 1
      (LinearIndependent (LaurentSeries ℂ) W ∧
        Submodule.span (LaurentSeries ℂ) (Set.range W) = solutions D q) ∧
      (LinearIndependent (LaurentSeries ℂ) W' ∧
        Submodule.span (LaurentSeries ℂ) (Set.range W') = solutions D q⁻¹) ∧
      (∀ k, W 0 (pair k 0) = seriesZero k ∧ W 1 (pair k 0) = seriesOne k) ∧
      ∀ i l, W' i (-l) = q ^ (l false * l true) * W i l := by
  have hq : (HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  obtain ⟨y₀, hy₀, h₀⟩ := exists_solution hD hq (f := seriesZero) fun m => by
    rw [← RatFunc.single_zpow]
    exact seriesZero_recursion m
  obtain ⟨y₁, hy₁, h₁⟩ := exists_solution hD hq (f := seriesOne) fun m => by
    rw [← RatFunc.single_zpow]
    exact seriesOne_recursion m
  have neg (f : ℤ → LaurentSeries ℂ)
      (hf : ∀ m, f (m + 1) - (2 - HahnSeries.single m 1) * f m + f (m - 1) = 0) (m : ℤ) :
      f (-(m + 1)) - (2 - (HahnSeries.single 1 1 : LaurentSeries ℂ)⁻¹ ^ m) * f (-m) +
        f (-(m - 1)) = 0 := by
    rw [inv_zpow', ← RatFunc.single_zpow, neg_add, neg_sub', sub_neg_eq_add, ← sub_eq_add_neg]
    linear_combination hf (-m)
  obtain ⟨z₀, hz₀, h₀'⟩ := exists_solution hD (inv_ne_zero hq) (f := fun m => seriesZero (-m))
    (neg _ seriesZero_recursion)
  obtain ⟨z₁, hz₁, h₁'⟩ := exists_solution hD (inv_ne_zero hq) (f := fun m => seriesOne (-m))
    (neg _ seriesOne_recursion)
  refine ⟨![y₀, y₁], ![z₀, z₁], linearIndependent_and_span_eq hD hq
    (Fin.forall_fin_two.2 ⟨hy₀, hy₁⟩) (-1) ?_, linearIndependent_and_span_eq hD (inv_ne_zero hq)
    (Fin.forall_fin_two.2 ⟨hz₀, hz₁⟩) 0 ?_, fun k => ⟨h₀ k, h₁ k⟩, Fin.forall_fin_two.2
    ⟨eq_mul_of_line hD hq hy₀ hz₀ fun m => ?_, eq_mul_of_line hD hq hy₁ hz₁ fun m => ?_⟩⟩
  · have := casoratian_ne_zero
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, h₀, h₁, neg_add_cancel] using this
  · have := neg_ne_zero.2 casoratian_ne_zero
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, h₀', h₁', neg_zero, zero_add, neg_sub,
      mul_comm] using this
  · simp [h₀, h₀']
  · simp [h₁, h₁']

/-- The value of a Laurent series times a power of the variable. -/
theorem hasSum_zpow_mul {z v : ℂ} (hz : z ≠ 0) {x : LaurentSeries ℂ}
    (h : HasSum (fun k : ℤ => x.coeff k * z ^ k) v) (c : ℤ) :
    HasSum (fun k : ℤ => ((HahnSeries.single 1 1 : LaurentSeries ℂ) ^ c * x).coeff k * z ^ k)
      (z ^ c * v) := by
  rw [← (Equiv.addRight c).hasSum_iff]
  refine (h.mul_left (z ^ c)).congr_fun fun k => ?_
  rw [Function.comp_apply, Equiv.coe_addRight, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul,
    add_sub_cancel_right, zpow_add₀ hz]
  ring

/-- The value of a difference of Laurent series. -/
theorem hasSum_sub_laurent {z v w : ℂ} {x y : LaurentSeries ℂ}
    (hx : HasSum (fun k : ℤ => x.coeff k * z ^ k) v)
    (hy : HasSum (fun k : ℤ => y.coeff k * z ^ k) w) :
    HasSum (fun k : ℤ => (x - y).coeff k * z ^ k) (v - w) := by
  refine (hx.sub hy).congr_fun fun k => ?_
  rw [HahnSeries.coeff_sub, sub_mul]

/-- A solution that converges on the line `l = (m, 0)` converges everywhere. -/
theorem summable_of_line (hD : HasMatrices D) {y : (Bool → ℤ) → LaurentSeries ℂ}
    (hy : y ∈ solutions D (HahnSeries.single 1 1 : LaurentSeries ℂ)) {z : ℂ} (hz : z ≠ 0)
    (h : ∀ m, Summable fun k : ℤ => (y (pair m 0)).coeff k * z ^ k) (l : Bool → ℤ) :
    Summable fun k : ℤ => (y l).coeff k * z ^ k := by
  have hq : (HahnSeries.single 1 1 : LaurentSeries ℂ) ≠ 0 := by simp
  obtain ⟨h2, h3⟩ := (mem_solutions_iff hD hq).1 hy
  have key : ∀ b a, Summable fun k : ℤ => (y (pair a b)).coeff k * z ^ k := by
    refine int_induction h (fun b ih a => ?_) fun b ih a => ?_
    · have e : y (pair a (b + 1)) = (HahnSeries.single 1 1 : LaurentSeries ℂ) ^ (-a) *
          (y (pair a b) - y (pair (a - 1) b)) := by
        have := h2 (a - 1) b
        rw [sub_add_cancel] at this
        rw [zpow_neg, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ hq)]
        linear_combination this
      rw [e]
      exact (hasSum_zpow_mul hz (hasSum_sub_laurent (ih a).hasSum (ih (a - 1)).hasSum) _).summable
    · have e : y (pair a b) = y (pair a (b + 1)) -
          (HahnSeries.single 1 1 : LaurentSeries ℂ) ^ (b + 1) * y (pair (a + 1) (b + 1)) := by
        linear_combination h3 a b
      rw [e]
      exact (hasSum_sub_laurent (ih a).hasSum
        (hasSum_zpow_mul hz (ih (a + 1)).hasSum _)).summable
  rw [← pair_eta l]
  exact key _ _

/-- **The two bases and their values** for `0 < |q| < 1`: the functions `G⁰`, `G¹` on the line
`l = (m, 0)`, continued by the equations. -/
theorem exists_bases_and_values (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ,
      let q : LaurentSeries ℂ := HahnSeries.single 1 1
      (LinearIndependent (LaurentSeries ℂ) W ∧
        Submodule.span (LaurentSeries ℂ) (Set.range W) = solutions D q) ∧
      (LinearIndependent (LaurentSeries ℂ) W' ∧
        Submodule.span (LaurentSeries ℂ) (Set.range W') = solutions D q⁻¹) ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → ∃ w : Fin 2 → (Bool → ℤ) → ℂ,
        (∀ k, w 0 (pair k 0) = FigureEightDescendant.gZero z k ∧
          w 1 (pair k 0) = FigureEightDescendant.gOne z k) ∧
        (∀ i a b, w i (pair a b) - w i (pair (a + 1) b) =
          -z ^ (a + 1) * w i (pair (a + 1) (b + 1))) ∧
        (∀ i a b, w i (pair a b) - w i (pair a (b + 1)) =
          -z ^ (b + 1) * w i (pair (a + 1) (b + 1))) ∧
        ∀ i l, HasSum (fun k : ℤ => (W i l).coeff k * z ^ k) (w i l) ∧
          HasSum (fun k : ℤ => (W' i (-l)).coeff k * z ^ k) (z ^ (l false * l true) * w i l) := by
  obtain ⟨W, W', hW, hW', h0, h⟩ := exists_bases hD
  refine ⟨W, W', hW, hW', fun z hz hz1 => ?_⟩
  have hmem (i : Fin 2) : W i ∈ solutions D (HahnSeries.single 1 1 : LaurentSeries ℂ) :=
    hW.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hs (i : Fin 2) (l : Bool → ℤ) : HasSum (fun k : ℤ => (W i l).coeff k * z ^ k)
      (∑' k : ℤ, (W i l).coeff k * z ^ k) := by
    refine (summable_of_line hD (hmem i) hz (fun m => ?_) l).hasSum
    fin_cases i
    · exact ((h0 m).1 ▸ hasSum_seriesZero hz hz1 m).summable
    · exact ((h0 m).2 ▸ hasSum_seriesOne hz hz1 m).summable
  refine ⟨fun i l => ∑' k : ℤ, (W i l).coeff k * z ^ k, fun k => ⟨?_, ?_⟩, fun i a b => ?_,
    fun i a b => ?_, fun i l => ⟨hs i l, ?_⟩⟩
  · simp only [(h0 k).1]
    exact (hasSum_seriesZero hz hz1 k).tsum_eq
  · simp only [(h0 k).2]
    exact (hasSum_seriesOne hz hz1 k).tsum_eq
  · have e := ((mem_solutions_iff hD (by simp)).1 (hmem i)).1 a b
    have h1 := hasSum_zpow_mul hz (hs i (pair (a + 1) (b + 1))) (a + 1)
    rw [show (HahnSeries.single 1 1 : LaurentSeries ℂ) ^ (a + 1) * W i (pair (a + 1) (b + 1)) =
      W i (pair (a + 1) b) - W i (pair a b) by linear_combination e] at h1
    linear_combination h1.unique (hasSum_sub_laurent (hs i _) (hs i _))
  · have e := ((mem_solutions_iff hD (by simp)).1 (hmem i)).2 a b
    have h1 := hasSum_zpow_mul hz (hs i (pair (a + 1) (b + 1))) (b + 1)
    rw [show (HahnSeries.single 1 1 : LaurentSeries ℂ) ^ (b + 1) * W i (pair (a + 1) (b + 1)) =
      W i (pair a (b + 1)) - W i (pair a b) by linear_combination e] at h1
    linear_combination h1.unique (hasSum_sub_laurent (hs i _) (hs i _))
  · rw [h]
    exact hasSum_zpow_mul hz (hs i l) _

end FurtherTheorems.StateIntegral.FigureEight

end
