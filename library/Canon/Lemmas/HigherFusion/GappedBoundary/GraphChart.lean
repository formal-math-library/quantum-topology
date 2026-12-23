import Canon.Lemmas.HigherFusion.GappedBoundary.HalfSpaceChart

/-!
# Charts which are graphs of functions on `ℝ³`

The graph of a smooth family of functions on `ℝ³` with a field of bases is a chart.  A nowhere
downward vector field `u` on `ℝ³` has a field of bases, scaled along the axes, whose first two
vectors are orthogonal to `u` and whose last one is a multiple of `u`.

## Main definitions

* `HigherFusion.fieldBasis α β γ u`: the basis of a vector.
* `HigherFusion.BdryChart.graphOf`: the chart of a function.

## Main results

* `HigherFusion.linearIndependent_fieldBasis`, `HigherFusion.dot_fieldBasis`
* `HigherFusion.BdryChart.isCell_graphOf`: the chart of a function is a cell.
-/

open CategoryTheory Bundle Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherBord CobordismProgram CobordismProgram.Fold

/-- The Euclidean length of a vector of `ℝ³`. -/
def fieldNorm (u : Fin 3 → ℝ) : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)

/-- The basis of a vector `u`: the images of two coordinate vectors under the reflection taking
the last one to the direction of `u`, scaled by `α` and `β` along the axes, and `γ • u`. -/
def fieldBasis (α β γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![α * (fieldNorm u ^ 2 + fieldNorm u * u 2 - u 0 ^ 2), -(α * (u 0 * u 1)),
      -(β * (u 0 * (u 2 + fieldNorm u)))],
    ![-(α * (u 0 * u 1)), α * (fieldNorm u ^ 2 + fieldNorm u * u 2 - u 1 ^ 2),
      -(β * (u 1 * (u 2 + fieldNorm u)))],
    γ • u]

/-- The square of the length. -/
theorem fieldNorm_sq (u : Fin 3 → ℝ) : fieldNorm u ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- A vector that does not point down is longer than minus its height. -/
theorem fieldNorm_add_pos {u : Fin 3 → ℝ} (hu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ 0 < u 2) :
    0 < u 2 + fieldNorm u := by
  have h : 0 ≤ fieldNorm u := Real.sqrt_nonneg _
  have hsq := fieldNorm_sq u
  by_contra hle
  push Not at hle
  have h0 : u 0 ^ 2 + u 1 ^ 2 ≤ 0 := by nlinarith
  rcases hu with hu | hu | hu
  · nlinarith [sq_pos_iff.2 hu, sq_nonneg (u 1)]
  · nlinarith [sq_pos_iff.2 hu, sq_nonneg (u 0)]
  · linarith

/-- The basis of a vector that does not point down is a basis. -/
theorem linearIndependent_fieldBasis {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {u : Fin 3 → ℝ} (hu : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ 0 < u 2) :
    LinearIndependent ℝ (fieldBasis α β γ u) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hN := fieldNorm_add_pos hu
  have hsq := fieldNorm_sq u
  have hNp : 0 < fieldNorm u := by
    refine Real.sqrt_pos.2 ?_
    rcases hu with hu | hu | hu
    · nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), mul_self_pos.2 hu]
    · nlinarith [sq_nonneg (u 0), sq_nonneg (u 2), mul_self_pos.2 hu]
    · nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), mul_pos hu hu]
  have h₀ := congrFun hg 0
  have h₁ := congrFun hg 1
  have h₂ := congrFun hg 2
  simp [fieldBasis, Fin.sum_univ_three] at h₀ h₁ h₂
  set N := fieldNorm u
  have hQ : 0 < u 0 ^ 2 / α + u 1 ^ 2 / α + u 2 ^ 2 / β := by
    have e₀ := div_nonneg (sq_nonneg (u 0)) hα.le
    have e₁ := div_nonneg (sq_nonneg (u 1)) hα.le
    have e₂ := div_nonneg (sq_nonneg (u 2)) hβ.le
    rcases hu with hu | hu | hu
    · have := div_pos (sq_pos_iff.2 hu) hα; linarith
    · have := div_pos (sq_pos_iff.2 hu) hα; linarith
    · have := div_pos (pow_pos hu 2) hβ; linarith
  have hg₂ : g 2 = 0 := by
    have e : g 2 * γ * (u 0 ^ 2 / α + u 1 ^ 2 / α + u 2 ^ 2 / β) = 0 := by
      field_simp
      linear_combination (β * u 0) * h₀ + (β * u 1) * h₁ + (α * u 2) * h₂
        - (α * β) * (g 0 * u 0 + g 1 * u 1) * hsq
    simpa [hγ.ne', hQ.ne'] using e
  have hS : g 0 * u 0 + g 1 * u 1 = 0 := by
    have e : β * (u 2 + N) * (g 0 * u 0 + g 1 * u 1) = 0 := by
      rw [hg₂] at h₂
      linear_combination -h₂
    simpa [hβ.ne', hN.ne'] using e
  have hc : α * (N * (u 2 + N)) ≠ 0 := (mul_pos hα (mul_pos hNp hN)).ne'
  have hg₀ : g 0 = 0 := by
    have e : g 0 * (α * (N * (u 2 + N))) = 0 := by
      rw [hg₂] at h₀
      linear_combination h₀ + α * u 0 * hS
    simpa [hc] using e
  have hg₁ : g 1 = 0 := by
    have e : g 1 * (α * (N * (u 2 + N))) = 0 := by
      rw [hg₂] at h₁
      linear_combination h₁ + α * u 1 * hS
    simpa [hc] using e
  intro i
  fin_cases i <;> assumption

/-- The first two vectors of the basis are orthogonal to `u`, if it is horizontal or the scalings
agree, and the last one is a multiple of it. -/
theorem dot_fieldBasis (α β γ : ℝ) (u : Fin 3 → ℝ) (h : (α - β) * u 2 = 0) :
    ∑ i, u i * fieldBasis α β γ u 0 i = 0 ∧ ∑ i, u i * fieldBasis α β γ u 1 i = 0 ∧
      ∑ i, u i * fieldBasis α β γ u 2 i = γ * fieldNorm u ^ 2 := by
  have hsq := fieldNorm_sq u
  simp [fieldBasis, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination α * u 0 * hsq + u 0 * (u 2 + fieldNorm u) * h
  · linear_combination α * u 1 * hsq + u 1 * (u 2 + fieldNorm u) * h
  · linear_combination -γ * hsq

/-- The basis depends continuously on the scalings and the vector. -/
theorem continuous_fieldBasis :
    Continuous fun q : ℝ × ℝ × ℝ × (Fin 3 → ℝ) => fieldBasis q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> (simp [fieldBasis, fieldNorm]; fun_prop)

namespace BdryChart

variable {k : Fin 3 → ℕ}

/-- The chart of a smooth family of functions on `ℝ³`: their graphs, with a field of bases. -/
def graphOf (h : ℝ × (Fin 3 → ℝ) → ℝ) (hh : ContDiff ℝ ∞ h)
    (b : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (hb : Continuous b)
    (hli : ∀ q, LinearIndependent ℝ (b q)) : BdryChart 2 0 where
  pos q := (fun _ => h q, q.2)
  coord q := q.2.2
  basis := b
  contDiff_pos := (contDiff_pi.2 fun _ => hh).prodMk contDiff_snd
  contDiff_coord := contDiff_snd.comp contDiff_snd
  coord_pos _ := rfl
  continuous_basis := hb
  linearIndependent_basis := hli

variable {h : ℝ × (Fin 3 → ℝ) → ℝ} {hh : ContDiff ℝ ∞ h}
  {b : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} {hb : Continuous b}
  {hli : ∀ q, LinearIndependent ℝ (b q)} {g : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The derivative of the chart of a function with gradient `g`. -/
theorem deriv_graphOf
    (hg : ∀ τ p v, HasDerivAt (fun ε : ℝ => h (τ, p + ε • v)) (∑ i, g τ p i * v i) 0)
    (τ : ℝ) (p v : Fin 3 → ℝ) :
    (graphOf h hh b hb hli).deriv (τ, p) v = (fun _ => ∑ i, g τ p i * v i, v) := by
  refine deriv_apply_eq _ ?_
  exact (hasDerivAt_pi.2 fun _ => hg τ p v).prodMk
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)

/-- The chart of a function is a cell when its zeros avoid the cuts in the direction `0`, its
gradient there has a horizontal component inside the other cuts, and the first two vectors of
the basis are orthogonal to the gradient while the last one is not. -/
theorem isCell_graphOf {J J' : ∀ i, IntSimplex (k i) 0}
    (hg : ∀ τ p v, HasDerivAt (fun ε : ℝ => h (τ, p + ε • v)) (∑ i, g τ p i * v i) 0)
    (h₀ : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ box J J' τ,
      intA J J' τ 0 j ≤ p 0 → p 0 ≤ intB J J' τ 0 j → h (τ, p) ≠ 0)
    (h₁ : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ box J J' τ, h (τ, p) = 0 →
      intA J J' τ 1 j ≤ p 1 → p 1 ≤ intB J J' τ 1 j → g τ p 0 ≠ 0)
    (h₂ : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ box J J' τ, h (τ, p) = 0 →
      intA J J' τ 2 j ≤ p 2 → p 2 ≤ intB J J' τ 2 j → g τ p 0 ≠ 0 ∨ g τ p 1 ≠ 0)
    (hw : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ box J J' τ, h (τ, p) = 0 →
      ∑ i, g τ p i * b (τ, p) 0 i = 0 ∧ ∑ i, g τ p i * b (τ, p) 1 i = 0 ∧
        0 < ∑ i, g τ p i * b (τ, p) 2 i) :
    (graphOf h hh b hb hli).IsCell J J' where
  isBounded := by
    let lo : Fin 3 → ℝ := fun i =>
      min ((J i).a 0 (ExtSimplex.vertex 0)) ((J' i).a 0 (ExtSimplex.vertex 0))
    let hi : Fin 3 → ℝ := fun i =>
      max ((J i).b (Fin.last _) (ExtSimplex.vertex 0)) ((J' i).b (Fin.last _) (ExtSimplex.vertex 0))
    obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := lo) (b := hi))).exists_bound_of_continuousOn hh.continuous.continuousOn
    refine ⟨max R 0, fun τ hτ p hp => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun _ => ?_⟩
    refine (hR (τ, p) ⟨hτ, fun i => ?_, fun i => ?_⟩).trans (le_max_left _ _)
    · have := (hp i).1
      simp only [intA, graphOf] at this
      have e₁ := mul_le_mul_of_nonneg_left (min_le_left ((J i).a 0 (ExtSimplex.vertex 0))
        ((J' i).a 0 (ExtSimplex.vertex 0))) (sub_nonneg.2 hτ.2)
      have e₂ := mul_le_mul_of_nonneg_left (min_le_right ((J i).a 0 (ExtSimplex.vertex 0))
        ((J' i).a 0 (ExtSimplex.vertex 0))) hτ.1
      simp only [lo]
      linarith
    · have := (hp i).2
      simp only [intB, graphOf] at this
      have e₁ := mul_le_mul_of_nonneg_left (le_max_left ((J i).b (Fin.last _) (ExtSimplex.vertex 0))
        ((J' i).b (Fin.last _) (ExtSimplex.vertex 0))) (sub_nonneg.2 hτ.2)
      have e₂ := mul_le_mul_of_nonneg_left (le_max_right
        ((J i).b (Fin.last _) (ExtSimplex.vertex 0))
        ((J' i).b (Fin.last _) (ExtSimplex.vertex 0))) hτ.1
      simp only [hi]
      linarith
  cut i j τ hτ p hp _ _ t := ⟨t, fun m _ => by rw [deriv_graphOf hg]⟩
  wall τ hτ p hp hx := ⟨b (τ, p) 2, by
    rw [deriv_graphOf hg]
    exact (hw τ hτ p hp hx).2.2.ne'⟩
  cut_wall i j τ hτ p hp hx := by
    fin_cases i
    · exact fun ha hb' => absurd hx (h₀ j τ hτ p hp ha hb')
    · intro ha hb'
      refine ⟨Pi.single 0 1, ?_, fun m hm => ?_⟩ <;> rw [deriv_graphOf hg]
      · simpa [Pi.single_apply] using h₁ j τ hτ p hp hx ha hb'
      · fin_cases m <;> simp_all
    · intro ha hb'
      rcases h₂ j τ hτ p hp hx ha hb' with h' | h'
      · refine ⟨Pi.single 0 1, ?_, fun m hm => ?_⟩ <;> rw [deriv_graphOf hg]
        · simpa [Pi.single_apply] using h'
        · fin_cases m <;> simp_all
      · refine ⟨Pi.single 1 1, ?_, fun m hm => ?_⟩ <;> rw [deriv_graphOf hg]
        · simpa [Pi.single_apply] using h'
        · fin_cases m <;> simp_all
  inward τ hτ p hp hx a := by
    obtain ⟨e₀, e₁, e₂⟩ := hw τ hτ p hp hx
    have hf : ∀ i, ((graphOf h hh b hb hli).frame (τ, p) i).1 0 =
        ∑ m, g τ p m * b (τ, p) i m := fun i => by
      rw [frame, deriv_graphOf hg]
      rfl
    have hsum : (∑ i, a i • (graphOf h hh b hb hli).frame (τ, p) i).1 0 =
        a 2 * ∑ m, g τ p m * b (τ, p) 2 m := by
      rw [Prod.fst_sum, Finset.sum_apply]
      refine (Fintype.sum_eq_single (2 : Fin 3) fun i hi => ?_).trans ?_
      · rw [Prod.smul_fst, Pi.smul_apply, hf, smul_eq_mul]
        fin_cases i
        · exact (congrArg _ e₀).trans (mul_zero _)
        · exact (congrArg _ e₁).trans (mul_zero _)
        · exact absurd rfl hi
      · rw [Prod.smul_fst, Pi.smul_apply, hf, smul_eq_mul]
    rw [hsum, sign_mul, sign_pos e₂, mul_one]
    rfl

end BdryChart

end HigherFusion
