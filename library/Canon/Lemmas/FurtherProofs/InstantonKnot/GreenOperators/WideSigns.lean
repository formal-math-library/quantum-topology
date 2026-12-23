/-
Coherent signs of operators on a strip with walls in thin layers.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowSigned
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripWalls

/-!
# Signs on a strip with walls

The operators `d/dt - i d/ds` with bounded terms on the strip `[0, 1] × ℝ` have coherent signs.  The
strip becomes wider, with walls in thin layers at both sides.  Then the operators on the wide strip
have coherent signs, too, and operators with clocks and further unknowns keep their signs.

## Main definition

* `FurtherProofs.InstantonKnot.IsWidened`: a term on the wide strip.

## Main results

* `FurtherProofs.InstantonKnot.isWidened_pageStripTerm`: potentials with walls.
* `FurtherProofs.InstantonKnot.exists_isGreenLine_widened`: **signs on the wide strip.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory ContinuousLinearMap
open FloerAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {d : ℕ}

/-- The term `b` on the strip `[α, β] × ℝ` is the sum of walls off `[0, 1] × ℝ`, which move slowly,
and of a bounded term near the term `b₀` on `[0, 1] × ℝ`. -/
def IsWidened (K κ r A L α β : ℝ) (b₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)
    (b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β) : Prop :=
  ∃ (B : Fin d → Set ℝ) (m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ)
    (e : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β),
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) ∧ (∀ t, ‖e t‖ ≤ A) ∧
        (∀ t x, ‖changeInterval α β 0 1 (e t (changeInterval 0 1 α β x)) - b₀ t x‖ ≤
          A * L * ‖x‖) ∧ b = sliceTerm α β (wallField m c) + e

private theorem changeInterval_self (f : IntervalFunctions d 0 1) :
    changeInterval 0 1 0 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeInterval (α := 0) (β := 1) f, ae_restrict_mem measurableSet_Icc]
    with s h1 hs
  rw [h1, indicator_of_mem hs]

/-- Potentials on `[0, 1] × ℝ` with walls. -/
theorem isWidened_pageStripTerm {K κ r A L α β : ℝ} {B : Fin d → Set ℝ}
    {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ} (hα : α ∈ Icc (-L) 0) (hβ : β ∈ Icc 1 (1 + L))
    (hw : ∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j))
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hS : ‖S‖ + Real.pi ≤ A) :
    IsWidened K κ r A L α β (pageStripTerm 0 1 S)
      (sliceTerm α β (wallField m c) + pageStripTerm α β S) := by
  have hI : Icc (0 : ℝ) 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  have h0 := Real.pi_pos
  have h1 : intervalMass α β ∈ Icc 0 (Real.pi / 2) := by
    refine ⟨div_nonneg h0.le (by linarith [hα.2, hβ.1]), ?_⟩
    rw [intervalMass, div_le_div_iff₀ (by linarith [hα.2, hβ.1]) two_pos]
    nlinarith [hα.2, hβ.1]
  have h2 : |intervalMass 0 1 - intervalMass α β| ≤ Real.pi * L := by
    have h3 : intervalMass 0 1 = Real.pi / 2 := by simp [intervalMass]
    rw [h3, abs_of_nonneg (sub_nonneg.2 h1.2), intervalMass, sub_le_iff_le_add,
      ← sub_le_iff_le_add', le_div_iff₀ (by linarith [hα.2, hβ.1])]
    have h4 : β - α ≤ 1 + 2 * L := by linarith [hα.1, hβ.2]
    have h5 : 1 ≤ β - α := by linarith [hα.2, hβ.1]
    have h6 : 0 ≤ L := by linarith [hα.1, hα.2]
    nlinarith [mul_nonneg h0.le h6, mul_nonneg h0.le (sub_nonneg.2 h4),
      mul_nonneg (mul_nonneg h0.le h6) (sub_nonneg.2 h5)]
  refine ⟨B, m, m', c, c', pageStripTerm α β S, hw, fun t => ?_, fun t x => ?_, rfl⟩
  · refine ((pageStripTerm α β S).norm_coe_le_norm t).trans
      ((BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans ?_)
    rw [abs_of_nonneg h1.1]
    linarith [h1.2]
  · have h3 : changeInterval α β 0 1 (pageStripTerm α β S t (changeInterval 0 1 α β x)) -
        pageStripTerm 0 1 S t x = (intervalMass 0 1 - intervalMass α β) • x := by
      simp only [pageStripTerm_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, changeInterval_changeInterval hI,
        changeInterval_self, sub_smul]
      abel
    rw [h3, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right ?_ ?_)) (norm_nonneg x)
    · linarith [norm_nonneg S]
    · linarith [hα.1, hα.2]

/-- Walls vanish on `[0, 1] × ℝ`. -/
private theorem ae_sliceTerm_eq_zero {K κ r α β : ℝ} {B : Fin d → Set ℝ}
    {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
    (hw : ∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) (t : ℝ)
    (f : IntervalFunctions d α β) : ∀ᵐ s ∂volume.restrict (Icc α β), s ∈ Icc (0 : ℝ) 1 →
      sliceTerm α β (wallField m c) t f s = 0 := by
  have h1 := coeFn_fibreMul (p := 2) (timeSlice (wallField m c) t) f
  filter_upwards [h1] with s h1 hs
  refine h1.trans ?_
  have h2 (j : Fin d) := ((hw j).isThinWall t).page hs
  simp only [timeSlice_apply] at h2
  rw [timeSlice_apply, wallField_apply]
  ext j
  simp [wallMap_apply, h2]

private theorem isSlowSum_of_isWidened {K κ r C A ε L α β : ℝ}
    {b₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (hα : α ∈ Icc (-L) 0) (hβ : β ∈ Icc 1 (1 + L))
    (h : ∀ {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ},
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ∀ τ ∈ Icc (0 : ℝ) 1,
        IsSlowTerm (intervalInverse α β) (intervalInverse 0 1) C ε
          (τ • sliceTerm α β (wallField m c)) (τ • sliceTerm α β (wallField m' c')))
    {A' : ℝ} (hA : 2 * A ≤ A') (hL : L ≤ 1) (hε : A * L ≤ ε) (hb : IsWidened K κ r A L α β b₀ b) :
    IsSlowSum (intervalInverse α β) (intervalInverse 0 1) (changeInterval 0 1 α β)
      (changeInterval α β 0 1) C A' ε b₀ b := by
  obtain ⟨B, m, m', c, c', e, hw, he, heb, rfl⟩ := hb
  have hI : Icc 0 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (he 0)
  have h1 : (changeInterval 0 1 α β : IntervalFunctions d 0 1 →L[ℝ] _) ∘L intervalInverse 0 1 ∘L
      changeInterval α β 0 1 = intervalInverse 0 1 :=
    ContinuousLinearMap.ext (changeInterval_intervalInverse hI)
  have h2 (t : ℝ) (x : IntervalFunctions d 0 1) :
      ‖changeInterval α β 0 1 (e t (changeInterval 0 1 α β x))‖ ≤ A * ‖x‖ := by
    have h3 := (changeInterval 0 1 α β).le_of_opNorm_le norm_changeInterval_le x
    have h4 := (changeInterval α β 0 1).le_of_opNorm_le norm_changeInterval_le
      (e t (changeInterval 0 1 α β x))
    have h5 := (e t).le_of_opNorm_le_of_le (he t) h3
    linarith
  refine ⟨_, _, e, fun τ hτ => h1.symm ▸ h hw τ hτ, fun t x => ?_, fun t x => ?_,
    fun t => (he t).trans (by linarith), fun t => ?_, fun t x => (heb t x).trans ?_, rfl⟩
  · refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [coeFn_fibreMul (p := 2) (timeSlice (wallField m c) t)
      (changeInterval 0 1 α β x), ae_sliceTerm_eq_zero hw t (changeInterval 0 1 α β x),
      coeFn_changeInterval (α := α) (β := β) x] with s h3 h4 h5
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact h4 hs
    · refine h3.trans ?_
      rw [h5, indicator_of_notMem hs, map_zero]
      rfl
  · refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI (ae_sliceTerm_eq_zero hw t x),
      coeFn_changeInterval (α := 0) (β := 1) (sliceTerm α β (wallField m c) t x),
      ae_restrict_mem measurableSet_Icc] with s h3 h4 hs
    rw [h4, indicator_of_mem (hI hs), h3 hs]
    rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
    have h5 := norm_le_norm_add_norm_sub' (b₀ t x)
      (changeInterval α β 0 1 (e t (changeInterval 0 1 α β x)))
    rw [norm_sub_rev] at h5
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hA0) (norm_nonneg x)
    have h4 := mul_le_mul_of_nonneg_right hA (norm_nonneg x)
    linarith [heb t x, h2 t x]
  · exact mul_le_mul_of_nonneg_right hε (norm_nonneg x)

/-- **Coherent signs on the wide strip.**  Operators with clocks and further unknowns keep their
signs. -/
theorem exists_isGreenLine_widened (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ) :
    ∃ L₀ > 0, ∀ {r L α β σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}
      {b₀ : 𝓛 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
      {b : 𝓛 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d 0 1)) _},
      0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      IsGreenLine hσ (timeGreen (intervalInverse 0 1)) b₀ τ →
      (∀ s, IsWidened K κ r A L α β (.const ℝ (b₀ s)) (.const ℝ (b s))) →
      (∀ s x, ‖x‖ ≤ A * ‖greenOperator (timeGreen (intervalInverse 0 1)) (.const ℝ (b₀ s)) x‖) →
      ∃ τ', IsGreenLine hσ (timeGreen (intervalInverse α β)) b τ' ∧
        ∀ {s t : 𝓛} {m n : ℕ} {B₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
          {B : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
          {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin n → ℝ}
          {N : (Fin m → ℝ) →L[ℝ] SquarePaths (IntervalFunctions d 0 1) × (Fin n → ℝ)},
          Tendsto (fun t => B₀ (σ * t)) atBot (𝓝 (b₀ s)) →
          Tendsto (fun t => B₀ (σ * t)) atTop (𝓝 (b₀ t)) →
          Tendsto (fun t => B (σ * t)) atBot (𝓝 (b s)) →
          Tendsto (fun t => B (σ * t)) atTop (𝓝 (b t)) →
          IsWidened K κ r A L α β B₀ B → ‖θ‖ ≤ A → ‖N‖ ≤ A →
          let S₀ := (clockOperator (timeGreen (intervalInverse 0 1)) B₀ θ).coprod N
          let S := (clockOperator (timeGreen (intervalInverse α β)) B
            (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)).coprod
              (((changeInterval 0 1 α β).compLpL 2 volume).prodMap (.id ℝ (Fin n → ℝ)) ∘L N)
          S₀.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖S₀ x‖) → S.IsInvertible ∧ τ' s t S = τ s t S₀ := by
  obtain ⟨C, hC, h⟩ := exists_isSlowTerm d hK hκ
  let A' : ℝ := max (max (2 * A) (2 * C)) 2
  have hA' : 2 ≤ A' := le_max_right _ _
  have hAA' : 2 * A ≤ A' := (le_max_left _ _).trans (le_max_left _ _)
  have hCA' : 2 * C ≤ A' := (le_max_right _ _).trans (le_max_left _ _)
  have hA0 : 0 < A' := by linarith
  obtain ⟨L₀, hL₀, h⟩ := h (1 / (60 * A' ^ 6)) (by positivity)
  refine ⟨min L₀ (min 1 (1 / (60 * A' ^ 7))), by positivity,
    fun {r L α β σ hσ 𝓛 b₀ b τ} hr hL hα hβ hτ hb hA => ?_⟩
  have hI : Icc 0 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  have h1 : (changeInterval 0 1 α β : IntervalFunctions d 0 1 →L[ℝ] _) ∘L intervalInverse 0 1 ∘L
      changeInterval α β 0 1 = intervalInverse 0 1 :=
    ContinuousLinearMap.ext (changeInterval_intervalInverse hI)
  have h2 : A * L ≤ 1 / (60 * A' ^ 6) := by
    refine (mul_le_mul (show A ≤ A' by linarith) (hL.trans ((min_le_right _ _).trans
      (min_le_right _ _))) hL0 hA0.le).trans_eq ?_
    field_simp
  have h3 {b₀ : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
      {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      (hb : IsWidened K κ r A L α β b₀ b) :=
    isSlowSum_of_isWidened hα hβ
      (fun {B m m' c c'} hw => h hr (hL.trans (min_le_left _ _)) hα hβ hw) hAA'
      (hL.trans ((min_le_right _ _).trans (min_le_left _ _))) h2 hb
  have h4 {x y : ℝ} (hx : 0 ≤ x) (hxy : y ≤ A * x) : y ≤ A' * x :=
    hxy.trans (mul_le_mul_of_nonneg_right (by linarith) hx)
  have h6 : ‖(intervalInverse 0 1 : IntervalFunctions d 0 1 →L[ℝ] _)‖ ≤ A' := by
    refine ContinuousLinearMap.opNorm_le_bound _ hA0.le fun f => ?_
    refine (norm_intervalInverse_le zero_le_one f).trans ?_
    rw [sub_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hA' (norm_nonneg _)
  obtain ⟨τ', hτ', h5⟩ := hτ.exists_slowSum (isSymmetric_intervalInverse hαβ subset_rfl)
    (isCompactOperator_intervalInverse α β) (isSymmetric_intervalInverse one_pos subset_rfl)
    (isCompactOperator_intervalInverse 0 1) (h1 ▸ isSymmetric_intervalInverse one_pos hI)
    (A := A') (by linarith) (by positivity) (by rw [mul_one_div_cancel (by positivity)]) hC.le hCA'
    h6 (changeInterval_changeInterval hI) norm_changeInterval_le norm_changeInterval_le
    (fun s => h3 (hb s)) fun s x => h4 (norm_nonneg _) (hA s x)
  refine ⟨τ', hτ', fun hs ht hs' ht' hB hθ hN => ?_⟩
  intro S₀ S hS hS'
  exact h5 hs ht hs' ht' (h3 hB) (hθ.trans (by linarith)) (hN.trans (by linarith)) hS
    fun x => h4 (norm_nonneg _) (hS' x)

end FurtherProofs.InstantonKnot
