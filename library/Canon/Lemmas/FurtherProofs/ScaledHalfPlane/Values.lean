/-
The values of sections at near points, and bordered operators with other equations.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedMap

/-!
# Values at near points

The values of a section at near points are near, with a bound that does not depend on the boundary
condition.  So the added equations of a bordered operator may be changed a little.

## Main results

* `ScaledHalfPlane.exists_norm_value_sub_le`: values at near points.
* `ScaledHalfPlane.eventually_sum_value_sub_le`: sums of linear functions of values that depend
  continuously on a parameter.
* `ScaledHalfPlane.BorderedOperator.IsInvertible.of_form`: operators with other equations.
-/

open MeasureTheory Set Filter Topology
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- **Values at near points** are near. -/
theorem exists_norm_value_sub_le (d N : ℕ) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Finset ℂ) (w : ℂ → ℝ),
    IsMarking X → X.card ≤ N → IsWeight X M w → ∀ (F : ℝ → Submodule ℝ (Fin d → ℂ))
      (ξ : sections X w F) (v : ℂ → Fin d → ℂ), ContinuousOn v (upperHalf \ X) →
        (fun z => (ξ.1 z).1) =ᵐ[area X w] v → ∀ z ∈ upperHalf \ X, w z * ‖v z‖ ≤ C * ‖ξ‖ ∧
          ∀ z' ∈ upperHalf \ X, ‖z' - z‖ ≤ scale X z / 4 →
            w z * ‖v z' - v z‖ ≤ C * √(‖z' - z‖ / scale X z) * ‖ξ‖ := by
  obtain ⟨C, hC, hrep⟩ := exists_representative d N M
  refine ⟨C, hC, fun X w hX hN hw F ξ v hv hξ z hz => ?_⟩
  obtain ⟨u, hu, -, hξu, h1, h2, -⟩ := hrep X w hX hN hw F ξ
  have h3 := eqOn_of_ae_eq hX hw hv hu (hξ.symm.trans hξu)
  refine ⟨h3 hz ▸ h1 z hz, fun z' hz' h => ?_⟩
  rw [h3 hz, h3 hz']
  exact h2 z hz z' hz'.1 h

/-- Sums of linear functions of values depend continuously on these functions and on the points,
with a bound that does not depend on the boundary condition. -/
theorem eventually_sum_value_sub_le {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ} (hX : IsMarking X)
    (hw : IsWeight X C w) {ι T : Type*} [Fintype ι] [TopologicalSpace T] {z : ι → T → ℂ}
    {l : ι → T → (Fin d → ℂ) →L[ℝ] ℝ} (hz : ∀ k, Continuous (z k)) (hl : ∀ k, Continuous (l k))
    (hzX : ∀ k t, z k t ∈ upperHalf \ X) (t₀ : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ (F : ℝ → Submodule ℝ (Fin d → ℂ)) (ξ : sections X w F) (v : ℂ → Fin d → ℂ),
      ContinuousOn v (upperHalf \ X) → (fun z => (ξ.1 z).1) =ᵐ[area X w] v →
        |∑ k, l k t (v (z k t)) - ∑ k, l k t₀ (v (z k t₀))| ≤ ε * ‖ξ‖ := by
  obtain ⟨A, hA, h⟩ := exists_norm_value_sub_le d X.card C
  let b (k : ι) (t : T) : ℝ := (w (z k t₀))⁻¹ * A * (‖l k t - l k t₀‖ +
    ‖l k t‖ * √(‖z k t - z k t₀‖ / scale X (z k t₀)))
  have hb (k : ι) : Tendsto (b k) (𝓝 t₀) (𝓝 0) := by
    have h1 : Continuous (b k) := by
      have := hz k
      have := hl k
      fun_prop
    simpa [b] using h1.tendsto t₀
  have h1 : ∀ᶠ t in 𝓝 t₀, ∑ k, b k t < ε := by
    have := tendsto_finsetSum Finset.univ fun k _ => hb k
    rw [Finset.sum_const_zero] at this
    exact this.eventually_lt_const hε
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ k, ‖z k t - z k t₀‖ ≤ scale X (z k t₀) / 4 :=
    eventually_all.2 fun k => by
      have h3 : Tendsto (fun t => ‖z k t - z k t₀‖) (𝓝 t₀) (𝓝 0) := by
        simpa using (((hz k).sub (continuous_const (y := z k t₀))).norm).tendsto t₀
      exact h3.eventually_le_const (by linarith [scale_pos hX.1 (hzX k t₀).2])
  filter_upwards [h1, h2] with t h1 h2 F ξ v hv hξ
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun k => b k t * ‖ξ‖)
    fun k _ => ?_).trans ?_)
  · obtain ⟨h3, h4⟩ := h X w hX le_rfl hw F ξ v hv hξ (z k t₀) (hzX k t₀)
    have h4 := h4 (z k t) (hzX k t) (h2 k)
    have hwz := hw.pos _ (hzX k t₀)
    have h5 : l k t (v (z k t)) - l k t₀ (v (z k t₀)) =
        (l k t - l k t₀) (v (z k t₀)) + l k t (v (z k t) - v (z k t₀)) := by
      rw [sub_apply, map_sub]
      ring
    rw [← le_div_iff₀' hwz] at h3 h4
    rw [h5]
    calc _ ≤ ‖l k t - l k t₀‖ * (A * ‖ξ‖ / w (z k t₀)) + ‖l k t‖ *
          (A * √(‖z k t - z k t₀‖ / scale X (z k t₀)) * ‖ξ‖ / w (z k t₀)) :=
        (abs_add_le _ _).trans (add_le_add ((l k t - l k t₀).le_opNorm_of_le h3)
          ((l k t).le_opNorm_of_le h4))
      _ = b k t * ‖ξ‖ := by
        simp only [b]
        ring
  · rw [← Finset.sum_mul]
    gcongr

namespace BorderedOperator

variable {d : ℕ} {U Q : Type*} [Fintype U] [Fintype Q] {P : BorderedOperator d U Q} {C M ε : ℝ}

/-- **Other equations.**  An invertible operator remains so if its added equations are changed a
little. -/
theorem IsInvertible.of_form (h : P.IsInvertible M) (hX : IsMarking P.marks)
    (hw : IsWeight P.marks C P.weight)
    (hf : ∀ i, ∀ z ∈ (P.form i).support, z ∈ upperHalf \ P.marks)
    {f : Q → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)} (hf' : ∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf \ P.marks)
    (hε : 0 ≤ ε) (hM : M * ε ≤ 1 / 2)
    (hsub : ∀ i (ξ : sections P.marks P.weight P.boundary) (v : ℂ → Fin d → ℂ),
      ContinuousOn v (upperHalf \ P.marks) → (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v →
        |((f i).sum fun z ℓ => ℓ (v z)) - (P.form i).sum fun z ℓ => ℓ (v z)| ≤ ε * ‖ξ‖) :
    { P with form := f }.IsInvertible (2 * M) := by
  have : CompleteSpace (sections P.marks P.weight P.boundary) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨e, hM', he₁, he₂⟩ := h
  obtain ⟨-, E, -, hE, -⟩ := exists_border
    ⟨P.marks, P.weight, P.boundary, P.term, Fin.elim0, P.form⟩ hX hw (fun j => j.elim0) hf
  obtain ⟨-, E', -, hE', -⟩ := exists_border
    ⟨P.marks, P.weight, P.boundary, P.term, Fin.elim0, f⟩ hX hw (fun j => j.elim0) hf'
  obtain ⟨A, -, hrep⟩ := exists_representative d P.marks.card C
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hM'
  have hEE (ξ) : ‖(E - E') ξ‖ ≤ ε * ‖ξ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    obtain ⟨v, hv, -, hξ, -⟩ := hrep _ _ hX le_rfl hw _ ξ
    rw [sub_apply, Pi.sub_apply, hE ξ v hv hξ, hE' ξ v hv hξ, norm_sub_rev]
    exact hsub i ξ v hv hξ
  let D : sections P.marks P.weight P.boundary × (U → ℝ) →L[ℝ]
      Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) :=
    (0 : _ →L[ℝ] _).prod ((E - E').comp (.fst ℝ _ _))
  have hD (x) : ‖D x‖ ≤ ε * ‖x‖ := by
    have h1 : ‖D x‖ = ‖(E - E') x.1‖ := by
      simp [D, Prod.norm_def]
    rw [h1]
    exact (hEE x.1).trans (by gcongr; exact norm_fst_le x)
  have he (y) : ‖e.symm y‖ ≤ M * ‖y‖ :=
    ContinuousLinearMap.le_of_opNorm_le (e.symm : Lp (Fin d → ℂ) 4 (area P.marks P.weight) ×
      (Q → ℝ) →L[ℝ] sections P.marks P.weight P.boundary × (U → ℝ)) hM' y
  let A : sections P.marks P.weight P.boundary × (U → ℝ) →L[ℝ]
      sections P.marks P.weight P.boundary × (U → ℝ) := (e.symm : _ →L[ℝ] _).comp D
  have hA : ‖A‖ < 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 hε) fun x => (he _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD x) hM0)).trans_lt (hM.trans_lt one_half_lt_one)
  let e' := (ContinuousLinearEquiv.ofUnit (Units.oneSub A hA)).trans e
  have h1 (x) : e' x = e x - D x :=
    (map_sub e x (A x)).trans (congrArg _ (e.apply_symm_apply (D x)))
  refine ⟨e', ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_, fun x => ?_,
    fun v hv ξ hξ y i => ?_⟩
  · have h2 : e'.symm y = e.symm (y + D (e'.symm y)) := by
      rw [eq_comm, e.symm_apply_eq, eq_comm, ← sub_eq_iff_eq_add, ← h1, e'.apply_symm_apply]
    have h3 := (he (y + D (e'.symm y))).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hM0)
    rw [← h2] at h3
    have h4 := mul_le_mul_of_nonneg_left (hD (e'.symm y)) hM0
    rw [← mul_assoc] at h4
    have h5 := mul_le_mul_of_nonneg_right hM (norm_nonneg (e'.symm y))
    change ‖e'.symm y‖ ≤ _
    linarith
  · rw [h1, Prod.fst_sub]
    refine EventuallyEq.trans ?_ (he₁ x)
    simp [D]
  · have h2 : (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v := hξ.mono fun z hz =>
      congrArg Prod.fst hz
    have h3 := hv.contDiffOn.continuousOn.mono (t := upperHalf \ P.marks) sdiff_subset
    rw [h1, Prod.snd_sub, Pi.sub_apply, he₂ v hv ξ hξ]
    change _ - (E ξ i - E' ξ i) = _
    rw [hE ξ v h3 h2, hE' ξ v h3 h2, sub_sub_cancel]

end BorderedOperator

end ScaledHalfPlane

end
