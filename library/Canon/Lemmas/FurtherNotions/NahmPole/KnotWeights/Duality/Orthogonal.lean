/-
Fields orthogonal to the weighted images of the system of a model.
-/
import Canon.Lemmas.Analysis.NahmPole.AnnihilatorCompact
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Basic

/-!
# Fields orthogonal to the weighted images

A square integrable field orthogonal to the weighted images of the test fields is, up to the
weight, a smooth solution of the adjoint system.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_solution_of_orthogonal`: the solution.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (S : System F)

/-- A smooth field orthogonal to the images of the test fields solves the adjoint system. -/
theorem adjointSystem_op_eq_zero_of_weak {v : Coord → F} (hv : ContDiffOn ℝ ∞ v upperFour)
    (h : ∀ u : Coord → F, IsTestFour u → ∫ z in upperFour, ⟪S.op u z, v z⟫ = 0) {z : Coord}
    (hz : z ∈ upperFour) : S.adjointSystem.op v z = 0 := by
  have hzero : ContinuousOn (fun z => S.zero (Fin.tail z)) upperFour :=
    S.contDiffOn_zero.continuousOn.comp (f := (Fin.tail : Coord → Fin 3 → ℝ))
      (Continuous.continuousOn (continuous_pi fun i => continuous_apply i.succ)) fun z hz => hz
  have hw := DiracSystem.sum_fderiv_apply_eq_of_weak (μ := volume)
    (fun i : Fin 4 => (Pi.single i 1 : Coord)) isOpen_upperFour
    (a := fun i _ => S.adjointSystem.allSymbol i) (fun i => contDiffOn_const)
    (b := fun z => S.zero (Fin.tail z)) hzero (hv.of_le (by simp)) (fun u hu hus huU => ?_) hz
  · rw [op_eq_sum]
    have hd := fun i => ((S.adjointSystem.allSymbol i).hasFDerivAt.comp z
      ((hv.contDiffAt (isOpen_upperFour.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt).fderiv
    simp only [Function.comp_def] at hd
    simp only [hd, ContinuousLinearMap.comp_apply] at hw
    rw [hw]
    simp [adjointSystem]
  · have hc : ∀ {p q : Coord → F}, ContinuousOn p upperFour → ContinuousOn q upperFour →
        (∀ x ∉ tsupport u, p x = 0) → Integrable fun x => ⟪p x, q x⟫ := fun hp hq h0 => by
      obtain ⟨h1, h2⟩ := continuous_of_zero_off hus huU (hp.inner (𝕜 := ℝ) hq)
        fun x hx => by simp [h0 x hx]
      exact h1.integrable_of_hasCompactSupport h2
    have i1 : ∀ i : Fin 4, Integrable fun x =>
        ⟪fderiv ℝ u x (Pi.single i 1), S.adjointSystem.allSymbol i (v x)⟫ := fun i =>
      hc ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        ((S.adjointSystem.allSymbol i).continuous.comp_continuousOn hv.continuousOn)
        fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
    rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_add
      (integrable_finsetSum _ fun i _ => i1 i) (hc hu.continuous.continuousOn
        (hzero.clm_apply hv.continuousOn) fun x hx => image_eq_zero_of_notMem_tsupport hx),
      ← h u ⟨hu, hus, huU⟩, ← setIntegral_upperFour fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun h' => hx (huU h'),
          fderiv_of_notMem_tsupport ℝ fun h' => hx (huU h')]]
    refine setIntegral_congr_fun isOpen_upperFour.measurableSet fun x hx => ?_
    simp only [op_eq_sum, inner_add_left, sum_inner, S.inner_allSymbol,
      S.symm _ (tail_mem_upperThree hx)]

/-- **A field orthogonal to the weighted images** is a solution of the adjoint system. -/
theorem exists_solution_of_orthogonal {α β : ℝ} (k : Lp F 2 (volume.restrict upperFour))
    (h : ∀ u : Coord → F, IsTestFour u →
      ∫ z in upperFour, ⟪axisWeight α β z • S.op u z, k z⟫ = 0) :
    ∃ v : Coord → F, ContDiffOn ℝ ∞ v upperFour ∧ (∀ z ∈ upperFour, S.adjointSystem.op v z = 0) ∧
      ∀ᵐ z ∂volume.restrict upperFour, v z = axisWeight α β z • k z := by
  set k' : Coord → F := fun z => axisWeight α β z • k z
  have hw := (contDiffOn_axisWeight α β).continuousOn
  have hk' : ∀ K ⊆ upperFour, IsCompact K → MemLp k' 2 (volume.restrict K) := fun K hKU hK => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hw.mono hKU)
    have hk := (Lp.memLp k).mono_measure (Measure.restrict_mono hKU le_rfl)
    refine MemLp.of_le_mul (c := B) hk
      (((hw.mono hKU).aestronglyMeasurable hK.measurableSet).smul hk.1) ?_
    refine (ae_restrict_mem hK.measurableSet).mono fun z hz => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _)
  have htail : ContDiff ℝ ∞ (Fin.tail : Coord → Fin 3 → ℝ) :=
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
  have hzero : ContDiffOn ℝ ∞ (fun z => S.zero (Fin.tail z)) upperFour :=
    S.contDiffOn_zero.comp htail.contDiffOn fun z hz => hz
  have horth : ∀ ψ : Coord → F, IsTestFour ψ → ∫ z in upperFour, ⟪S.op ψ z, k' z⟫ = 0 :=
    fun ψ hψ => by
      rw [← h ψ hψ]
      exact integral_congr_ae (ae_of_all _ fun z => by
        simp [k', real_inner_smul_left, real_inner_smul_right])
  obtain ⟨v, hv, hvk⟩ := NahmPole.exists_contDiffOn_ae_eq_of_orthogonal (μ := volume)
    (Pi.basisFun ℝ (Fin 4)) isOpen_upperFour (a := fun i _ => S.allSymbol i)
    (G := fun i j _ => if i = j then 1 else 0) (fun i => contDiffOn_const)
    (fun i j z _ p q => by
      rw [S.inner_allSymbol, S.inner_allSymbol, ← inner_add_right, adjointSystem_allSymbol,
        S.allSymbolAdj_allSymbol]
      split_ifs <;> simp [real_inner_smul_right])
    (fun i j => contDiffOn_const) (fun z _ p hp => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        real_inner_self_eq_norm_sq]
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩)
    (b := fun z => S.zero (Fin.tail z)) hzero hk' fun ψ hψ hψs hψU => by
      rw [← horth ψ ⟨hψ, hψs, hψU⟩, setIntegral_upperFour fun z hz => by
        simp [S.op_eq_zero fun h' => hz (hψU h')]]
      simp [op_eq_sum]
  refine ⟨v, hv, fun z hz => S.adjointSystem_op_eq_zero_of_weak hv (fun ψ hψ => ?_) hz, hvk⟩
  rw [← horth ψ hψ]
  exact integral_congr_ae (hvk.mono fun z hzk => by simp only [hzk])

end KapustinWitten.KnotEstimate.System

end
