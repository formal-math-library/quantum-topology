/-
A solution with Nahm poles on `T³ × [0, 1]` in a rough gauge.
-/
import Canon.Lemmas.Checks.KapustinWittenForms
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.Gauge.NahmPole.Slab.Fields
import Canon.Lemmas.Gauge.NahmPole.Slab.Pole

/-!
# A solution on the slab

For a compact simple group and a principal triple the turned pole gives fields on the compact slab
`T³ × [0, 1]` that solve the Kapustin–Witten equations and have the Nahm pole of the triple at both
ends.

## Main results

* `KapustinWitten.NahmSlab.isSolution_solution`, `KapustinWitten.NahmSlab.isNahmPole_solution`.
-/

open Set Filter Real FurtherTheory.IntervalProduct
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.NahmSlab

section Profiles

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (t : Fin 3 → 𝔸)

/-- The turned triple is smooth inside the interval. -/
theorem contDiffOn_turn (a : Fin 3) : ContDiffOn ℝ ∞ (fun s => turn t s a) (Ioo 0 1) := by
  have hc := contDiffOn_angle.cos
  have hs := contDiffOn_angle.sin
  fin_cases a
  · exact contDiffOn_const
  · exact (hc.smul contDiffOn_const).add (hs.smul contDiffOn_const)
  · exact (hs.neg.smul contDiffOn_const).add (hc.smul contDiffOn_const)

/-- The functions are smooth inside the interval. -/
theorem contDiffOn_profiles : ContDiffOn ℝ ∞ (connection t) (Ioo 0 1) ∧
    ContDiffOn ℝ ∞ (pole t) (Ioo 0 1) ∧ ContDiffOn ℝ ∞ (kernel t) (Ioo 0 1) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => π * s := contDiff_const.mul contDiff_id
  have hs : ContDiffOn ℝ ∞ (fun s => sin (π * s)) (Ioo 0 1) := h.sin.contDiffOn
  have hr : ∀ s ∈ Ioo (0 : ℝ) 1, sin (π * s) ≠ 0 := fun s hs => (sin_pos hs).ne'
  have ha := (contDiffOn_const (c := π)).div hs hr
  refine ⟨contDiffOn_pi.2 fun ν => ?_, contDiffOn_pi.2 fun ν => ?_, contDiffOn_pi.2 fun ν => ?_⟩
  · fin_cases ν
    exacts [contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_angleRate.neg.smul contDiffOn_const]
  · fin_cases ν
    exacts [((contDiff_const.mul h.cos).contDiffOn.div hs hr).smul contDiffOn_const,
      ha.smul (contDiffOn_turn t 1), ha.smul (contDiffOn_turn t 2), contDiffOn_const]
  · fin_cases ν
    exacts [contDiffOn_const, hs.smul (contDiffOn_turn t 1), (hs.smul (contDiffOn_turn t 2)).neg,
      contDiffOn_const]

/-- Their values are combinations of the triple. -/
theorem profiles_mem {S : Submodule ℝ 𝔸} (ht : ∀ a, t a ∈ S) (s : ℝ) (ν : Fin 4) :
    connection t s ν ∈ S ∧ pole t s ν ∈ S ∧ kernel t s ν ∈ S := by
  have hs : ∀ (r : ℝ) a, r • t a ∈ S := fun r a => S.smul_mem r (ht a)
  have hT : ∀ (r : ℝ) a, r • turn t s a ∈ S := fun r a => S.smul_mem r (by
    fin_cases a
    exacts [ht 0, S.add_mem (hs _ 1) (hs _ 2), S.add_mem (hs _ 1) (hs _ 2)])
  fin_cases ν
  exacts [⟨S.zero_mem, hs _ 0, S.zero_mem⟩, ⟨S.zero_mem, hT _ 1, hT _ 1⟩,
    ⟨S.zero_mem, hT _ 2, S.neg_mem (hT _ 2)⟩, ⟨hs _ 0, S.zero_mem, S.zero_mem⟩]

/-- They are compatible with the reflection of the slab. -/
theorem isReflected_profiles :
    IsReflected (connection t) ∧ IsReflected (pole t) ∧ IsReflected (kernel t) := by
  have hT : ∀ s, turn t (1 - s) = turn t s := fun s => by rw [turn, angle_one_sub, turn]
  have hs : ∀ s, sin (π * (1 - s)) = sin (π * s) := fun s => by rw [mul_one_sub, sin_pi_sub]
  have hc : ∀ s, cos (π * (1 - s)) = -cos (π * s) := fun s => by rw [mul_one_sub, cos_pi_sub]
  refine ⟨fun s _ ν => ?_, fun s _ ν => ?_, fun s _ ν => ?_⟩
  · fin_cases ν <;> simp [connection, angleRate_one_sub]
  · fin_cases ν <;> simp [pole, hT, hs, hc, neg_div]
  · fin_cases ν <;> simp [kernel, hT, hs]

end Profiles

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
  (ht : Gauge.IsPrincipalTriple G t)

/-- The fields on the slab, for a compact simple group and a principal triple. -/
def solution : Fields (bundle G) :=
  fields (fun _ hX => (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX) (connection t) (pole t)
    (contDiffOn_profiles t).1 (contDiffOn_profiles t).2.1
    (fun s ν => (profiles_mem t (fun a => Submodule.subset_span (ht.1 a)) s ν).1)
    fun s ν => (profiles_mem t (fun a => Submodule.subset_span (ht.1 a)) s ν).2.1

variable {σ : ℝ} {φ : OpenPartialHomeomorph Slab (EuclideanHalfSpace 4)} {z : Coord}

/-- Their components in flat charts. -/
theorem components_solution (h : IsFlatChart σ φ) (i : PUnit) (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (solution hG ht).connectionIn φ i z = connection t (z 3) ∧
      (solution hG ht).higgsIn φ i z = pole t (z 3) :=
  ⟨connectionIn_fields h (isReflected_profiles t).1 i hz hy,
    higgsIn_fields h (isReflected_profiles t).2.1 i hz hy⟩

/-- The coefficients of the divergence vanish in flat charts. -/
theorem IsFlatChart.divCoeff_eq_zero (h : IsFlatChart σ φ) (hz : z ∈ domain φ) :
    divCoeff (gram flatMetric φ) (domain φ) z = 0 := by
  funext ν
  simp only [divCoeff, Pi.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun μ _ => ?_)
  rw [fderivWithin_congr (f := fun _ => √(1 : Matrix (Fin 4) (Fin 4) ℝ).det *
    (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ μ ν) (fun w hw => by rw [h.gram_eq_one hw])
      (by rw [h.gram_eq_one hz]), fderivWithin_fun_const]
  rfl

/-- **They solve the Kapustin–Witten equations.** -/
theorem isSolution_solution : IsSolution flatMetric orientation (solution hG ht) := by
  refine Checks.KapustinWittenForms.isSolution_of_exists_chart fun i x _ => ?_
  obtain ⟨φ, hxφ, -, hφ⟩ := exists_isFlatChart x.1 univ_mem
  have hx := coords_mem_domain hxφ
  have hp := param_coords hxφ
  have hpos : 0 < coords φ x 3 := (param_mem_interior_iff hφ.mem hx).1 (by rw [hp]; exact x.2)
  refine ⟨φ, coords φ x, hφ.isOrientedChart, ⟨hx, hpos⟩, hp.symm, trivial, ?_⟩
  have hev : ∀ᶠ w in 𝓝 (coords φ x), w ∈ domain φ ∧ 0 < w 3 :=
    (isOpen_domain_inter_pos φ).mem_nhds ⟨hx, hpos⟩
  have hj : ∀ {f g : Coord → Fin 4 → Matrix n n ℂ}, f =ᶠ[𝓝 (coords φ x)] g →
      jet f (coords φ x) = jet g (coords φ x) := fun h =>
    Prod.ext h.self_of_nhds (funext₂ fun μ ν => congrArg (fun L : Coord →L[ℝ] Matrix n n ℂ =>
      L (Pi.single μ 1)) (Filter.EventuallyEq.fderiv_eq (h.mono fun v hv => congrFun hv ν)))
  show jetEquations _ _ _ _ = 0
  rw [hj (hev.mono fun w hw => (components_solution hG ht hφ i hw.1 hw.2).1),
    hj (hev.mono fun w hw => (components_solution hG ht hφ i hw.1 hw.2).2), hφ.gram_eq_one hx,
    hφ.divCoeff_eq_zero hx]
  exact (jetEquations_pole ht.2.1.1 ht.2.1.2.1 ht.2.1.2.2 (hφ.mem_Ioo hx hpos)).1

/-- Round boundary points there are flat charts near the boundary. -/
theorem exists_isFlatChart_of_mem_boundary {p : Slab} (hp : p ∈ (𝓡∂ 4).boundary Slab) :
    ∃ φ σ, p ∈ φ.source ∧ IsFlatChart σ φ ∧ ∀ z ∈ domain φ, z 3 ≤ 1 / 4 := by
  obtain ⟨ψ, hpψ, -, hψ⟩ := exists_isFlatChart p univ_mem
  set σ : ℝ := if height p < 1 then 1 else -1
  have h0 : coords ψ p 3 = 0 := FurtherTheory.NahmPole.coords_normal_eq_zero hψ.mem hpψ hp
  have hU : {q | σ * (height q - height p) < 1 / 4} ∈ 𝓝 p :=
    (isOpen_lt (continuous_const.mul (contMDiff_height.continuous.sub continuous_const))
      continuous_const).mem_nhds (by simp)
  obtain ⟨φ, hpφ, hφU, hφ : IsFlatChart σ φ⟩ := exists_isFlatChart p hU
  refine ⟨φ, σ, hpφ, hφ, fun z hz => ?_⟩
  have h1 : σ * (height (param φ z) - height p) < 1 / 4 := hφU (param_mem_source hz)
  have h3 := hψ.height_param _ (coords_mem_domain hpψ)
  rw [param_coords hpψ, h0, mul_zero, add_zero] at h3
  rw [hφ.height_param z hz, h3, add_sub_cancel_left] at h1
  rcases hφ.sign with h | h <;> rw [h] at h1 <;> linarith

/-- **They have the Nahm pole of the triple.** -/
theorem isNahmPole_solution : IsNahmPole flatMetric orientation t (solution hG ht) := by
  refine ⟨⟨fun a => Submodule.subset_span (ht.1 a), ht.2.1⟩, 1, one_pos, fun _ => by norm_num,
    fun x hx => ?_⟩
  obtain ⟨φ, σ, hxφ, hφ, hz4⟩ := exists_isFlatChart_of_mem_boundary hx
  refine ⟨φ, PUnit.unit, 1, 1, fun _ => 1, 3 * π * (‖t 0‖ + ‖t 1‖ + ‖t 2‖),
    ⟨hxφ, hφ.isOrientedChart, hφ.isProductChart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨G.one_mem, G.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z hz hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩
  · ext a b
    simp [hφ.gram_eq_one hz, Matrix.one_apply]
  · have h3 : (fun b => ∑ a, (1 : Matrix (Fin 3) (Fin 3) ℝ) a b • t a) = t := by
      funext b
      simp [Matrix.one_apply]
    have h4 : (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) = ![t 0, t 1, t 2, 0] := by
      funext ν
      fin_cases ν <;> rfl
    simp only [h3, h4, Pi.one_apply, one_mul, mul_one, fderiv_one, Pi.zero_apply, zero_apply,
      add_zero, (components_solution hG ht hφ PUnit.unit hz hpos).1,
      (components_solution hG ht hφ PUnit.unit hz hpos).2, sub_self, rpow_zero]
    exact norm_pole_sub_le t hpos (hz4 z hz) μ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(components_solution hG ht hφ PUnit.unit hz.1 hz.2).1]
    fin_cases a <;> simp [connection]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(components_solution hG ht hφ PUnit.unit hz.1 hz.2).2]
    simp [pole]

end KapustinWitten.NahmSlab

end
