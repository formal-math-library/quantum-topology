/-
Square integrable functions on products, and their extension by zero.
-/
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Square integrable functions of two variables

The products of square integrable functions of two variables span a dense subspace.  If a part of a
measure space has coordinates in another one, functions of the coordinates extend by zero.

## Main definitions

* `FurtherProofs.PropertyP.prodLp`: the product of two functions.
* `FurtherProofs.PropertyP.IsMeasureCoord`: coordinates on a part of a measure space.
* `FurtherProofs.PropertyP.IsMeasureCoord.extend`: functions of the coordinates.

## Main results

* `FurtherProofs.PropertyP.inner_prodLp`: the inner product of two products.
* `FurtherProofs.PropertyP.eq_zero_of_inner_prodLp`: density.
-/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [SFinite μ] [SFinite ν] in
/-- The product of two square integrable functions of two variables. -/
theorem memLp_prod_smul {h : X → ℝ} {v : Y → W} (hh : MemLp h 2 μ) (hv : MemLp v 2 ν) :
    MemLp (fun p : X × Y => h p.1 • v p.2) 2 (μ.prod ν) := by
  refine (memLp_two_iff_integrable_sq_norm (hh.1.comp_fst.smul hv.1.comp_snd)).2 ?_
  have h1 := (memLp_two_iff_integrable_sq_norm hh.1).1 hh
  have h2 := (memLp_two_iff_integrable_sq_norm hv.1).1 hv
  refine (h1.mul_prod h2).congr (ae_of_all _ fun p => ?_)
  show _ = ‖h p.1 • v p.2‖ ^ 2
  rw [norm_smul, mul_pow]

variable (μ ν W) in
/-- The products of square integrable functions as a bilinear map. -/
def prodLp : Lp W 2 ν →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] Lp W 2 (μ.prod ν) :=
  have key : ∀ {u : Lp W 2 (μ.prod ν)} {v : Lp W 2 ν} {h : Lp ℝ 2 μ},
      u =ᵐ[μ.prod ν] (fun p => h p.1 • v p.2) →
        (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).toLp _ = u := fun h =>
    Lp.ext ((MemLp.coeFn_toLp _).trans h.symm)
  LinearMap.mk₂ ℝ (fun v h => (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).toLp _)
    (fun v w h => key (by
      filter_upwards [Lp.coeFn_add ((memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).toLp _)
        ((memLp_prod_smul (Lp.memLp h) (Lp.memLp w)).toLp _),
        (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).coeFn_toLp,
        (memLp_prod_smul (Lp.memLp h) (Lp.memLp w)).coeFn_toLp,
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add v w)] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, smul_add]))
    (fun c v h => key (by
      filter_upwards [Lp.coeFn_smul c ((memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).toLp _),
        (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).coeFn_toLp,
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c v)] with p h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_comm]))
    (fun v h g => key (by
      filter_upwards [Lp.coeFn_add ((memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).toLp _)
        ((memLp_prod_smul (Lp.memLp g) (Lp.memLp v)).toLp _),
        (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).coeFn_toLp,
        (memLp_prod_smul (Lp.memLp g) (Lp.memLp v)).coeFn_toLp,
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add h g)] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, add_smul]))
    (fun c v h => key (by
      filter_upwards [Lp.coeFn_smul c ((memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).toLp _),
        (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).coeFn_toLp,
        Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c h)] with p h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, mul_smul]))

omit [SFinite μ] [SFinite ν] in
theorem coeFn_prodLp (v : Lp W 2 ν) (h : Lp ℝ 2 μ) :
    prodLp μ ν W v h =ᵐ[μ.prod ν] fun p => h p.1 • v p.2 :=
  (memLp_prod_smul (Lp.memLp h) (Lp.memLp v)).coeFn_toLp

/-- The inner products of products. -/
theorem inner_prodLp (v w : Lp W 2 ν) (h g : Lp ℝ 2 μ) :
    ⟪prodLp μ ν W v h, prodLp μ ν W w g⟫ = ⟪v, w⟫ * ⟪h, g⟫ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, mul_comm, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_prodLp v h, coeFn_prodLp w g] with p h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  congr 1
  exact mul_comm _ _

omit [SFinite μ] in
/-- **The products span a dense subspace.** -/
theorem eq_zero_of_inner_prodLp [SigmaFinite μ] [SigmaFinite ν] [CompleteSpace W]
    {z : Lp W 2 (μ.prod ν)} (hz : ∀ v h, ⟪prodLp μ ν W v h, z⟫ = 0) : z = 0 := by
  -- integrals over rectangles
  have h1 : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B → μ A ≠ ∞ → ν B ≠ ∞ →
      ∫ p in A ×ˢ B, z p ∂μ.prod ν = 0 := fun A B hA hB hμA hνB => by
    refine ext_inner_left ℝ fun c => ?_
    have hAB : (μ.prod ν) (A ×ˢ B) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hμA hνB
    have h2 : prodLp μ ν W (indicatorConstLp 2 hB hνB c) (indicatorConstLp 2 hA hμA (1 : ℝ)) =
        indicatorConstLp 2 (hA.prod hB) hAB c := by
      refine Lp.ext ?_
      filter_upwards [coeFn_prodLp (indicatorConstLp 2 hB hνB c)
        (indicatorConstLp 2 hA hμA (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hA.prod hB) (hμs := hAB) (c := c),
        Measure.quasiMeasurePreserving_fst.ae
          (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA) (c := (1 : ℝ))),
        Measure.quasiMeasurePreserving_snd.ae
          (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hνB) (c := c))] with p h3 h4 h5 h6
      rw [h3, h4, h5, h6]
      by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [ha, hb]
    rw [← L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ (hA.prod hB) hAB c, ← h2, hz,
      inner_zero_right]
  -- on pieces of finite measure
  have h2 : ∀ n, z =ᵐ[(μ.prod ν).restrict (spanningSets μ n ×ˢ spanningSets ν n)] 0 := fun n => by
    set A := spanningSets μ n
    set B := spanningSets ν n
    have hA : MeasurableSet A := measurableSet_spanningSets μ n
    have hB : MeasurableSet B := measurableSet_spanningSets ν n
    have hμA : μ A < ∞ := measure_spanningSets_lt_top μ n
    have hνB : ν B < ∞ := measure_spanningSets_lt_top ν n
    have : IsFiniteMeasure ((μ.prod ν).restrict (A ×ˢ B)) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top hμA hνB⟩
    have hi : Integrable z ((μ.prod ν).restrict (A ×ˢ B)) :=
      ((Lp.memLp z).restrict _).integrable (by norm_num)
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun C _ _ => hi.integrableOn)
      fun C hC _ => ?_
    refine MeasurableSpace.induction_on_inter (C := fun C _ =>
      ∫ p in C, z p ∂(μ.prod ν).restrict (A ×ˢ B) = 0) generateFrom_prod.symm isPiSystem_prod
      (by simp) ?_ ?_ ?_ C hC
    · rintro _ ⟨A', hA', B', hB', rfl⟩
      rw [Measure.restrict_restrict (hA'.prod hB'), prod_inter_prod]
      exact h1 _ _ (hA'.inter hA) (hB'.inter hB)
        (measure_ne_top_of_subset inter_subset_right hμA.ne)
        (measure_ne_top_of_subset inter_subset_right hνB.ne)
    · intro C hC h
      rw [setIntegral_compl hC hi, h, h1 A B hA hB hμA.ne hνB.ne, sub_zero]
    · intro f hd hf h
      rw [integral_iUnion hf hd hi.integrableOn]
      simp [h]
  refine Lp.ext ?_
  have h3 : z =ᵐ[(μ.prod ν).restrict (⋃ n, spanningSets μ n ×ˢ spanningSets ν n)] 0 :=
    (ae_restrict_iUnion_iff _ _).2 h2
  have h4 : ⋃ n, spanningSets μ n ×ˢ spanningSets ν n = univ := by
    refine eq_univ_of_forall fun p => ?_
    rw [mem_iUnion]
    refine ⟨max (spanningSetsIndex μ p.1) (spanningSetsIndex ν p.2), ?_, ?_⟩
    · exact monotone_spanningSets μ (le_max_left _ _) (mem_spanningSetsIndex μ p.1)
    · exact monotone_spanningSets ν (le_max_right _ _) (mem_spanningSetsIndex ν p.2)
  rw [h4, Measure.restrict_univ] at h3
  exact h3.trans (Lp.coeFn_zero _ _ _).symm

end Product

section Extend

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U : Set X} {φ : X → Y}

/-- The coordinate `φ` on the measurable set `U` carries the measure `μ` to `ν`. -/
structure IsMeasureCoord (μ : Measure X) (ν : Measure Y) (U : Set X) (φ : X → Y) : Prop where
  measurableSet : MeasurableSet U
  aemeasurable : AEMeasurable φ (μ.restrict U)
  map_eq : (μ.restrict U).map φ = ν

namespace IsMeasureCoord

variable (h : IsMeasureCoord μ ν U φ)
include h

theorem ae_comp {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, x ∈ U → p (φ x) := by
  rw [← ae_restrict_iff' h.measurableSet]
  exact ae_of_ae_map h.aemeasurable (h.map_eq ▸ hp)

omit [InnerProductSpace ℝ W] in
theorem memLp_indicator {u : Y → W} (hu : MemLp u 2 ν) :
    MemLp (U.indicator fun x => u (φ x)) 2 μ := by
  rw [memLp_indicator_iff_restrict h.measurableSet]
  rw [← h.map_eq] at hu
  exact (memLp_map_measure_iff hu.1 h.aemeasurable).1 hu

/-- A function of the coordinate, extended by zero. -/
def extend : Lp W 2 ν →ₗᵢ[ℝ] Lp W 2 μ where
  toFun u := (h.memLp_indicator (Lp.memLp u)).toLp _
  map_add' u v := Lp.ext (by
    filter_upwards [(h.memLp_indicator (Lp.memLp (u + v))).coeFn_toLp,
      Lp.coeFn_add ((h.memLp_indicator (Lp.memLp u)).toLp _)
        ((h.memLp_indicator (Lp.memLp v)).toLp _),
      (h.memLp_indicator (Lp.memLp u)).coeFn_toLp, (h.memLp_indicator (Lp.memLp v)).coeFn_toLp,
      h.ae_comp (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx, h5 hx, Pi.add_apply]
    · simp only [indicator_of_notMem hx, add_zero])
  map_smul' c u := Lp.ext (by
    filter_upwards [(h.memLp_indicator (Lp.memLp (c • u))).coeFn_toLp,
      Lp.coeFn_smul c ((h.memLp_indicator (Lp.memLp u)).toLp _),
      (h.memLp_indicator (Lp.memLp u)).coeFn_toLp,
      h.ae_comp (Lp.coeFn_smul c u)] with x h1 h2 h3 h5
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx, h5 hx, Pi.smul_apply]
    · simp only [indicator_of_notMem hx, smul_zero])
  norm_map' u := by
    have h1 : AEStronglyMeasurable u ((μ.restrict U).map φ) := h.map_eq ▸ (Lp.memLp u).1
    have h2 : eLpNorm (U.indicator fun x => u (φ x)) 2 μ = eLpNorm u 2 ν := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict h.measurableSet]
      exact (eLpNorm_map_measure h1 h.aemeasurable).symm.trans (by rw [h.map_eq])
    exact (Lp.norm_toLp _ (h.memLp_indicator (Lp.memLp u))).trans (congrArg ENNReal.toReal h2)

theorem coeFn_extend (u : Lp W 2 ν) : h.extend u =ᵐ[μ] U.indicator fun x => u (φ x) :=
  (h.memLp_indicator (Lp.memLp u)).coeFn_toLp

theorem inner_extend (u v : Lp W 2 ν) : ⟪h.extend u, h.extend v⟫ = ⟪u, v⟫ :=
  LinearIsometry.inner_map_map (𝕜 := ℝ) (E := Lp W 2 ν) (E' := Lp W 2 μ) h.extend u v

/-- Functions which vanish off the set are extensions, if the coordinate has an inverse. -/
theorem exists_extend_eq {ψ : Y → X} (hψ : AEMeasurable ψ ν) (hmap : ν.map ψ = μ.restrict U)
    (hψφ : ∀ x ∈ U, ψ (φ x) = x) {w : Lp W 2 μ} (hw : ∀ᵐ x ∂μ, x ∉ U → w x = 0) :
    ∃ u : Lp W 2 ν, h.extend u = w := by
  have h1 : MemLp (fun y => w (ψ y)) 2 ν := by
    have h2 : MemLp w 2 (ν.map ψ) := hmap ▸ (Lp.memLp w).restrict U
    exact (memLp_map_measure_iff h2.1 hψ).1 h2
  refine ⟨h1.toLp _, Lp.ext ?_⟩
  filter_upwards [h.coeFn_extend (h1.toLp _), h.ae_comp h1.coeFn_toLp, hw] with x h2 h3 h4
  rw [h2]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, h3 hx, hψφ x hx]
  · rw [indicator_of_notMem hx, h4 hx]

end IsMeasureCoord

end Extend

end FurtherProofs.PropertyP
